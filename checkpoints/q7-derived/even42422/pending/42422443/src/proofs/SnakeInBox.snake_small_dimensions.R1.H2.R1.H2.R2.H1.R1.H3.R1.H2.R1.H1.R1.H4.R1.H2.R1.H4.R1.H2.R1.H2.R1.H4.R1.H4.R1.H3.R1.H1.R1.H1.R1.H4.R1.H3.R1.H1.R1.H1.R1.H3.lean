import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28264 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 1135039057694261272) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512009) (lf 655411) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374702) (lf 122058944790596) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 774704907479523460) (lf 878296496611885096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384938639) (lf 9298275991627431346204) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868629) (lf 7231763262812585050120) (lf 16711868629) (lf 16711868629)) (node (lf 1693419988264583224) (lf 8191345248612301635616) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 6862999537914772619308) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 7305604284502109274124) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 8781541999571487998020) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 864790094165835828) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 9298122889031309770816) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 1071934784022216718) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 117660831580246) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 8486258964412544385052) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906611405) (lf 1062947929356861476) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 130856648556636) (lf 2023669) (lf 2023669))) (node (node (lf 88520417992841) (lf 878307491996762156) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030849705) (lf 8486313008707584557086) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 693629114774667272) (lf 16711753881) (lf 16711753881)) (node (lf 70926889607277) (lf 8781532974780047196196) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51131384602653) (lf 131955624009812) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 8486313017503677579310) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 882782497342455820) (lf 70925010329633) (lf 70925010329633)) (node (lf 3490073) (lf 108860241739846) (lf 3490073) (lf 3490073))) (node (node (lf 123705863938201) (lf 136355549151352) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862583857) (lf 9371954905720602493000) (lf 70922862583857) (lf 70922862583857)) (node (lf 15369576617) (lf 8707863079980758712334) (lf 15369576617) (lf 15369576617)) (lf 3375445))) (node (node (node (lf 9597689991) (lf 1026927927625547800) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 6862999529118679597084) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 135802974240838) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8191246166121964421146) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1026927929101942830) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 9150620975343705309214) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9224371956933029675162) (lf 8781532959386884407304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 891809487940714544) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454287) (lf 1035953271707844708) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325083) (lf 8264979113515059462196) (lf 12819325083) (lf 12819325083)) (node (lf 59930162520101) (lf 1062926485121794060) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424553) (lf 1071978764487606352) (lf 3424553) (lf 3424553))) (node (node (lf 1859747) (lf 6862945483724127797272) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 108862389141536) (lf 16846282987) (lf 16846282987)) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 131954482839580) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142112670088899641358) (lf 1080973872201269276) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16443416773) (lf 129749620490291) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 891800691847692320) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 878307492936286266) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101167217918116) (lf 9298023796645367906344) (lf 101167217918116) (lf 101167217918116)) (node (lf 139103322218653) (lf 639588116927201292) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 8781641067768174051376) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218076311) (lf 1134990678645768216) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221912093) (lf 9150485882748046737466) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 720654011073822734) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 9150422813661565763608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 999897532694511624) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167116) (lf 120958090969136) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3309953) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 16577691740) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107185) (lf 13288210502) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828892453707908) (lf 900827139132686376) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189365801) (lf 6641584558137745408030) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255833) (lf 8190993954647226564616) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 7231916400593078714404) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 963880284506996808) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 7084387488397454164012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 720652910220017676) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227913) (lf 1062957271447371844) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225560) (lf 900825488254632000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 9371954901322555981888) (lf 8523341871) (lf 8523341871)) (node (lf 15504023721) (lf 8781532962685419290638) (lf 15504023721) (lf 15504023721)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 16107724944) (lf 4630814725) (lf 4630814725)) (node (lf 128655344124076) (lf 9371702679952213475356) (lf 128655344124076) (lf 128655344124076)) (node (lf 663623) (lf 98418102501424) (lf 663623) (lf 663623)) (node (lf 2007219) (lf 720660606801412122) (lf 2007219) (lf 2007219))) (node (node (lf 97316510998665) (lf 1008913530458210348) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 8486340030305348829214) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117010369560772760) (lf 720650715760164872) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492573) (lf 8191246171619522560036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521223397517) (lf 1008923977362178134) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 9150449847353957941294) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 882782498147827724) (lf 70925010214945) (lf 70925010214945)) (node (lf 3490077) (lf 990900778263347270) (lf 3490077) (lf 3490077))) (node (node (lf 106113677861009) (lf 1144052853481914492) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862534689) (lf 9372081006510169096264) (lf 70922862534689) (lf 70922862534689)) (node (lf 16711753897) (lf 1071934785230585870) (lf 16711753897) (lf 16711753897)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 1080962877084827676) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 1062958370958917683) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 999883785980477466) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 1135014320159031342) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 6641611585233067819048) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 8707754990291166740488) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711701987074490430) (lf 8191237171017337569328) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550798358) (lf 1144039662764933220) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 9150422829054728552500) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134568224772871192612) (lf 8781713105571002810380) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408175) (lf 130850474541136) (lf 3408175) (lf 3408175))) (node (node (lf 55528894308389) (lf 6862972505321892069400) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 1135043461646352504) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613)) (lf 3539301))) (node (node (node (lf 7379454317793767399558) (lf 878294296917508126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702695) (lf 8486511165991677591580) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 130849266335795) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 8781532972581023940640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893321) (lf 1026927929907249210) (lf 10268893321) (lf 10268893321)) (node (lf 466983) (lf 1080987067146305576) (lf 466983) (lf 466983)) (node (lf 9298167940976811344076) (lf 8781289767206029213708) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023611969) (lf 990899676335603772) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606218043535) (lf 131951865495580) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 9298167921729048674362) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 6493992582353198022670) (lf 134705543946405) (lf 134705543946405)) (lf 3506487)) (node (node (lf 6912548903) (lf 9371810764144247308312) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 76973800554508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 11812208688) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 107213659177000) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 891811143248035872) (lf 1925325) (lf 1925325)) (node (lf 974965) (lf 130855172161606) (lf 974965) (lf 974965))) (node (node (lf 783713206245908614) (lf 1026927928699289640) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369121227842879528) (lf 7084324430306089467934) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950549) (lf 96766150443016) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 8781442902787499622436) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 131954818703432) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 1080969475228434476) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 8117288045344570212364) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244301) (lf 8707863109667572662340) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 1144019868133081152) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 9298276011418640646208) (lf 17114341567) (lf 17114341567)) (node (lf 16711999689) (lf 8781541969884674048014) (lf 16711999689) (lf 16711999689)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 878287699444989976) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 7084324429206577840156) (lf 33538393350181) (lf 33538393350181)) (node (lf 778311) (lf 107760126033980) (lf 778311) (lf 778311)) (node (lf 2056419) (lf 7305703371390492999706) (lf 2056419) (lf 2056419))) (node (node (lf 792713258540826760) (lf 1135014320024813612) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607917) (lf 9298023791147809767454) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853203) (lf 7231916385199915925512) (lf 14832853203) (lf 14832853203)) (node (lf 114852565098911132447113276) (lf 990882084149657636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971467575436) (lf 1135024766928781398) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 15101321377) (lf 891789697402585100) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 8781713137456840015942) (lf 3211553) (lf 3211553))) (node (node (lf 8264866511433774596240) (lf 7084252369413516525592) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288670369) (lf 1144046261109768278) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117019166727536808) (lf 107762474844186) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 878304192388087836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327672045637) (lf 1112519963132674118) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 7231862355198526914592) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 6862999535715749363752) (lf 1466531) (lf 1466531)) (node (lf 1567320846489067548) (lf 999873890375827464) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 140204578693311) (lf 8191246178216592326704) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 105014166282395) (lf 1144040762276560998) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 9371846808334429126708) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 108861181181966) (lf 15369789637) (lf 15369789637)) (node (lf 3260721) (lf 1071978765695696990) (lf 3260721) (lf 3260721))) (node (node (lf 99517413531813) (lf 8412526029114077249560) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 806222407751811080) (lf 125908377247941) (lf 125908377247941)) (node (lf 200119438647340) (lf 11006509092) (lf 200119438647340) (lf 200119438647340)) (lf 3457383))) (node (node (node (lf 147337511018500) (lf 963877533244899358) (lf 147337511018500) (lf 147337511018500)) (node (lf 131403519221927) (lf 9371954881531346681884) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134471) (lf 8590590003) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 8707755003485306273824) (lf 974935) (lf 974935))) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 8486529186987256873000) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 9395732492) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926620958785) (lf 999907975236206652) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140627843104910) (lf 774711504548495400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919622172) (lf 9298194943326812946490) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13208400242012121219110) (lf 8781388847497343172622) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440955)) (node (node (lf 11745419427) (lf 8412679151501408124952) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 1112497969141694478) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735787) (lf 14764703804) (lf 140203907735787) (lf 140203907735787)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 107214867136570) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 6641584557038233780252) (lf 11342749833) (lf 11342749833)) (node (lf 128657491853506) (lf 98417297195044) (lf 128657491853506) (lf 128657491853506)) (node (lf 1007715) (lf 15838576720) (lf 1007715) (lf 1007715))) (node (node (lf 95668115988614) (lf 1135014319756378152) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524526737) (lf 9150368773764572102686) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711852185) (lf 120955406614536) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 7305793448880598712356) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 963886881576763476) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 9298167914032467279916) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 7231916387398939181068) (lf 70925010329693) (lf 70925010329693)) (node (lf 3375385) (lf 990900775847329862) (lf 3375385) (lf 3375385))) (node (node (lf 123705863954577) (lf 131956428898400) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 16175112393) (lf 1071934784022380558) (lf 16175112393) (lf 16175112393)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 1080959578549895196) (lf 59927477755949) (lf 59927477755949)) (node (lf 778255) (lf 135802840023108) (lf 778255) (lf 778255)) (node (lf 1859763) (lf 990876586591354906) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 900827139535339566) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 9150593953745941037086) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846151899) (lf 891787497708158984) (lf 16846151899) (lf 16846151899)) (node (lf 139105000128748) (lf 90168544067620) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 120956816408716) (lf 131956429316192) (lf 120956816408716) (lf 120956816408716)) (node (lf 34638710399003) (lf 1117024660661141550) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504023779) (lf 8781541968785162420236) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 1062970465587003472) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 1080949682676662296) (lf 11208532131) (lf 11208532131)) (node (lf 106115624206496) (lf 1135039062526099552) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906726115) (lf 90170691190816) (lf 15906726115) (lf 15906726115)) (lf 3293533))) (node (node (node (lf 9740205152082650513412) (lf 963877533110681628) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693858444) (lf 9150449837458353291292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916741) (lf 120952453726259) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 7305703374689027883040) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598984) (lf 131954483036212) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93091568025198314593337380) (lf 9150422822457658785832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218709) (lf 8191345235418162102280) (lf 139103322218709) (lf 139103322218709)) (node (lf 1148555360443547838) (lf 999895880608383024) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014166282383) (lf 1135043458626453624) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 8265006138411358617658) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 130851414065166) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 6641602578041397330052) (lf 7896044216647034552344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1112497968739041288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091565) (lf 11811651632) (lf 139104396091565) (lf 139104396091565)) (lf 3244397))) (node (node (node (lf 95118293082253) (lf 131954482855966) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 9298194926834138529820) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 5239505895649074839560) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 999887084515360800) (lf 2023639) (lf 2023639))) (node (node (lf 1270031589472165906) (lf 1008913531800387648) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1564851) (lf 1135039058768003112) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 120955675049996) (lf 53332690001951) (lf 53332690001951)) (node (lf 14167680481138641207360) (lf 891820483728162884) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 35736342749213) (lf 1008900884195442732) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 8781442890692871716878) (lf 15504007367) (lf 15504007367)) (lf 3195197)) (node (node (lf 1384489) (lf 9371954879332323426328) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 16577331248) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 1048636) (lf 140203773485287) (lf 140203773485287)) (lf 3187075))))) (node (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 10920724719606218145828) (lf 9372080980121890029592) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512009) (lf 1466448) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788341934) (lf 129755526299716) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918820095555379332) (lf 878300894658461736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131404458745999) (lf 9372062967922403770396) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150809) (lf 7305550239107557474312) (lf 14430150809) (lf 14430150809)) (node (lf 2040053) (lf 990879887542419488) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 1135014321366990912) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023615) (lf 7084360466799689891884) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 693631313797922828) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 891820486949388356) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 131953476108340) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1080987068756918336) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 7305793436785970806798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 123158389719136) (lf 4630585349) (lf 4630585349)) (node (lf 12550791341) (lf 1080956280014962716) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 1112519960850972708) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 130856782774366) (lf 2056437) (lf 2056437))) (node (node (lf 97316511015049) (lf 900827139401121836) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 9150395795362336374814) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253227720) (lf 7305631303900850290696) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889558125) (lf 882795695508586532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 8412553062806469427246) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 891789696731414540) (lf 70925010313297) (lf 70925010313297)) (node (lf 3522841) (lf 8191345269503022563398) (lf 3522841) (lf 3522841))) (node (node (lf 106113677893777) (lf 138554572406908) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221944865) (lf 9371972920119112007752) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712081609) (lf 8781650056275731136526) (lf 16712081609) (lf 16712081609)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 131954482806808) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 7084360458003596869660) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 990900781685899334) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 8707755000186771390490) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 1035935128356700206) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497287824) (lf 9298194927933650157598) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810525) (lf 891787498379329544) (lf 1810525) (lf 1810525)) (node (lf 70927023726687) (lf 999895880608219184) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165851) (lf 131956697751652) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 8412553066105004310580) (lf 16845856923) (lf 16845856923)) (node (lf 59930162274341) (lf 1071933684510752780) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457321) (lf 122054381387856) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 8264898033328603856920) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 10738073632) (lf 1958123) (lf 1958123)) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 1116999920441557020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567662002214) (lf 9298059818845317169180) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134705007206597) (lf 129754385449040) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 990879885126238240) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038684137005064) (lf 900827140340645946) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 134152768102578) (lf 9371810772940340330536) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510330736797) (lf 7305550241306580729868) (lf 121510330736797) (lf 121510330736797)) (node (lf 70927023841345) (lf 8707863098672456384560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014032031887) (lf 756690508969213980) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311917) (lf 9371846811632964010042) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369543845) (lf 8191075022739054264334) (lf 15369543845) (lf 15369543845)) (lf 3408183)) (node (node (lf 8412526040113757855876) (lf 9297996766251510611992) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789314) (lf 891811141905858572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368016167084) (lf 122057602613296) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 107212585435160) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 8264852999531353325596) (lf 11342766245) (lf 11342766245)) (node (lf 1646729) (lf 14899634270) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 120959567364166) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 6862945487022662680606) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868617) (lf 8781289765007005958152) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 7305703376888051138596) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983818403986) (lf 1008916280780783688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 1080966176693501996) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 7231844329804901122060) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 1071964470836330564) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516209176) (lf 1008911879311720512) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 1117024661869101120) (lf 12953575611) (lf 12953575611)) (node (lf 16712081639) (lf 8117459183229922230286) (lf 16712081639) (lf 16712081639)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 136352529252472) (lf 9463472261) (lf 9463472261)) (node (lf 128655344107682) (lf 6420241642551826022428) (lf 128655344107682) (lf 128655344107682)) (node (lf 778321) (lf 135801497845808) (lf 778321) (lf 778321)) (node (lf 2056439) (lf 7305631313796454940698) (lf 2056439) (lf 2056439))) (node (node (lf 97317584773261) (lf 1026927928967725100) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 9150422816960100646942) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867253129368) (lf 7231862342004387381256) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492541) (lf 8707755005684329529380) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506840682651) (lf 1026938375871692886) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 9298023799943902789678) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 8191237151226128269324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 8707863110767084290118) (lf 3408159) (lf 3408159))) (node (node (lf 123705863905425) (lf 6198808653873847435288) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862469153) (lf 1135039061720793172) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664420122824) (lf 87971265249306) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 9150395794262824747036) (lf 11611185293) (lf 11611185293)) (node (lf 8043744303020015894674) (lf 1062958375723958342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 1062934181703188506) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 878304193998700596) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 6862972514117985091624) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 8781541966586139164680) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457101795695841518534718) (lf 8781532981377116962864) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572614550765582) (lf 131956831969382) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026781) (lf 9297996781644673400884) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604253569890156580) (lf 90169483231246) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440943) (lf 8781650099156684619868) (lf 3440943) (lf 3440943))) (node (node (lf 55528894341157) (lf 6862999526919656341528) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459212463588810756) (lf 1144050660901109880) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68726792429613) (lf 11006345252) (lf 68726792429613) (lf 68726792429613)) (lf 3359079))) (node (node (node (lf 7379454317793767399556) (lf 878300893987373086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819243183) (lf 1080987066340999196) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 130853897093200) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 891800692518862880) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 131954483085370) (lf 101715631349897) (lf 101715631349897)) (node (lf 466967) (lf 9150593959243499175976) (lf 466967) (lf 466967)) (node (lf 8265136760400524181660) (lf 84671790792716) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889590881) (lf 1062957271447273532) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122608365592719) (lf 1134992877669023772) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810909) (lf 8486529196882861523002) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 7231862345302922264590) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522871)) (node (node (lf 6912598055) (lf 9371846792941266337816) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575395639430) (lf 135799081926668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007367613317292) (lf 13153894460) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 107213927612460) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 9297870667660967264284) (lf 11879653541) (lf 11879653541)) (node (lf 1794243) (lf 1112497970349654048) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 13288603718) (lf 1007733) (lf 1007733))) (node (node (lf 86871083442310) (lf 1035935127954047016) (lf 86871083442310) (lf 86871083442310)) (node (lf 1369129474381430828) (lf 7379472335485979164702) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239449) (lf 107761266884616) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 882795691481989156) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 1117002671837872200) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 738667308729532428) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260685) (lf 8781650085962545086532) (lf 3260685) (lf 3260685))) (node (node (lf 88521357598865) (lf 1008916277358231624) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325103) (lf 9372062987713613070400) (lf 12819325103) (lf 12819325103)) (node (lf 16711999657) (lf 891790800135438350) (lf 16711999657) (lf 16711999657)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1080958479038251036) (lf 26941055082509) (lf 26941055082509)) (node (lf 909383) (lf 135802839924796) (lf 909383) (lf 909383)) (node (lf 2056403) (lf 8117360110635189665818) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378060) (lf 1144021519279570988) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030833297) (lf 9371846796239801221150) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846135515) (lf 7305703361494888349704) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 999889283538616356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084556) (lf 1144031966183538774) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 8117459182130410602508) (lf 15101304993) (lf 15101304993)) (node (lf 3277089) (lf 1062958372301406278) (lf 3277089) (lf 3277089))) (node (node (lf 8265006124671624773784) (lf 7895909108658213191704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194036617376) (lf 9150621011627589025888) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117024664419893416) (lf 108861986488346) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3539287))) (node (node (node (lf 1122313) (lf 878307490923020316) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879364) (lf 108863664685126) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852433461) (lf 7305649331493499338784) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 8486313014205142695976) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 1062924286098538504) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140203773386943) (lf 8707755012281399296048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326811) (lf 136355549569144) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 9298167918430513791028) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 9530114062) (lf 15369789605) (lf 15369789605)) (lf 3309873)) (node (node (lf 125906229469349) (lf 8486313005409049673752) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 882780298319126536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399468076) (lf 120957285662756) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3539303))) (node (node (node (lf 147337511141389) (lf 1008913529518686238) (lf 147337511141389) (lf 147337511141389)) (node (lf 105015240155279) (lf 8486529180390187106332) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038151) (lf 12013535312) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8781541979780278698016) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278472) (lf 900827140743299136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 9298185926231953539112) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 107761535320076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14167680482238421467200) (lf 1062958370958917692) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 8191210140627843072142) (lf 810742500590780460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714816837451367415836) (lf 1117024661466447930) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13208400238163494748198) (lf 7305703364793423233038) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473723)) (node (node (lf 11745419399) (lf 1080987066072563736) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 98415820800014) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 14898937916) (lf 140203907735783) (lf 140203907735783)) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 107215269789760) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 7084306414808068325404) (lf 12416589993) (lf 12416589993)) (node (lf 14832738501) (lf 135800692539428) (lf 14832738501) (lf 14832738501)) (node (lf 1007699) (lf 15972810832) (lf 1007699) (lf 1007699))) (node (node (lf 79724190736521) (lf 1144021519011135528) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849709) (lf 6862999530218191224862) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 130851011411976) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 882795692287361060) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569883) (lf 1008922877850550356) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 1117024660526923820) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 7305703363693911605260) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408153) (lf 999907975236288582) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454623) (lf 1135030261064368224) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 8486511190180933402696) (lf 17114325167) (lf 17114325167)) (node (lf 16175112361) (lf 78073916162062) (lf 16175112361) (lf 16175112361)) (lf 3211601))) (node (node (node (lf 1543577607) (lf 900827138058944536) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 9150368772665060474908) (lf 59926672416781) (lf 59926672416781)) (node (lf 909327) (lf 1112511166905303108) (lf 909327) (lf 909327)) (node (lf 1728691) (lf 7305793443383040573466) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 954870335063883822) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 9298167906335885885470) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070875) (lf 7305793433487435923464) (lf 14967070875) (lf 14967070875)) (node (lf 139105000128732) (lf 8781650068370359042084) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 120957017759884) (lf 1117015865977405536) (lf 120957017759884) (lf 120957017759884)) (node (lf 67624059232283) (lf 1135039059170656302) (lf 67624059232283) (lf 67624059232283)) (node (lf 15772475619) (lf 891789700623810572) (lf 15772475619) (lf 15772475619)) (node (lf 3326245) (lf 1071977664975962192) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 9150287705672744402968) (lf 1351843) (lf 1351843)) (node (lf 869299194036617376) (lf 1144046261780856928) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846266603) (lf 96767761055776) (lf 16846266603) (lf 16846266603)) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 1008913529384468508) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 9298023790048298139676) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 120958292295760) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 792721500716531744) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261025489527685128) (lf 1116999922052169780) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11363716799950966136882) (lf 8265006128515753967656) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890928797) (lf 8707854069482969071624) (lf 123709890928797) (lf 123709890928797)) (node (lf 1148553160883421374) (lf 1062946276331094064) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 122606352326799) (lf 1144050657881211000) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 1080969476167958586) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 9530507278) (lf 15906676933) (lf 15906676933)) (lf 3473717)) (node (node (lf 8412526040113757855906) (lf 8264979098121896673304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 98415418146824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057627309) (lf 107763951239216) (lf 132507057627309) (lf 132507057627309)) (lf 3260781))) (node (node (node (lf 112710479126669) (lf 1116999920575774750) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226767) (lf 1117024659453181980) (lf 12819226767) (lf 12819226767)) (node (lf 9076798001593970114710) (lf 78074452492296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1062937480238071840) (lf 2039929) (lf 2039929))) (node (node (lf 1270046982769180699) (lf 1026927930309902400) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1466535) (lf 9298275998224501112872) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 130851279847436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 8117459212916736180292) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793629) (lf 131952939237420) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 9298059838636526469184) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 882783596854083598) (lf 16040911047) (lf 16040911047)) (lf 3277117)) (node (node (lf 26940786663433) (lf 8486529178191163850776) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 13154803780) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 108864805060676) (lf 140203773452463) (lf 140203773452463)) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3211649) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 6198817663272125448220) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646789) (lf 974928) (lf 1646789) (lf 1646789)) (node (lf 1144045712696983726) (lf 130855037943876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891648401540) (lf 878304193193394216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255881) (lf 639585919246123016) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 8781650066171335786528) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073901723) (lf 1144021520621748288) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 1080962878158569516) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 8117261023746805940236) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 990899676335702084) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796184) (lf 1135006071808557108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 9150593972437638709312) (lf 8523341883) (lf 8523341883)) (node (lf 16175128805) (lf 882783597659455502) (lf 16175128805) (lf 16175128805)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 125357412974692) (lf 2483134469) (lf 2483134469)) (node (lf 102266259734690) (lf 9150341751067296202780) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480269) (lf 1112496871911751728) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 14899216478) (lf 2007267) (lf 2007267))) (node (node (lf 97317584773263) (lf 954870334929666092) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607919) (lf 9297969747952281223198) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008923978503880856) (lf 8117288043145546956808) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889558109) (lf 891802891542118436) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164998020239958042) (lf 1135023667417153620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622745) (lf 9150422825756193669166) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 990868890009960460) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162395) (lf 8707854103567829532742) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 139654084034686) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567473) (lf 1135039060915486792) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712081577) (lf 999877191192526862) (lf 16712081577) (lf 16712081577)) (lf 3490133))) (node (node (node (lf 13355786375) (lf 1116999920173121560) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 7896017197248293535772) (lf 11879686309) (lf 11879686309)) (node (lf 14295916691) (lf 1112510067527876678) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 891797397205205018) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 131954482987054) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 9298275992726942973982) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 8117459179931387346952) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023726655) (lf 7305793455477668479024) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 18144022421519) (lf 1117018065000661092) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004372998078618) (lf 8486340042399976734772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426180) (lf 76974404534284) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522857) (lf 1071986461069115472) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 8486258962213521129496) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 1144046262183510118) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 120957017227296) (lf 1925347) (lf 1925347)) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 1135014318951071772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 91277957943850287122137102) (lf 9371846795140289593372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 129750358917200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 8191237162221244547104) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 954870335869190202) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098979476296319140) (lf 9371846801737359360040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053717661) (lf 639588118269378572) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808609) (lf 8781650074967428808752) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122606218076303) (lf 774704907478728732) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 8486511182484352008250) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079493) (lf 8781370833098833657870) (lf 134706081079493) (lf 134706081079493)) (lf 3424567)) (node (node (lf 1368103) (lf 8265006119719660945432) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1112497969007476748) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8855504637150434525356) (lf 129754184122416) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 107212853870620) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 8412426952121298173980) (lf 11879653543) (lf 11879653543)) (node (lf 1679555) (lf 16577822828) (lf 1679555) (lf 1679555)) (node (lf 16175177905) (lf 122059079008326) (lf 16175177905) (lf 16175177905))) (node (node (lf 87420906365063) (lf 963877533915988008) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 8486258965512056012830) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868569) (lf 639585922467348488) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 792723699739787300) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952621714) (lf 1026930679290298440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543157) (lf 9297996777246626889772) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 7305631306099873546252) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178765) (lf 107760730112068) (lf 3178765) (lf 3178765))) (node (node (lf 88521357631633) (lf 131954281414720) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575599) (lf 1135039060378615872) (lf 12953575599) (lf 12953575599)) (node (lf 16175128777) (lf 8191246159524894654478) (lf 16175128777) (lf 16175128777)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 138551552508028) (lf 11074084997) (lf 11074084997)) (node (lf 128655344124066) (lf 6641602571436743295004) (lf 128655344124066) (lf 128655344124066)) (node (lf 909393) (lf 107756703416371) (lf 909393) (lf 909393)) (node (lf 2023651) (lf 720660608143589402) (lf 2023651) (lf 2023651))) (node (node (lf 97317584773257) (lf 131954482970668) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030833321) (lf 9297996769550045495326) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867118911640) (lf 7305649318299359805448) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889361469) (lf 8781541981979301953572) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506572230797) (lf 131955758227542) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 9371846805035894243374) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 8707745985290935238668) (lf 15101321437) (lf 15101321437)) (node (lf 3440927) (lf 8781650087062056714310) (lf 3440927) (lf 3440927))) (node (node (lf 123708011454617) (lf 6641530511643681980440) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 9298167937122211463254) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1117024664420122792) (lf 96767358402586) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 878294296783290396) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 7084387479601361141788) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 1062958371697426502) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1071941381092147226) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 878307492533633076) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8264925063722461151272) (lf 1482931) (lf 1482931)) (node (lf 1567320846489067604) (lf 891787501600555016) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 140204578824415) (lf 891809488611885104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357615255) (lf 1117019164512288870) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 8265006135112823734324) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382180388) (lf 96766553096206) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457327) (lf 999920072146010204) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 7896017195049270280216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221259681832964) (lf 1144052859924365436) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 200119438647396) (lf 107763145932836) (lf 200119438647396) (lf 200119438647396)) (lf 3408231))) (node (node (node (lf 1155085) (lf 878307491057238046) (lf 1155085) (lf 1155085)) (node (lf 11879702671) (lf 9150593952646429409308) (lf 11879702671) (lf 11879702671)) (node (lf 12618104422856248573974) (lf 130849870561360) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 8117459193125526880288) (lf 1040503) (lf 1040503))) (node (node (lf 10805780617) (lf 1116999922454822970) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123072213014) (lf 9298167911833444024360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 87970325725196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889590849) (lf 107760730013756) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191075032088930599054) (lf 1144000076923781148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 9150611983537613340730) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 11745435815) (lf 7896161310237346398232) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 999897532962947084) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 13288128572) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 107214061830190) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 891811143516471332) (lf 1925315) (lf 1925315)) (node (lf 958563) (lf 14764703824) (lf 958563) (lf 958563))) (node (node (lf 95667176464518) (lf 131954482937896) (lf 95667176464518) (lf 95667176464518)) (node (lf 1369129474381414440) (lf 1080958479172468766) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711852233) (lf 108860778528776) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 891802890870947876) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521691) (lf 1135017070347386952) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 9371846803936382615596) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 7231862344203410636812) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 999906878006476868) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954585) (lf 131954818285640) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9372081002112122585152) (lf 12819325087) (lf 12819325087)) (node (lf 15503794345) (lf 990869989521752078) (lf 15503794345) (lf 15503794345)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 9371720694350722990108) (lf 59926672416805) (lf 59926672416805)) (node (lf 581647) (lf 1112497972765573188) (lf 581647) (lf 581647)) (node (lf 2056371) (lf 882790193923850266) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079378056) (lf 878304193596047406) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751733905) (lf 8412724190796216795166) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853147) (lf 792708306576998408) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527069) (lf 1062939679261327396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120957017759898) (lf 1026943873429831776) (lf 120957017759898) (lf 120957017759898)) (node (lf 9150449853405299277976) (lf 9150620984139798331438) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709958095008) (lf 8191246158425383026700) (lf 123709958095008) (lf 123709958095008)) (node (lf 3293473) (lf 1071965571556163654) (lf 3293473) (lf 3293473))) (node (node (lf 8265006124671624741008) (lf 8264843990133075312664) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115624272048) (lf 9298194964217533874272) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117024664285675688) (lf 10335420442) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3195229))) (node (node (node (lf 22541666164741) (lf 900827138327379996) (lf 22541666164741) (lf 22541666164741)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287651155091538) (lf 108860242059334) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980582645) (lf 738678305187987488) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619768329) (lf 1026927929504596020) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 9150395800859894513704) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 1071931485487497224) (lf 139103053766813) (lf 139103053766813)) (node (lf 1148555360443678942) (lf 8781541988576371720240) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88521357582479) (lf 138554572824700) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 9150620987438333214772) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681093) (lf 120955809267726) (lf 130307497681093) (lf 130307497681093)) (lf 3375413)) (node (node (lf 125905424130181) (lf 9150395792063801491480) (lf 125905424130181) (lf 125905424130181)) (node (lf 7822338331541218279556) (lf 891787497708085256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091621) (lf 122056797306916) (lf 139104396091621) (lf 139104396091621)) (lf 3178861))) (node (node (node (lf 1206988891270258692) (lf 1026927928028200990) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131403519221903) (lf 9150611967044938924060) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 8590909520) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 891800695740088352) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 9150620980841263448104) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 14167680482238421270592) (lf 1071965570347876412) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1318945) (lf 864785696119324716) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 1135039059975962682) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13208400242012120989734) (lf 792711605111881742) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506491)) (node (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1071955127135223822) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 15838576700) (lf 132507192058031) (lf 132507192058031)) (lf 3506553)))) (node (node (node (node (lf 873787397950718084) (lf 109964250185800) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653513) (lf 8264898035527627112476) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 999897534573559844) (lf 15906480325) (lf 15906480325)) (node (lf 811091) (lf 1048656) (lf 811091) (lf 811091))) (node (node (lf 88520417992845) (lf 878300894926897196) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751783081) (lf 8264952079822667284510) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 7231817306008113594376) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 8191237164420267802660) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537319477261) (lf 1026937276360065108) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 1135039059036438572) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 792710505600253964) (lf 70925010329681) (lf 70925010329681)) (node (lf 3424537) (lf 1062958370958999622) (lf 3424537) (lf 3424537))) (node (node (lf 88521223381137) (lf 1135032460087623780) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325151) (lf 1080987069293789256) (lf 17114325151) (lf 17114325151)) (node (lf 16711983305) (lf 8191345238716696985614) (lf 16711983305) (lf 16711983305)) (lf 3244369))) (node (node (node (lf 2617319431) (lf 954870333587488792) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 9297942725255005323292) (lf 33538124849165) (lf 33538124849165)) (node (lf 184724396580936) (lf 1112519962998456388) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056518695862450) (lf 8117450182627737239578) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 8486529181489698734110) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569883) (lf 882780299124572168) (lf 14698569883) (lf 14698569883)) (node (lf 139105000063196) (lf 1071946879858491428) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091634) (lf 7084387492795500675124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8634112179769926238370) (lf 990868890010124300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375401) (lf 120954869743696) (lf 3375401) (lf 3375401))) (node (node (lf 15235063971) (lf 9297861658262689251352) (lf 15235063971) (lf 15235063971)) (node (lf 106115221553312) (lf 9298276029010826690656) (lf 106115221553312) (lf 106115221553312)) (node (lf 1941739) (lf 10737909792) (lf 1941739) (lf 1941739)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 1026927927893983260) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 9371810766343270563868) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832804037) (lf 120954265763920) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 8117360113933724549152) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038684137005078) (lf 1135014320561684532) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11363716797751741530148) (lf 1080969474959999016) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218701) (lf 990866693402886152) (lf 139103322218701) (lf 139103322218701)) (node (lf 9408965512754617893054) (lf 1071953475720052784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365609119) (lf 1144052856904466556) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 9150449853951027707962) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676901) (lf 7305604285601620901902) (lf 15906676901) (lf 15906676901)) (lf 3506485)) (node (node (lf 8412490009117514285188) (lf 8412553050711841521688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 74774777298952) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 108863462883376) (lf 139104127590573) (lf 139104127590573)) (lf 3309933))) (node (node (node (lf 112711552868493) (lf 1135014319085289502) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1135039057962696732) (lf 16040583343) (lf 16040583343)) (node (lf 15101255893) (lf 5903597689503081414664) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756623476) (lf 1071944679627030560) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1270046982769172498) (lf 1035935129564659776) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1466519) (lf 9372062974519473537064) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749209) (lf 1116987275252531244) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 891790796243042318) (lf 16040911015) (lf 16040911015)) (lf 3309885)) (node (node (lf 31339370061861) (lf 9150620972045170425880) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 13289021510) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788374758) (lf 13153992772) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3416479))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3277185) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 10920724719606218145800) (lf 6641539521041959993372) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 2023504) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 13154385988) (lf 16175194349) (lf 16175194349))) (node (node (lf 918828892453732493) (lf 878307491728326696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450033) (lf 6346436652957855711262) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 8117206978352254140424) (lf 16711950551) (lf 16711950551)) (node (lf 2039993) (lf 999887086797176864) (lf 2039993) (lf 2039993))) (node (node (lf 981871590655615122) (lf 954873085252239432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 9297969755648862617644) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 6493974566855176880140) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 999906875724660804) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225564) (lf 131953878761530) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 16711999717) (lf 8191237152325639897102) (lf 16711999717) (lf 16711999717)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 126456924602470) (lf 4630618117) (lf 4630618117)) (node (lf 128654538801314) (lf 9297915703657241051164) (lf 128654538801314) (lf 128654538801314)) (node (lf 1062970472097415308) (lf 1112497971423395888) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 130857722298476) (lf 2007251) (lf 2007251))) (node (node (lf 88520417976457) (lf 963877534184423468) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849681) (lf 8412553054010376405022) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253227672) (lf 8191075019440519381000) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889558077) (lf 8117459195324550135844) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10478164998020239958028) (lf 1144030866671910996) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16711622837) (lf 1080969475362652206) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 7305793435686459179020) (lf 70925010313249) (lf 70925010313249)) (node (lf 3195163) (lf 8781641079862801956934) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 1135043455203901560) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567457) (lf 1144046260170244168) (lf 70922862567457) (lf 70922862567457)) (node (lf 16174882985) (lf 8781713106670514438158) (lf 16174882985) (lf 16174882985)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 8486313007608072929308) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 1112511167039520838) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 990876586591518746) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 7084324435803647606824) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 8191246156226359771144) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023595583) (lf 882802289357127728) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 52229017165847) (lf 1135032463510175844) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026805) (lf 1080966177230372916) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382426148) (lf 8781650055176219508748) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359023) (lf 129750962896976) (lf 3359023) (lf 3359023))) (node (node (lf 55528357437477) (lf 9150341748868272947224) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 9298276032309361573990) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 122056528871456) (lf 2056427) (lf 2056427)) (lf 3457381))) (node (node (node (lf 7379454317793297612932) (lf 1144021518205829148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 9298113862040845713436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 52232641372183) (lf 135805524607056) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 8707745996286051516448) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 1008913531397734458) (lf 10805780631) (lf 10805780631)) (node (lf 134152566751396) (lf 8486511172588747358248) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103053652125) (lf 8190993956846249820172) (lf 139103053652125) (lf 139103053652125)) (node (lf 70927023808577) (lf 891820483057057852) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122608365592731) (lf 864776900026302492) (lf 122608365592731) (lf 122608365592731)) (node (lf 33538661785629) (lf 9150593969139103825978) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497435301) (lf 720654014295048206) (lf 130307497435301) (lf 130307497435301)) (lf 3473719)) (node (node (lf 3154452519) (lf 9298023787849274884120) (lf 3154452519) (lf 3154452519)) (node (lf 1035937878814244998) (lf 98415686582284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368015970476) (lf 130853695766576) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 107212988088350) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 8486213928416270598172) (lf 11342766217) (lf 11342766217)) (node (lf 1794253) (lf 84670381785114) (lf 1794253) (lf 1794253)) (node (lf 132507124990128) (lf 129755660517446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 96217938927759) (lf 1008913530189774888) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605737) (lf 9150341752166807830558) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239497) (lf 90169080578056) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 8191147092427720228900) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1035937878545055816) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 8265006130714777223212) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 720652911562194956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195149) (lf 8707854102468317904964) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910173) (lf 1135012668878323776) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 1144046259633373248) (lf 12953575583) (lf 12953575583)) (node (lf 16175128745) (lf 8707754993589701623822) (lf 16175128745) (lf 16175128745)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 139651064135806) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 663567) (lf 107764152565820) (lf 663567) (lf 663567)) (node (lf 2023635) (lf 8117288053041151606810) (lf 2023635) (lf 2023635))) (node (node (lf 720655664502898824) (lf 1116999921515298860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106114751766673) (lf 1080969474288910366) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967087323) (lf 738665111048454152) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 891802894763343908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 1080987067548958766) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212065) (lf 8781532961585907662860) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 999907977518104646) (lf 3490079) (lf 3490079))) (node (node (lf 123708011454609) (lf 6862891440528599253016) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 9150621006130030886998) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080990369708572840) (lf 10335256602) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 878300893853155356) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 1080966175619760156) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 1112518863621029958) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 84670985928730) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 9150368779262130241576) (lf 1532083) (lf 1532083)) (node (lf 1567305453124878364) (lf 990866690986868744) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 140204578824383) (lf 8117459201921619902512) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88521357615247) (lf 1135033563021803622) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 9298023803242437673012) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 107761669537806) (lf 15906676963) (lf 15906676963)) (node (lf 3211569) (lf 8781713150650979549278) (lf 3211569) (lf 3211569))) (node (node (lf 125905424130211) (lf 8264952076524132401176) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221260487139332) (lf 9372081032898448162936) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 200118431940652) (lf 108862657576996) (lf 200118431940652) (lf 200118431940652)) (lf 3424615))) (node (node (node (lf 147336437276676) (lf 954870333990141982) (lf 147336437276676) (lf 147336437276676)) (node (lf 16040468655) (lf 9298167905236374257692) (lf 16040468655) (lf 16040468655)) (node (lf 14967038163) (lf 135805658841168) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 8191246169420499304480) (lf 974951) (lf 974951))) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 9371954888128416448552) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 96766418878476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889394241) (lf 990900775847247932) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140627843104918) (lf 900806796556959774) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919687724) (lf 9150620990736868098106) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13208400242012121219142) (lf 8191093037137563779086) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391803)) (node (node (lf 15503532199) (lf 8265105198911463276568) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 12013649934) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 655420) (lf 69826438291503) (lf 69826438291503)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 107214464483380) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 6420223628153316507676) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 1112497970618089508) (lf 1925339) (lf 1925339)) (node (lf 958547) (lf 14898937936) (lf 958547) (lf 958547))) (node (node (lf 95668115996815) (lf 1116999921246863400) (lf 95668115996815) (lf 95668115996815)) (node (lf 106114751783085) (lf 8264925058224903012382) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 9127460872) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 1071946878650122276) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025421) (lf 1144024269602144328) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 9150593961442522431532) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 738667310071709708) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326221) (lf 1062957272789778500) (lf 3326221) (lf 3326221))) (node (node (lf 106113677910161) (lf 1144024266179592264) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325179) (lf 9371900862525073948744) (lf 17114325179) (lf 17114325179)) (node (lf 16712081637) (lf 1062927584633421838) (lf 16712081637) (lf 16712081637)) (lf 3457353))) (node (node (node (lf 1105927) (lf 878304192119652376) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 8486285986010308657180) (lf 33538393350157) (lf 33538393350157)) (node (lf 909407) (lf 107764152664132) (lf 909407) (lf 909407)) (node (lf 1859795) (lf 891797393312808986) (lf 1859795) (lf 1859795))) (node (node (lf 792721505079361672) (lf 878307492130979886) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607913) (lf 8486511167091189219358) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 882780298319200264) (lf 14967070931) (lf 14967070931)) (node (lf 1139548161054703836) (lf 1071946878650286116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084556) (lf 1035951072684589152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531963) (lf 9298194936729743179822) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8707754992490189996044) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 999920069864292432) (lf 3326241) (lf 3326241))) (node (node (lf 8265006124671490523280) (lf 8486204919017992585240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115624272032) (lf 1117024664016584800) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040960235) (lf 120956614574106) (lf 16040960235) (lf 16040960235)) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 954870333855924252) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1080969474154692636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 135802974634054) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 7231916398394055458848) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 1035935128759353396) (lf 31338296188937) (lf 31338296188937)) (node (lf 11363464596172608782372) (lf 8486340035802906968104) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709890928845) (lf 74775381278728) (lf 123709890928845) (lf 123709890928845)) (node (lf 1148555360443678910) (lf 891809491833110576) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122606352326807) (lf 139654084452478) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 9298276004821570879540) (lf 68723570860077) (lf 68723570860077)) (node (lf 125909316706469) (lf 122055320911886) (lf 125909316706469) (lf 125909316706469)) (lf 3391797)) (node (node (lf 125906229502117) (lf 9297969744653746339864) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 891811141637423112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823917) (lf 130852890460196) (lf 132507057823917) (lf 132507057823917)) (lf 3195245))) (node (node (node (lf 95117487743109) (lf 1035935127282958366) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419407) (lf 9150620974244193681436) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 16576938064) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 990879885126402080) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 1117024660258488360) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 9395896332) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238152835136) (lf 108860241657916) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 18144022470681) (lf 900814493138354220) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 8191147080333092323342) (lf 16040911075) (lf 16040911075)) (lf 3178813)) (node (node (lf 8486285992611741450374) (lf 9298167903037351002136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477224663142154308) (lf 12013928496) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203907735727) (lf 15972810812) (lf 140203907735727) (lf 140203907735727)) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 116561319952468) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 8412471988117571960860) (lf 12416524425) (lf 12416524425)) (node (lf 13758931085) (lf 1112511164757819428) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 122060555403356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97316511015053) (lf 878304193461829676) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524493969) (lf 8412526032412612132894) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 7305604282303086018568) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 8707745998485074772004) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 1035944475614822484) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 1144046258291195948) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 8781442889593360089100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473689) (lf 1071965570347958342) (lf 3473689) (lf 3473689))) (node (node (lf 106113677893785) (lf 1135033559599251558) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 9298167929425630068808) (lf 1581121) (lf 1581121)) (node (lf 16711983273) (lf 8781641049076476379150) (lf 16711983273) (lf 16711983273)) (lf 3293521))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 9371729701549977747484) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 108863664291910) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 891797393983979546) (lf 2007157) (lf 2007157))) (node (node (lf 945853788618670227) (lf 1008913530592428078) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497320616) (lf 9150611968144450551838) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 8191237149027105013768) (lf 16846119067) (lf 16846119067)) (node (lf 139104597410012) (lf 882802288551755824) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 18144022454295) (lf 1144037463741677664) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 7379535397975390371892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 999876089399083020) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 1062971565098647632) (lf 3408169) (lf 3408169))) (node (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9372063005305799114848) (lf 1614019) (lf 1614019)) (node (lf 16040943843) (lf 107762877497376) (lf 16040943843) (lf 16040943843)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 1035935127148740636) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060943) (lf 8265042150715703230492) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 122057803939920) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 882793492458733600) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683667218440) (lf 1144021519816441908) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 134702591025317) (lf 9150449844055423057960) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890863261) (lf 8781650052977196253192) (lf 123709890863261) (lf 123709890863261)) (node (lf 70927023841401) (lf 8191345257408394657840) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 900803498022076440) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 9298023806540972556346) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 7305631307199385174030) (lf 16443547845) (lf 16443547845)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 8486340027006813945880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 135798813491208) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497500845) (lf 11811815472) (lf 130307497500845) (lf 130307497500845)) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 1144021518340046878) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452239) (lf 1144046257217454108) (lf 16040452239) (lf 16040452239)) (node (lf 14430150857) (lf 6051171642093026263048) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 87969520812064) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421711769747) (lf 131954483134528) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564839) (lf 9372080988917983051816) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 693631312455745548) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 8707755023276515573828) (lf 3416479) (lf 3416479))) (node (node (lf 35736342732825) (lf 1144008873016803372) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 990869989521588238) (lf 15503777959) (lf 15503777959)) (lf 3326269)) (node (node (lf 26940786647049) (lf 9298194924635115274264) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646791) (lf 16577511494) (lf 1646791) (lf 1646791)) (node (lf 1080995317913796782) (lf 120959433146436) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p28264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f843db87d70ff61d3c14385f91cda32e41d2829304b6025c04e83b914a939b6020809b012529563a78287074a0a4c12d80970132026c0088015194614a452a8cc51c8304842684a55994614a42158cc70a5a29522fcd0871c1e17443eb87fb0e9e10ac2fc809d0126025c004825b20ee0a4c1de83a51de23bbc5c0c5310a46266a2fcd0871c1e17443eb87fb0f361d3c2fc8e610a520eac21e829507da0fd40ff8ee71d2a2ac61df841f006642322fcc2870772383c2e887d70ff61e6c84388050e9e10ac1d28295052607e4100825b012e02640088009002a17e41de8ab11c8210f437c8b8700ae279c249848916fe2e0406387a89c8314a42918e6c8bf320143cd842b085a108c2fc843d07da0fd452a852d20223bf252ac423161e01e452a86bd210a39bc0898e408bf314542948e6f1822304c73984af0832143c28685c10b7e1b0481285f908de1bcc5c6863d0cf619742d6508d8ac60f5a843c42f1aa2383c2e887d70ff61d3c8469087192a422602080a10125421e8448041210e0262846ce0f19ea422e00f9046a1130a1c05b8097210f096c14983a507563982842c4af20e5420e1b89081866e41fe2e1822ca0fb34dc387906f00e6010408e8093014239c283dc11d00e541e625d8106a0ef108c04e812f010541d67388e6104721742839c50f170641c6812860ea0df1c3c3eb85d1199234dc836c01f00e141ae296850ea0d319e433a8512a0cf19e433a850aa0cb104413b81bf044d418e0b5839b013141860dd801ca0bf029482ec2750129416e0ad9036a0b30fe47d35057880a1a1c25683d10b55415600f80589c57056c0b28e2aa0a706ec12c5051837608b2827c02f00cd413602283fd07cd412e1ff8fa6a09306ec0ee40018faa1f743fc87bd0e4a1c540005047a07a01c2822c6af0486048c821c5d11eca01ca820c40d207f0b4c168801ca07b3d942e8503b809640e62bd83fb07cd40de13f8098a06b09fc04a50338f7a1d4a818c14f020d40be3dd84ce9f0f10847c3502d82aa05641844f5383d23d4a815c7bd0fb940a601a83d8a04f105c28650258be210627e6c675072e3f3236cc6750db1408e34986b8a04300bc20383d89cbb0b3419282e29a0f341c08c8e5ca03f14bc277501d8f1a1e6a3f4c39107691c263f48708a0371fec3eb4e33823e38ca19fc2c701ee0cfa80cc2c7067d405e18083baa02b069c1dc501383460ee2807d00f00e10006037800101f11e363fd878ca02311741ea500f8e2e1e043ca500d8cde3d4a3b6c8010ed9402e08c8db0a0133f4416d50078f0a0eb23abcdbf19e604446d846ff8dfe1d5c16d50058a9e18f2801c17105b5400633a85010db20c0423d4fff8fca0b6a7fec0ed00c51d7e163838301ee19ac18f80c30ebd3fee239850c9ff303b40d94ff788ae18f27ecc66b06263f627fac39b0bfd3f7632e8fdc9fdf0ca41c882b707691ea633586451ec21a047f787a89f3f1984172475f82920bb47cf872c8e071c0c3af42db858a0b6a7f9c6750d1a1b523d1c7fd0f45342e6868d0b07de343a7f8c2cd06421984171476185da1a043b08fef90021faa7f1c31d0cd63f8a3a1c7e30e853fb62ec83bc898f131c07b8db68fdf1fc43f74feb86b63f6a7f4c0e11fcf1c043fa42e7859a0b9a7f2c68d0d713f8e10386811fc31d0c3f187f29fbf0b3419082e29fbb175435c4fdb863a19ac1628647038a3f6634082d902e33f3c3f6416d82da0c040b84daf9b5e04646f84fd78cc21aea7eac39107751c763f8871c8fa31f8c3e847e59fa20372382c7050fca187a7e9cfb50e313f4638d8fcf8ffa1d5a7e6c6990db13f2e382876105d91d063f887408f9720043e54f6f85da3dbc38c4fc9823e36aa7e3c63506111c7e18d820701c21d0c3f1871e8f071e0c1d642718cea0e6c36c86db0c6a09c41844fc588163f0e07680669f830fbc5eb4721823204446e247018e021c827dfccaf07de32aa7dec2cf0cea1a6431e42e5859a0b927ddc3811f731a2c19ec2c706793ede0e382029f6b20043d44fb38d1a1b5a7d8c5bd0d7f06ec11341b9837207da35ec4b5020d0b8616682e0877b1afc31186bc87730ef417883b89f5f2e2c5e486e317953eb601980829f570e4436c4fa987823e9e23983e48fb31f643c7c7e90f1d3e9617f83b488db19c42364f5b80663d6a7d1c26505da3e863a58f9f8fe21d921f3c3c107cd3e76019841f01091d363f1874c9f37009411980711f330a447cbc70f0ff61d3a7aec093012a019403180cd07320cbc7ae4f9584de17fa7c9c0710dfb1c4437e878f07993e4619083b69f1f1c4c7c6c7e10f6d3e2e2a1802907993e2632e863c9f0f16f420c4f858b6e10627c1c24f0bc91ce63c987bd0e713e0625b863c9eff12ec20c4f7d805207fc1f8803f00b13dee13680949ef3004c0068f77843a01927bac32b07753dce3fe87e69ee30bb43aa8f6f90021d827b6c01b002615ec1f34f6b843201927b4c39d0d1a3d7a072c0e506113d9e3fc87249ecb1f743de87149ec70de4163834906793d8621f84689ebf19d428186d89ebb19dc0f7830883ab0e5c34c8344839f073c0ea801c9eb7107c1eb4f598cea17ec0fac1f50b050aae155807904b13d5e18682c503960d6c16c420d843608341844baf8cde19c45d74f5586f20dec5924f538a6e15c233ec66b0cf92756186831713a9) (ReplayFast.packedGroup 6 0x3ad23bbc37101f63d9c3bb4267885238620bdc4af04ce108c14383b9085208e43f783a317d217443eb87db0ff61f843a7877b02f6059462a84290746108c1438c61155e183a630cc61131905ee14390a70a1e025c04c801520e641c40bd4c61a15e2c425f4c4290d5638723f7c4291b85099e21a84290fde099c6728d971ac2366c11d86ab207a41ea3f7c431085234fc7a18f3f04761aac81e90ac84cf10cc21a8429050e12bc6e183a304ce1d4e6308c651a8208dc83d87150f7a1d4c149825b190604f40b28fa11c95099e1d18433086a10a411c87ef027a059463886ab0ba21f543eb87db0fba1fe43fd87e10f7a1c943a7877b0e2a41ec14a829317d2340c08980b983ce10cc21a837106ea0b1c187838101f202e41334c719a8a31d46388fa11c9d1fbe11c83a3050e10cc2148c830a1e096c3f786ab0ba21f5c3fd906e8fdf0ee47a48c730bee1fba7d0c113074608dc83d87150e1a1c3c3de87f90ff61d4c392873105260a5407c80fb030a079c1c080b90636099e1768fa104cd42ce850863ca16309fc5c04aaf98aa0e8c149825b155d31560898db4955f31541b8417b955e2c440bd90af80f2295a856c431085234fc83d8e78a15741ec67b4001800237b2854c1350105429e12d8292a14b0efc20d90868fdf2c4412c827f0b8606ec1168c830c0205940ea47bf8fde1efa3d6c7f10f59428e0dd81dea1430f142e28418a13f171c2e2863ca13b010404d8094a13709fc7385099a0ee027439a501f895e407a84bc0410056026c03247378f021cda84ac419212717042df863ca11b0e8c0c34001a11a0002848c22d211f004c04c508d9c261aac70741fb83f60162841c3bf005e101c1eb50758526061c12d8f2d827a026277bcef31e3e10dc78d4ef3885a10ac7964e458972170420c4e438976042271bc1c104593436369850e9a03212c0cb88528d9700c43654c9f878a18f2626c24b0d7d31260dd822494ab06ec0ec477982521de404149a98a321342401c32907691de6207810684031fe4392820101f51d661cf82928e6b002481a4733882e08b2000c0011c111c9e12582248e2f1e0438b4001800217e62178d508677117427540018bf210ac000815b1c19080619b827f0b8608b40098094800317e409e842f085a295421582011de23bcc73081650ba238dc3eb87fb0e620cec65c80011a4600ac04d8727021e045404184231ddd00060888000867717443eb87fb0f361d3c3988ef70a520eac19d47279dee14a41d581868403080438ec42b1c191b2e1258088840317e409e842f085a29540b286c90e3a26a46e083a30402044c7218e450ba214a43eb87fb0e621d3c3cd833b83120a5402b843c84030e8c1008e431c8a174429487db030e0ce63f0873284030e8c10085d10faa1f5c3fc87fb0e4a1cc43a780fb030e0a4c14a83370a52096c0ff8eaf0b86092c1144201874610ac2168f33189a312429481870e621cd43fd87bd0e4e1de43a9880901f603e41ba8293052a1bd419c833b0172079c10081ff0d96200c3ac471d885e10b452a85f9027a05943648d0d0746340464f81130e39327e7218c9f0ba2010404d87d7012a1fec12d906f8e9e0a4a38ec71d0ba23324829c0412087026c81a471d874610b421787d50fae1f6c3fc87fb0fc21c94398874f0ef603ec07c818505260a541ba83390172079c187826701be1c743a54d018bf204f4217842d14aa0a1c821811d02263402821d0531a02410c7215053a0a6174470750538faa39d63fc872501f609fc19b8e2b8b8608b482982289a1b17e409e86c920ea328c715804104fe025404d8d0d022e00023dac7fb0f6939c62e186009a771d643f8874b04cd1d663b2875905da184416e4c55866e2e062e1822d003610624d4c053085e10b452a86c9050e41bc05b87fb0e9e26a47388d3707460474149807304b61c5404a87bd00261df484149a98ba2422c3ed8d0d1a021f841d181130ef609fc04a801321051b262168e108bf310bc2168a550bf2364c217842d14aa17e477b842f085a29542fc8b81211233343648b808f9f09fc04b46c9885a10ac2178a550bf239d479a8f3318aa0ef469d85d1013a1f5c04b89a30ff6096c2fa85f70e9e267c4d48293052207a42ba837f0d921f3c401c7f1100539d67208d3b9e66422c69d4e41813a41dc0048092970310bc2168a550bf210ac7978e75085e10b452a85f91702383c2e887db0fc21edc79485251c812e0673a83a3085e10b452a85f91702108c2578f351e6617443eb87fb0e9e0a4c12d8099002a421e2e184189ceb10bc2168a550bf239d283ec4af0a1d2e061438e7507462e043fd874f0526096c641c0970132010405b4b818fae174483e4a5594aa363c11c8d7c94ab08bc52a8ef31dea08d437c8e9494ab08bc11882391d563cc437cc27f0b861afa2fcce0f0ba210ac216842f050e421c2fc8d911b1a35f41d286f9190629546af80a720d6362c1de8b80a0d714bc8464a55885e10ac6c687db0fc21edc3eb87fb100a14a437a86c114aa39046c54a55895e41aa37cc42f085636342168d910fb61f843db87d70ff620143cd805314aa14c48468d8b077a148c266843d0df2266c5c3844d07da19ec0d484aca11b108c09784af0a1e13ac27786cd210b197c35c4a559abe0ee405a8529131e262c29683bc8bf3421c70785d10fb6)) (q (ReplayFast.packedGroup 6 0x1f8e0138f928ebf05dc3af47e18c8e3f623e3c66f1ea515ce33785728aeb19bc2ba456f8cde15ba2b8c66f0ae111a633884688f8319c47b0467f8cd619fa340c66b0d0111ae338846a85af0b1416b42d9858a0b6216ec2c505b91e26725878188523bca3a2c7890e891c8e3c487228ec71fc43b1473b8f021cea3d8c7c10f611e963e087a48e531f0439447c58fc61f1a3cbc7e30f2d03563fe80d48f7b1ff43e2476f8ffa1dba3a3c8010e8d1df63de88088ed31ef43be47678fc2201a003c7f9000d0bb63b482ec8ecb1d9c17647638eca0bb237dc76305d9001e37d8006a16f00bc1eb5021877e40827d9c6751f6540a61df90289f5719d47d543eb87820faa1f1c3c107c51b5633a86d493ab0c644ea46dd8cea1b7236bc6750dad112e1e1844a87ab0efc1ea46db8cea1b6a05fc2d3017d0b8e16682e283eb19dc0fa45838cee160a7abc6511ead0fa61e083e887cb0f041f2453d878a14f21e9c3bf07a50f6e1df83da87b30efc1ec43d7877e0f5a23dc67908f53ec61268fb0975f19ac5d74f5b877e3d6a85ac0a504da053c04b50b1814a42be0258f7aa15b091435f50ab848a0772853c6651fbd426610981dc9c9f12cc7275061805a418219dc41b067542462a8855f0c7941ee122826d0376089435f85c7068a025a839c2750bfd01ae056840b00d541c601382410a863e4a837c6930455414605390508e970bb43b287f10e96098a3ecc7d90b9d4146211812f202300ac041470b8f021c2a7d0c12b0d7901ae076821d00d301a4004806a9ee7197435c4ef7877e106c22e803507a93bb62e1826f044d3ba635784d09cf700fc82a461f85da187c7b9876283c7085c18441db83c600340ed4e7580920a0404a4e6382be0c22727c4b10c79392e77b843108663d0271bc40b00c538b610f830898ab38b408e8c549c5b343c08b8e2c8ed70bb43c4876a9c5f092c37c4e299c52046c0908e2c9c5339dc0898e469b2f0ca41d94d958b8a38da6b0c309009209dc04c45398b6a16cc29c85829a77195435c4d11877e106c204802f2021318625d816518c133fe6888d0919fe04546924d119a22044408f8e389a23398c08c8e288ff71c1c387c7fb0e1d34161e184189a070efc01a83d699fb3ba43548eec98eb08b40eac2cf03a931c647c89050dca24023dbc7b70fc21e42635c329036d31860838c5d8022024a5eec6970db12bee35785d0955f2bec57686e515fd1fbe7cb82928fcf09ec1844345859e0e541a247db85ea05ba3ebc7d7023a044c0908d048faf1f5c091811b19f91f5e68881171c5d1dfe03c881a8eb3149c2684753859e0d12393c27f0b86089a05cc5c70c79000600080b9085237ba05cc001086a10a405c8d528e4b092c100c1bb045502e605c8001086610c4214872504021c9c0ad814f1e82392484c811b1e6d1c9e000842901721c9404e8e4108660804049800900221de43e78f3b02363932100c0b90e4a02740008433086210a43a9813d02b6053c7a08f3f1c9242643938f370d5e174410087d48ea702e4392809d000210cc214809704fe0274049809704b6011c0248e411e8a31ac6378f3b04721abc2e887d70fb61fec3f0874f0f6e134428a827b06121d6407781b48e4b02e4000843108521c943a9813d02b6053c72487271a7e045c14380731cea1c323bdc5c304511d4e00080b90e4a10a48448753192d1dde67b81231c291d4e70c8e1d0e4e1aac8458cf68e630cac1da472784722aba392c42908663d1411c8d4308623d040ad908919aa422c3558f488a0f110431e40b9800210a405c8dee82f7170c82840d58fce187a05cc001086210a470b875302f60004219843508520a1c05c8f391b2e3d1473d812107462abc392813d02ca392c06a8777066e09fc2e18229045a4274125801319a63ad404a81ff00f201f485885070c0a18041dc858f143503560008429017205ec06a8f388e4b10a421a8d9708663d145578f39085210d46cb84331e8a317473d83a302421c941b8877f0f021eec26885271e8d1c9621480d58d5a3d1a05cc75302f6000421a842904721fbc05c8d950d5e048463a40b98e4e10a40b280b90226048472340b98e4e059409e8239085231c42e887d50fae1f6c3fc87fb0fc21c94398874f0ef60e8c1ba8371086610d42148293052a061412d909d01aa2f7405c8ca081ab0c3c1c081e7058a03540ff8d3a8e4f08e421a842918c21c9c6ca86af18eb17443ed87e10f6e13442938d9a98c3048470a4727874608e421984290e4e31842148c718d561abc79e47279cda0e8c11c8f3b19aa1abc2e887d70fb61fec3f0874f0ef60a4c14a837104b607fc19b80991d6e004c3934c618ba21f6c3f0877b18c1319600981dc8fdf1fbc0004c6186e2317619b8c5984fe170c84847dd874a39fa3a9c17b000210c421487531e6e34fc8228f3e8ea705ec000843508521d4c6728d95208a365a3a9c001085210d40bd8c61074610cc1438753000210a40bd843518c210cc11c8c65027a059462c86af0ba21f743de87152155316662e8c591a7a3e847234c65800210a4219817b18ca0a1c13f8c828e5f1f043974c659e7641146a14c619cf639dc8228d0e82f7000421884291c2e14b40bd4c558226340a5f4c25b027a320a0bdc00102f610a4133c4351aa505ee0bd84310852385a0bdc17b04cd2abe11782310df2) (ReplayFast.packedGroup 6 0x1c3c3cd843ca40300cc1ed403d807a3f2a7f0c2031fc21a028ffd0a304b147f615d83b8a3f710fc22a51f9878210628fbc1e90c3f14dc30f51f5822247028f9c04b07c944f6063913ca3e30fe41e951ef855e0ee2589c23d00e92c3620d83d29613140c581c39d0db528c6335831f01861d8a517c557006a0f6a1b0c36106ce0d5459e4a2d945e2c04516834714612c06517834b06a22c0a517ca2f16020d745844b07a3de2c4c5838347161947be8f78b0906a62c0a8f7c34d06be2c028f6c2c506a21f828f5c02700e12f462178bd0a3d315442bb9120a2db1a2c1c1916d0fd5479e2a78e4e8dfb009c37e51e5819600720e0c2d10382393a8f1c1bb005a077a8f0c6770cea18128efc399072a41fa03bc07704b200b4058461789ee185a689c23b046a08e4689467f8c8e19fa8eec7030ffd403e013900f0795476e2178d72a3b319dc33a85fca3af284c50383531411475653e8a4906a6293a1f0c47b07c212b28e9c43d0b9e0fb429f83d8a3a308ec2e851cf8056029c03144cf9f1e133a8e6c48107c913ce3a3873c89db13b420784f2a397104411651c980c601940f6914e84ab00ac12a503da07a01d23f8c02f07fa1fc28e3c24f238b16f411551c382324706013806e84ab109412a4fd185ba3f4406f51bf83d208122f5c59703b9178e2f184110bd5185e062831101ba1c6438d8fb51f9e11a430b82da83e3007481f81f106111a3e3478691083146f61418159012d46ee2018045100d46e61df841b083146de1fa87e2a36b170c85651b38d1a1ada8d8c6470d011d4e1c58752a35f012c04a51ad8c960c5c1af82daa3570e6c2fb8fb2a35317cc36d51a7818603728d2c1010689468e34686d8a343161400483e6a33f12bc20c5099806a06ec2b19098a33b00941208070a0f742d483d519b848a06ec20b84b509661afc115826b0ea546661288088a32f409c285839d0dad46563a1875a8e7f080c39f85468763182c1d85193825612d4275473f8f7a1cfa8c8c01f231f047c037518d896a042a8c5c0ef01ce0c228c4c14f03613bd62ad90ec9de3056c04947df8b7616e4231845b0c791cee39d87de9cc310bc7304ec1803e173c7b280709cc310a4215842d1cc23bd47608d7d1de23d860ad8f60a30f056c2875185a0660a5284ac3c12129460e0088066a30316dc300510d8b864432001c00300b12ac61fd8ab0a2ff1a4c3a9517d8ab610147ad50f7884a43da8bdce2d00c11ce639c81cca2ef027c1239176a2f31c2c02c416982d2024a8bbc26d010a02542088013044d456e25c915aa2eb12e425b8554a2e71dac3fb5171897210628b7c47707c945b63b6833ca2d707e48b4c40b00d142de20490b6a2cf39b41cc909ca2cb05ac736516388021fc23dbc7b707951fc602283e70fe20f927d3c045078210047d347b78f6e451a33fc3130cfd38de04d8041005638da8b0c3ff100d457e025904b8782412a8aec699072e1b5a12ac0a904aa02122b2c5c701d515562aa85650c793d7604f8f5ca2b7171c20c515988ba0fe41ea5157848e02228aac033083e117420283d4a2a7150c2e751518a5a13a28a2c041228938b61078e2ca29f03c40748308a29b12bc7c3514b879223ea3f3c2770fcd45260b4816b0611451e28d84cea28b028c7bd447988f2112a8a1c3090d0e16d28a0c283190544fe02380490611398e0b18e62a27b10fc23484550f461eaa89dcfcb0e7a081a89cc34106861b5a89bc6010b0a181289ac3c11f0944ce2ad83d2a263013c184512f88de112a855c1bb21553dfe2db8f7e8dfb1bf4037512d8b863dfa894c425225144ae2bd85aea253093c044512784f60242892c57f07d1448e1198070a243070429e511f9f961c64070511d871a0ed288dc15b211144660508e75205a422288bc0a1008240d288ac5bb0b7218f2889c66505cd133634f84cca22316ec2dc80eaa21f393c31e85bb0831443613f822ca2170efc20e8418a213195435d510783f20162882c2490bc9159e20e8566a17316dc30390b88acf159c6815103864e0b8a82ad06d0ff64152880c5bd0492089a87fc4bd0c790ec60528f6104ea39d40ac8155205a08341d882c2a1fb09fc7d850fb88421784682c6b50d66393c682863ca1f310842ac854f1c9e13bc27586b31fed3df61198f7d0ff641b287bc24f010943a612681bb043243a285bc41d0ab642da86fc5bd0492437a86ec02f21b943d61ed83230cce0b8a36ec3970d321b72802c559200943ce3e88764a1e3096c14850ef8126011c18450ed8b6e181c2f240eb88b2118431e40e581d60392875c71700dd43a601690e78aba0772872c60d0aba1792871c3930ea5438632f86baa1bf1074306855b0bc943761fe804500c5436e34d8344a1b314cc27750d788ba0f5286ac6a90ba5434e2bd83e2a1a30f5c1ea90cf88b2198c2a8863ca19b101c1ea50cb8812018a864c0bf00393f6635485d0810300c412580809f5b107c7d641bd837a3f62863c26f0c014316298850ca18709b404b4569801a089a2abc5570ad218f2860c44d099d42fe2048068a17b007c03750bb841a0b0a85cc57b0bfd418611d906c9fb3154c7c9c5770a793d860528f5d84ea025a7a9c04b20693bce025809883ef15f40fb4e4b8432019a404c3ff07cd201e2bd83e69003012c04947fd808a0f0483047f98f4a114a3f8c0411eb9))) (q (q (ReplayFast.packedGroup 6 0x318c8b347938f264b8e81585d2a083150c39c4e379c6e4274020809b005603c4074827b20811f662a187d8a08309dc184824b2081449e0b19126a5c3026c8b281691c594b7e1d5852903114b76214842b1da141068208084a50b07449174bed8e762fb42059284a59f183c4ca51678816459a95fc42d08523cc2942c02b013601048b3881d207d08560209036841308541048308a4570e0480c4bed88522fb21b7c3a50d560dba8a0c60f0b5d4236205928497db2fb467a4bff82862ffa840c0290a8608d43ec4bed88062fb495f4bff8226423239dc73b17fe4ac45ec8bdf07e231025ecc3f507de2f625ffc73b180e19e433b83ed00820fa41f78bfe95f708e457d4c5d82ca31740864c158d5617425f1c4371db103f684080fc97c309648a0473b8e76300c1f683f507de2f8c5eb804b209610ac5f04be38c7218a41e3804117da2f8c625809b0056425c81f8219182a15ac2a1882497db01041e0903f00563e9c2158bec8e7748ac39d92cf25b14b6e1f88e08a1ab40ac86a52d99c120fc464b412d825a1b2a046c011084604b435e808d010532d665a83f11d994b3e1f69167259d4b5e141816b01314b560df81f6a5a74b4c64182830502453a969c219008205ac04781b9229d4b461d58521030d4b3e39d8cf6a283010413f85c30132089c0af8163001a06fc716914100cd1cee91583f507de1cec64a4c4d849606ec0478c4d044a171c8d241e38416078a966c3ef25830fd464a407b8976059413f8099012e004400a810700f6421a05dc0bb02191cee96083ed22cd0736014854322a61cec0e652c187de48ac67a41b98afa06e28a0c0f1229e398c8a0522b80964b04825922aa19300c40dd90c8a457385c1f6922b259710dc70d52c98ede1bea963c4b502114b0696083f5258b0fb4025904b245610b4961c42b19bd4b061f692be9a3f10b468f52bf885a459c9158cfa8ffb012c1f2847108ee459c1f3857f005a08643fe8067017e03c473187e71905459e020809b0056459a95ec11d030d4aee1d38186a57304746e14fc9808200b481f47218e423f246db52b7806e441c6324169808e05a295ac11909a14ace33a867902b6144a958c6770cf2012c1f552af9b8a048c6de52ad885a10ac7a54ca9885a10a46654ca59952148c65251058b7a4412743c5170a463a1a955c67707d5443e210910ea553047c8a352a7885a10a479352a5828603ea951c5bd04da08a2950c2d3059e042a94fc42d24193d3628f85291e994a763328e5ca1ff12fc87f529b8456438c11343cb8796407680e843ca533103c20b85e8a52f056c04b5263801e006c0ec50efa05a43ba868c679019a0c222f1c69f0bc51ce60148738a07b090c81e4fd186223f42580c40521a10d861b08b00a34f0c448d352578c92498a872c6430d0141ee052907a84a7094c87247e1858a1f82912c31324ad1de604e8778a3d3191c91245c58b8a47a284cc245213146c618991b0a25f12dc89747d98fb20f32100c5bd04010cbe019832ea403107c90051218b8a44822dfc6611cb906f62df81bca52b0b8c0ed529387824532948c3ab05254a3e1c68284a51b08640344ff59fea17f2945c41f21054a2601a90daa2a708d48a95151895e4542943c5830b5d4a168a780669ffb01040508ffca50705647164f77805e10247bb52818036089a93fc47307fe434a93ec04b22c149ee32d9102993f0f0c64f5279813e417293bc04b20b115961df84192142159293ac5c30c163e52939cf6d1dd949c623e83e2a4df156c90e526d883a0fe4899526b8b7a089a8acc02f07fa0f5286dc41b22b1041608290da8e731ce41e65269845e089a8bcd1790f29028e02080a320b911d623a850ca36b09bc8da4cff8ca20b6a3ebc7d719fd499e27c80e2a4cb199c72e526386d2072c16c52618eda3ee292fc76d0ea9497602b8206a4b7079c10152598c9a0b6a92bc64705b149561908f9ea4a70e6c36d525187da403a172c3230cca074c172524f871e0eda926c3270cb60b92925c6671fbd4926411801ca48f0cb43f44779829e31743bc4f97852a3e5c0395245874a1ab437a4eeb823e01ca696ceeb046e34b2891c02522451be611786f8a48715fc0dc403d83fe08cc14a403b807600f2920c7ed0d0148fe025801ca47b1054302523b8bee183a91cc15b1c810b8619282e0a46f170c3025235808a0192919c09f235d15a620a801c848f091c2b44c6580123192855c02d215548c68168090829b02ec0a68106a45f0c8c170522d82424232915c04b100d3e3e7c78072a45302640cc80949e2710b42158f12a44f00bc1ec522586260b7281ec6af2079488e16383830ed548860f485738a6e15ca100c24d0401487e2db8421233e2f7420c51778aba109412b90ec8ad3027c1368569010a002404a456984da10442b49176a19b00ac20f90cca393048428d8ee8a2cf42748b391c8a43b101422e8b0c8b9b1a7c2e6520da41a386a90dc23b00e1486612085cea42f08ec82352158aba178a909c11f21d7134487587baa42302740ad8800a0b30f0482c520f899e01ca906c4291c2210bc6ac920b809610ac825920a9a070fec681520b9c2e48262168e2285d70c4406e40e3818e1f0206dc0e305d6036a892c04f224944c60269130865f107c1ea405d80ba0cbc079520782ca0432902c7f70d01200e15a8802a407) (ReplayFast.packedGroup 6 0x486a3c9cc211c590a460fc80a10082009c3c9823b24361c54819829104b602523c9c1f9014201047558c4b189e3e6c107821f04b648c22fdc6bf07ea17ec000871da4fa10b42158a948bf700143db85fb0e3a49f47d3802724361c54815842b085a454c75d471d8bf60f047e486bf07da4ac43fe45fb8bf61afc1f7871c8bf7001401387b724361c5481585fb0a8648622fdc0050d7e0fb41f787b7004e486c38a90330e260ce4364823b00da373c0208e4b01a617ec57d8c1318221e4a57dc3ab25be2fa414947b795f61edc95f8afb8d7e0fbc93e8e0e8f27010407e92d31c951afe0028afb0f26379435f92e120e22f8c214927d0df31be47454be38852422c93e81751dae1aac73046bf8d7e2bec6484793800a1afc57d806d016e2f8c824879297c73d4c5f1907117ca10a47454be58df2009c038870f0f3610a421e8e590a523b5a5f1c4291da52bee94f927d00012a568af8cde952708cc75547b7a2be1ee235fc0410d7e028407687b715264ac420083e5100201a423b815917ee38b2549c7b70d7e446c96e40d781ae38b486885330c4218bc33987ce8f6f1afc07680a10082001401387b70476486c38a9033012a096c8b582908f6f1afc07680a10082073420083e700d2163c4ca46bf800a1afc3db8de524fa41c4549842d1d211ede35f8fa7000a009c3db921b0e1e1e6c216843d085649f474285291ea11ede3db86bf1f4e1ee2549c6bf0fab100495883c11f921ff23dcc42d08563d3a3dbd27d0d7f1afc39bc4291bb91cd629f87e28d7f001401381cd20e2486c387879b085210f494f842b00da1afc72985291d5d1afe205804101fa392c35f8529182639bc60892d28d7f3cbc2fdc0411c96102c07e8c5318ae4b4a0e6c4291c1d04b6294843c81fb00b47b5403b8d0e12aa002c03b0bf603f41f6812d0f6e1cd40028cb51dba48445f140058e6a00ec07e83ed0bf61edc1ee812d000a328472683f11c7e484421b8e48800b1cd401d80fd0bf6027409687b9000a00247788a9281f310dc70b400587da1edc54a8be5013a37bc11c86bf00024844400813d1c3610dc79b8eb302362bec0ff87d5039a3d9c00280f88d7f02741ee81bb0496021439b9065081a104435f8725253609ec167862b0c6643bc17a90c900961e225f2ccd5000210dc9088cd0952b48e45494735807617ec04e873501fa00ec1f685fb013a39d48de83dd078e41dc631827f206a025c94b91af0026011c83f82cf068a0c248c586330c461a1c23d87cf88ca12a23bcc02d1ff90f761ee877881fb00ec2fd809d01fa200409687cf00023b742198ecc8f9f00ec2fd809d0f9e03f601d812d01fa053c6da40fd807604b407e815b15274b2c70b40fd8f7200ec2fd812d04fe2a4c09e809d012a004c7178ddf01fa3742549c27f213a325a3dcc12d1c311e2e0ad809881fb3e2c11a81ff20821e2c0028f6701f91ce62e1907f03aa426c2c686048bf704b467b43758bee17ec2d6412d807604b41ba87b907ea2a4c015873895271ee41fa83ed1ffa1ce23dcc3f507de0fb404e87351ffa02747a98c948f6f00ac7fe437580760dd40964793885a10a476a473b885610b4772437586ea4a7a1eec009013a053c0494375813a1cd41ba873b085607ec83b8edf1c5e3a3c7618f8b0a8608fc1ee43758e761e4c1ba804b085642042148e2f1d511e4e90880008e77027421490350096383a072c0e522f51ce6216842b1952484466f4737813a1de40ad85311de2004c042840f0822143c115869925351c2e33c86750a210f76357879286eb027481a41fb813a09fc94b412d885a10a421581fb085204b20fdcd3922be351a0a3c7c50a8d04b693e8cf481af083c2058e2d21a2020633984aa80771cec04083dd17ca377c6e18c970e1638640018dd11bde38640968e1700761c1c3da91c91c2900ee70b83a31c3208e400180231802301470a851b2392048435787b90f761edc3b4873708a20dd41b8922d03160e0c0a380d705ba1d5401d81fb1f9504b670c8e17084604b40188def0472050c12586cb010a31345498a950b4e1664606412d825a36d2385cc971c32000c6e8915f1c1210cc7178e1a8007008c7c58543046a07fc3ca87390e16000a967c3910db541261ff92ce97cb33dc1eec73b17ca0f7482492e1885a10ac7728429246f457c76a504987ba412493e92dca09341241ee8e2f24fe48dc2148e58a46f37a4294843d0f3610a43c68f8b1d154596237863ca0930f746f24e6d8852370271bc42b1d7533be91187b287bb33bc1ee8e372102012c8b0842d1bad38de1ee908119de30ae2148dce87bb0004215842d00960f748258c2b1e9d389e2148e1099df38bc94f4c67885a389a615d27d1e551bd61d586c30de93036018824b20912f965f28cee97f31f443f94be597ca10b467d4bed81aa1f343e34be584fe020405b91af00010c1e3e580ff8fd61a02040c73b17da03fc5f58c67185602048408c1a810300ac04d862f060e020207fcbed0e762f945fc8c0d18c618bc18380ff085a420461140ff8056026c040c041049606ec0408085081a39b400e80ff017d2f965f692b108522f92631c6750cee30a613f923697db2fb46318d1d20a63b745f1802b185201048b2909d04ee4b848464c6397da1cec63192e51c6e42046e852e597da33da725c02d0816392a631cbed1a82)) (q (ReplayFast.packedGroup 6 0x394c8da8e72837301240dc4759807249f490542c1858246d421682431bed0b061219071058210a474a42c186de10b48388dd6857b41c43c48db88073257c01c8c850f12009c03680af0eb241c465782bd00e21c5481582131896308215ec213045e0b0415e878d086a330a01cc95f1aa630444af806d0f1202bc3ac8d5312ee009c01c906d0e221c2402c81f90fc614fc5f28be115f52f96305857b0586180c2d68989872225be19683b692bf10bc3c4895f0eb201b4057802718fa25bc038870f0f3604b4646496f8f1241c463f8213045e0b0415e878d1825257e217875900da1e24057802712de01c438784290f3626244b78c190426009c038870f0f3646dc29f842d0f1231344af812d17c9257e038870f0f36182c4af4c4d989a359260cc42d20e235c4215927f1add25be4b78c13885235424b7c22f20e21e246a5821305820af43c6c213037608941c58f9103b607642cc91a08eb31e344b78d53086a09bc3ac49899abe04b46c9496f885e1e34216826f085236423c6c78d07fe01b43c480af12de25de1218dee8f1b0ffc0368789015e1e3421789950c16322a3c6c3ff00da1e24057878d12df25dc14d89948f1b265435f8213045e10bc3c4860b054a2624609878d0f36257e216843d0a5236a23c6c0270e1e1e3485e83cd02f205fc29f896f12be076c19280c901e5304e305842f0f1210b46b246bf885e41c421686be97bf2f7c79083f119ad2f7e1f783f519992f6613a907f21361a641a24bd7859e0b44116478980d6304c60c878917ae2f7c1f890b117b12f7e66a8bdb17be0ec25eccf1f188230fc1d84bd78f1230640358c1321620fd41f78ccb17b22f5c1d84cb9987e0fc45ed4c19983241ec6094c1d863a3f8260cc0270f1232e43ec8e4b182630642158c1c9c971e2472590711ce932e67258c13048232e473aceb708523ab23c4ce4b0bda1e247378c129837417c009827518c60ec4167907e9833306c60c83b0983b029413a9297183a307c1d84e6f814a09b494b4e4ba162304a65cc22f20be004c7764c459f9e401a609cc13236a32e47378c45182632e41b792da997331141fa83ef1826392c013806b00e21c54815836f199a32b42a185d30d5632e2737c06b192d398697187149cb32a5475c4e4d8ad616c2031c01300c5392e120822f188a392c6094063801a018a725d1b51c960fb41e3806b1f7e49cc6564e4b87e20fd41f691b524e63a92609cc1300d6325c609806b1bcb10bc645c42d19150fa602283e8982731141fa8c131bc938b633c867707c5379662283f51aa532d631986b68aa7154c659c5792241328610890aa98ef19d43014c45a0e2311463b8d4a8d7f35c421486be98ef31dc8da929e98ef354c622c7fd188931ce8c584ab18af1a1c89847fda36a1ff2626c60b17c5312e305842f15f630546f74c45885e0f92610c2450581304e21d8e1a982310d47044c0d8482352a5fbcd5317d310b46ac4be5991a2f948db853f08522f8c6c94be5885a36a25f1c3ff22552f8682386ab1bdd2bee21d8f48952b1aac82347fd887648323f3d0ff02191f5620192348f27048c81e475988763c7a35fcd6d06df15ec93a433588be3fda148c6a90eb106269588c44817308b46ca80b882f7102c07e40058522377c002915f02f60a4407c417b800a0a4493e8e1a81af04ac96340058522382400284330522386a002c0050311034e3438334800b001435f823b01a60a44013921b0e2a1c443b4870901ae00240098c971c120fc473d87e303f214fc0ef82d51c3a09fc0bd833706de37ba39cc3f11cf5035e13f80d705221e2c70484311c2d062600286bf0522062496d83e5a0e237420c4c29101a6325a0c2c0b72069035e06b829101a64b6206bc0050d7e08ec14880d3004e486c38a903300da02dc6e18e1d25220eac06b83b91311035e12d8095002601b46418dc31c3a0eac83f8739020237bc1dc811d12cd034e14883c70082034c05080ed030a10041f2880100d211dc0ac8c0301ad0616069911b222e1e2206bc21f041e102c07680d681a70a4400280270d7e486c38a902b01a61e4a078ce631de5034e3ea80d30522370a069c0f101a608543f340d381e21afc0c28005004e486c3898339027a034c0c482911c39062629083ab0311061607881850fcf13d43c447b7863e1a020c2c0f1000a009c35f829100da1edc0c281111b691ede0208e4b18c6102c6018be0830b486c3898339027a4b4470e40f1800a009c35f921b0e2a40ac1488185042a1edc00282910d7e06143fe8215004e486c38a902b047601b464180f10a7e173a078c21901d203c420591410cee07d431c87e68ffb009c90d87152056010472582150f6f454c75b84331d49061600280270d7e486c389833905221edc3fe8185052238242198e1a8ffb044470b81651b690616069813d030a0eac7a180e9008205ac63b8c731c5a453c14092d48f6f001401386bf24361c5481580410522392c3c9d1531ba11c76341863c8d7f3864148c6bf07ea0fbc14887930e3a32ca3c9c2910f2610ac7d38de28f270a4435f83ef1bb91be612086f88ef3150c12080710e2a40ac90c45fb8cba15aa148c0050d7e0fbc1fa83ed0bf60a4496280050d7e17ec1f683ef25820a4601380410ef20284076806903f20a4495883e5100246bc23b815904b63e6c3c9823b1f32) (ReplayFast.packedGroup 6 0xd1c5c351978c4618c42b5517b8192140c0b7517185fe0bc4110516b8b6e442a754c5c31d512fb604d8beca113053c8445163871e0ed2659ccb301d53e7e01990ab083e45022a9c32303a23e7a2a1c5430aa5454e22f9150a287103c8a0404380d20194021914ea2830efc8b88b00a15710448554fb783ce0a247db513386463e7a86ec1d124992cf61b483571679403e1a180b8a00f191c801867e9f5f0d241b1835b16950ff68038faf201e2e3a1f4c04507fa00bc86e8065090616241f4501d883e026c80850078d824072743c6e7200d2fb616891628373082c0dc42c184fe0b0213cc27925a928562928e8685bf194c5f64217842e0b7a225c4bd08951fc650a87f09013012c404408d80120232895c5c90001443634a8418a1ff1c3c8914f77815a3dda810c5632041434627c8df2a197483c38a870f089a40ac3cd91d29e5b09fc0b28f2c81fb011407e50c9814e03b42e6c40b2519008601081ff00b1153e2a785cca17b093c2f450af813e0012855c5c1160142763ac85e8990b40e40048c84a11f17f47fa8bdca0f711f48f95077875637e2838d0350b8609fc00980150832025c082907ea0cb00bc86550498d521abc6fc4a9384762a4a589c1231625411e387921aa08317dc1cd86d6a07b002c00880649fef3fdc701501d9f5e4074807c6e7201d407636f8b8ca01f1bb45e650078dbe1b945c34ffd853a0ca488e43cf804e0f3c03a4ff7848208ec7444fe19c06346411a8d149f930e2c4014fc78e2e463a7e0c47b094d133622684cc9f7f001405847df8fbe46e23f1c0410fc53e660a98fa09f2b416400490da9f2305942874f6b84763bac7a9c71520563f627a6c01f00e93cb602080989cc339840394ee5814e3eb276fc0c32446481276bc2db024a1ca43ae4ed585b246541024bed86220b72526c66f0a6e2fb2516ca2d046e08cc7494a2d9d7e08f47444361945a0d845268a410692290a526c35b069e2932761c231160d3af62dc853c9d7712548e64eab84fe42e2754c3bf0836467a1ccc0950732024a27fc4ff083101be08c806e8197112406580be806300c48cc4c37946a30da752c3911d230e2c34e4e8f80960f9a73dc3ff0af616ca73ac1ff1f350b4616882d3078248fa3bcc12b0ef139ce2db8421233d39c68a28004990b10746424567880a159a72cc41d0ab634c620283d6990b156c1fd83d698bb0b44167910c982b10742ad85e08fdf1fbc0394c0b85a20b3c8e24bef85a20b3c8e34a35946a10bc5f747338e6604325fec2d1059e09248e24a35885628d42148bfc97d70fd47e04a358096412c6054a2b8976317250ac04119091de625a92a08b9b15648874553848246747b285ce8a370bcc17f83b689e70fd401c4389883611741c49150825b10b409643898b9a2c32096c12d08663824025905901f10d167a1851b1e7904b62169145192e33dc0968dfd003e1de46e8412da28a325c6f78389068a37bc2798cf71bde007c03a8715205630540964389848633da1a2c2131bde10cc1c4822f04862fac5f38d310096154c13681bb215a466c04c9243044a171c1a28e6305be18f4225c47108950b7e16f856103b50e261098def09e610cc2f6828704da06ec8568245044a171c7048ef3068a0b3c0e1808b2562012c7799243234a059473186dd06160e22279d2b919ed0e2650a8a2b146a079c1c4826109e6080a729c55923cd112e05e844a9c9b143c23e85129c97059404c4df78a5a11bc8cb43cf879e1c426ebc76d245536e625d81650a1936de05e912e9b5f158c20285b48b9b14fc2e64da98b7a442a6b8c00b225d31fe19b8c7e9abf173c6a3c53f243934e620e8405226503ee79680fa99bb1a2431e4cd7822a0a42666c66105cd32be01784071ff932361238d38991342bc7804c85877e00bc81f4c7f84924a8a589c0251625313644e81c91155312e31986b88fb3090c1208e92805300a43ec43cf8f1e0f3a610c42d0856351a60cc2e100d1045e6d78117024636da4b2c13312c918b633986770c4218b47264c0d8a4a3d325fbc5271e6d2f966e081111b652f8608f8e1495f718ac7e3444b88ae112a4c8d29d03b107ce6d191bb1b1907c60f881f3061125de08f8df08f2b26444bb87949323354c4bbc42f085610b46ab84290f2635623cac435087610e49068e0924fe385a3c9d27f1aa11d66837929a8e8f1ab44d447358856322235fc6c31321178e35684d289a340741e643e58bc6134215ec52919b9028e3a38262807300e439a80a2825b1e4c79e40a38f12009c3ac80a3025a3e2c3ca871712be01d2096c75912ee028e15e803907ca028c3ac802720e201c4216870f0f3604b475e43e58d7e0f924bbc0271cb237ba4afd2b91bdd1d6612082431b951cd63ac873519411ff633b86730b651f8e0b280928eb300e48a287588f1b170c7ca47598eb21ff48da8bf68eb30904606842f1ba10dce106914285ab09bc73842c1a11e3bb201cc2c1192e009c01c87590f1a1f8c29f80710e221c244af82c105aa091413692b701310b56109802700e21c543b4900f089a1f8c29f824504da42b40dd822503b6104420b85c7066e0b546f791a5023a0dcc34f86af09e238524afc2c107c91e3616089768eb30b043c48dc285830b04838802700e210a43ac878d0e1e1e6c0968eaf236a10b4713478d8eb210b421490710f12)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c3e987f70e5e1dc42b881490c3203dc19e835323622a023a8c383058e19bc3a880c70ed60bb43b187d30e5e1dc42b881490c3203dc19e835313791d464f789f11366198c26389ec8de707a433787c70fa6488c06180c70de6273203ec07d0bb638aa379c7c70f961fac3e68fcf0392194416c8351236226ea2e8c383058e19bc11787510de617445128acf138e07ac0618f712341174629f8383058e19bc2e889ab142e030c0f58ad68ba30d446fc8dd9052a16c4303874f20660fb46fa8def20361e7c21e86eb0ba11d4650c89bf15aa27ec56446f3845e27146fc8dd9052a1d444e18767144a2bac37980f709924c6a4e1c5d3143a270c56689fb83d61d7a4e2c35106a6289c7ee8a1e8ba708bc6fc8dd90dd60a543a7901b0ba637d42ec85d715e526de4db8a05151e27ec54449b7936e27144fe8a99157e28441c08fdd06a22b14503925893fb191c4fe8a0b156a2a5c1a88fdd07022aec16d8a07a4c21d524fec9fb141a3f7450991d7243127ee1a889d38c8e400c8d849c595462a7454f8a071fba2a1455249b78f8e1f343e58fcf0fd626dc8728aa2936f19440e482d906a246c450847e58dae17cc36c8e4309ea410443b87e515822a345508a0f157a07248f647e5936e288456989c515e2468406187e4936f274c4db8bc313f62ccc4ef8a72936f0e0c16389b7166a29dc4fe81e706a203dc8d080c3181e3dc24dbc1c9146e47b44db4a378cd60e0c16380c323da28dc0f38ad7a2e646c24e9cb2116aa291c4e989df83ce1d7a43bc877168a277c5b78ad716ca030c32392f501ba1bac38d8b711f9e1a347ee82dd03922daa554c6991f9a075482086d720f212ec005801100324c7c812487790ee2aa434c8fcd03aa410436b9079225a002c008931f80fa176c04c91ff01621664033531d86420ed298dc64d06d63b5a678c12119e14c66012823d00e142ce8ad90b2a2770dec0f383152275459635492169f2f16dc30385fc894b12b4252868322c9178e29385e28a9b0e8c08e8f968a93152430a854c810319e40405283a2ea3e12259c4b30d1e13c2639cbb717721bb45c14bc19f8e05560aa928287cf106c25884b321220f4c23183e6977f14cc2578c7287cf105c72785790a7a004c1f34b89977e2f043768b88a62f393c22d909323714c568118360a2eb12c42a7516ba2ea45aa935c3210652077a803c313200d466e2328561233506fe0df827724d5365e8b88d96820b093c2de827f24d608a4009801b0132041498150858d1e4212989c1eb0bde4032988c38320320524987c72f0ee94c360f3828d04054c2e1d2823105254c26022840300cd4c1e11a8dd8a60b111c28284c08fe31d642f3473381421fc2135c34104d61cca981c5bd084a1062980c68b067d4bfe19481ed04414bf62b1840520514bee05e87e69faf08dc6de42e38cc20b8a4d4c6931fad1ed63da89a8872716f41008fb1084a15741c9917f0bd14be61cc816e8b03013c2c083e6a34b109412791a4a5ef1abc87552f581ba3f9c33f5009863219140be9009234d016e02d80b681ab191421f80d4a52b19341af82d8864f0c9c32d929524994bce25c850a81c3031407051e5834a3f4e03c813a819f033c8f240df818a10fc2358fd301bd1f5610e87d499d310bc2168ce8a40f1a7c87542d3859e0b4c25d9206a5e3436c0049160a5df066c04952ed885e2fd2975c6df12091ce600f873900e11fee0f48ed48e731fec39c52e98bb21b7c48152e784020012972ca3518054b8e03c80b6a5c320bc62fc6e710552fce51a8c5d17e610d421c8c3f24fe317a2e0c509073a033436c863308f5110681c800907f6434c20885c107aa0f5c2209090a5bf0e1c0618fcaa5b717fc36b52d996ce03dc55c52d58822171c58052d387860efc20684ef08c9486e535921b14f54b4634e8c9ea4eb15743074a3f8dbe28fa533d2750c82299a514ca270dbe28a2965c38d05460eea963c38d054a0eea962c31d0d012eae322864117551cb61c0833c8e571a5c7c0461b818e13e40a4872d0e561eb43b784690c360cfa960c0b71ce202ca95fc38f071a024295cc3f100714ade3f987ed0f8a1e8c2a5861d08a5032e2178d9c80b702cc02d8098817f032c05f844509452f865f08dc2a547103420a85e88f7f10741ed467d835a0eea19fc383067d14ae33e87bf0a554a6e42e801ca51b215400e409180820242192c3250cb60b8a93ac6450c962a02939c31d1f6d490e144920e95071bac3708a82a47f37bc65b83f31dcd48e600b822ca46b06b41dc5231884a1782542c359243129c6207850e94df0e3c0b74a6d8dca2a122b4ca6d14de1b7c538426984d206fc2b4822ca45729f436f8a7ea4371bac53e52198dd637e2675c40d082613aa08bc11719d633c2908c0970f29483e0f38c1c98ab31546f7520b841a16d2787cf0f19fa37d2787c6ad0d563c3a675c11719d6046c67c51e78dbe2bba8e7c01b0459473626584c91235472634987529a5b34b411c823b1a411d263b78748a38f026c3f850bf81da42fa7e3c0ed22d13ea607680450802473a3ddcfc70f7531ce2398fa91ff6057463951c584ae07728dec58b095944967fa91a298e7449463951b7a31600ea8d2c02b013602123bdc26f0ef546861a88cfea33f1a5436a519d83da0a128cdc66703c146662de82288d371a6c94d4b5396a6) (ReplayFast.packedGroup 6 0x34a4d5c413135526fe70e83c1137710a470949b790a623841ac890293670bd480b49af883611748f8445b895e0efc231845b216526b63138c4a9357108435990d88ff7402c6ff47678ff61d9c08e812119f1128e33984a2815f14cc0574997a2d610741eb4977a472042a4b7c3fb21a5235e3468d3a918f1394870487782ee469a435c321109b0a9488e47fba55e33b23e3c8c90dda231a3b3c76712ee33c46924767a55e342238dc4bb1f211c661c7838d012d1846322868086ef030c1be8fca85b30c6c87242d785620ee214ec38d053a0eea06ec0dd05ad0a2632681c505b2465414442d78ece0ee206ec32d0d0619cc4cb81a3035e21ac06e82d716c60b3c1c58693076a1ae435d85bd0c1a092421090f90bc90b5e532835105ad037643580dd05af3fc45a840dd8ff627ac0ba8997032e2acc061832d058a0c4406e87190e363f3c16d82d719fe18444268ba306ee1f1a435c997034629945d487fb13d605d40cb8ab30186217c93d8b5090bf0c44326836b1ffd0dde1da911d06ee2cb40f38fca906f0a7497f47fb906e1fec1928b508ff725bc42f8ae5061e127c5d0838d071e0e2c5968ab316c6079c24c848d0ff62e5c5cc92670ce233ba42fc5a5174d213615a82af15ca071458a48378352265a175c0c505d51fee06180c713d612345cc439580f202ca080c101072a45fa3f2c32905520ed23e6c19f1ee90ece19482a907651f1e2cf8ae48f6713847f6479f9f9e49023b3cba70576265a144c28924b51d560d791ee8ea30f7c662472f9c2a1bce2148e0a8c3b19c417687b108d9186e18f90e48be303dc98845dba27e02622e9c0570211151e0e480570ff514ae18892588a0b497c16d446981ee1d420a4c84d109e072442e41098ca2072476a40d9802e41fa03ec1a91ee9015615d8391263a08bc1cf91ef076a491c7f7901302ea06bc0d4819706162aa40a486890d1a174c03e80550a0a03645a0861d13b5036606c8a410c3a26ba06cc0d90c36272a06cc0c30c322d2c32085f10d0101563378b4913c22b645b38aab14a22ddc16281e901861934264836b24b237643aa875d0e064b7c38087290ffe0a4c06c81270d621d3c02a904680fb174c0a4869705760e4498e8fef202647bc0d4819715520ed418581af248e11a4084807d259d042634b868d0d1205d427a86cd0cde042430785c90bae176c277852b144a284453a8a4b137607a40e485370ca21bcc3e485468a571cbc2958ab925b227d43a8c0c326211cbe1ac835116ad14ae6fc8def0ea2148c07b8abf15462b1432891a123ba1ac2234c5d305760e447f7931d076a052434b86950d1a188c80991ef0352065c554830b035e491c1cf872f259e11a429547519bf237bc2918e388de7030c911452b89ea19bc0ba841925a6183c2eb87510a561d9c0f48899109a1bcc441452b9082211c41886430dd6473429547678ece21f468086f310d51d9e061875f2446299c902475190e6223c42d883f03d21d7a397c69700fb17dc03e8b808ba70aec1c88fef263a0ed417981490c621a5c34a85d30d1a404c8f781a9032e2aa418581af02ea491c43b87510bee01f4397475185760e4498e92471fde404c8f78175035e06a40cb83b506162aa417981490c621a5c34a85d310ee1a3430785db0e5f106442f894d129e235c379c35913a5174e2f9858307821064234c5db0c1d052615d8391263a3fbc80991ef0352065c55483b5061606bc0ba9247073e1b6482086d709ea390c2f9807d029221dc3f2853f0bae3f7480f84690de62ecc5aa8a7715822f1c26485d30c9a1cae07b8ed68de71bcc395835906a6291a395cdf91bea1aa43758e39156e03dc53446f394f22b0c59b89df13fd174e1a8835314f111a65738ad315ea27142e9414985760e4498e8fef202647bc0d481971552410436b807d0db20ed418581af02ea491c0a484691fba16643798a8b13822b6430e8ad08de719bc0f485050de62d845a489e1164a015c16280c3070e447a379c6f3167e272c5a58057018619047f486808de718744ed89af0c37186c4f1461d818618668d885f19fce0372282ca9b15562824556836b13a511a62f684690a0a2a6c5558aa70ba31f1c0e487cd1f9e47a2282c1e90cde17b42828b6d1692278459287c7058a030c2f845058bda14145a187c70c860c1a282c5ed058a174428245f1870e43ca282c1e90cde17b44ee89c9106e1f1c1c390250fa614143b580c713b1174616281e90cde46c43f587cb25be1f1c59144698cde2a2c4e08ad915a22b2c32382c503d603fe96f80fe82930aec1c8931d1fde404c8f781a9032e2aa482086d700fa17cc2f686d909ea0ed418581af02ea491c33a86c125ca0e7c4db85d108d2175c0a48c9f204a448439541498db22aa482086d700fa176480f81750bda26dc2f88e43045a175c2ec81e90bda13d400d90250a0a1bcc30c814888d30e7c15d86c107224c749238fef202647bc0ba81af03520ed418590410dae1b6427a8197155217cc2f689b70ba201f4234461b8dd60dac6fc414982922742234c1e9070617b472184f507220ed41858175248e4c7433a92e51b2a38ac5c0906b0a0a1cac1de86f30c3205244e689cf135a275c07b83590c3505261c182c70cde030c3b582ed0fa61ecc39785710292187407b8469148918661c182c70cde1d44061876b05da)) (q (ReplayFast.packedGroup 6 0x1b8c41743a187420eac18a81f9077e003c00a86fb105a257448a894f10fa06ac33681e9108e019c02b80c317a6447a37dc3a1062a07e41df800f002a1b8c417891712a2252443f81ab0cde07a432485371092019c2a2805701861ef45e986fa80cb038c449839f03f226fc20a8413081a0f141df800f0786005400c80650bc2278c4aa88290ab216743778fbd122224e447581a5033206ac430810710f2210c03380f700ae3272032c0e3137e0e9444981f9077e0f04303875f0b4601943778915151a48fa032c89301c6181c1468065119224f4298925280cb038c44986070ebe165c2c589bf07420e9414685c900ca22fc49b89352082192429b86990a8a239c93087c280cb224c07186070ebe165c2c585a325ca19d44df83a1074a0a3418a89c3078a0f0c032865b093e327c7de84870a6212443449253116a20d445d88c3118222f416380c50c9610fc33791f680cb07e41df800f002a29945168065151528b60fc83bf001e00540d5806715151d7e4df83ab074a0a341cf83c5078228147ac904124a62534344869909ea07a4547875f145a1bb453a8501105623b443d892f034a031c2f888628ebf256441688ef127a06940cc81ab10ca21f43af8846951f1bbc378895894d328b44ac86f11279224e07189c3137e0efc4498a69059a19845478c9f0d1a1a4c54b828f1d7e0d2447686e711e12a5e52288af0bb2254a522c6e7148a22ca547cc25074a30ca534c0e303f229944e189bf077e29a45458ebf0756397c546c00f002a3f12534c9c314d226fa449c893059a29e4100924c9127038c0fc89c3137e0efc532889308162a32449c0e303f229944df89c3077e003c00a8893093e019c546ca8b14d30efc5344a8b9d7e32dc0ff8e9294cb006c007855d03bd224e32a867301c607e44e189bf077e003c00a8c37193e29e434689dd1516239c449834700ce3afc0768a6495170efc37488f112ae0d1c2ec8ebf051e22ca449c3bf0782242c4738347247d038e4e189bf1126038a442d0dd1109224e1df889314d30e946ed4a418dd222548d5889a91270efc6f547e9868e37aa174cfbd0455038e44980e30fd226fc20a840d0786221c520888505d219d48d5868d0bca302c80242e99202172448288ff0dca17542d3858f11f223ec47988fd0c8614dc2a287c30f7a1f2c3f686430d020ba418f857310720f7c24488f694831fa44498a118bb223fa449c0e30fd217244df8893148229a44f186070b36169c2c789fb129a28444808a7711f6240c53992530c9214dc375886d09ea151447c87c30a023ed447b83df018e11b2544c95b0dc62562508c9c301c6224c52089bf0446096c1df8201049e28445448e931a423e6c75f4a89874a10a47634a11877e0f0476283a51dcd224e07187e90b9226fc1e283c1110e22644ff8a110dde3d6444a888f1126181c2d185971612494c444889110d213d428086490a6e22342a283df018e1f0c7da846c81c71fa40718887082a006c113822d1512176444a4a89937e28440ea8895150b181c89c4a798ce6105420683c50d26341488440e3882a0f1400d8bd7045a038c33985a50b3e29a487d86932211038e20a801b045a089c3f489bf01c629dc0ea91390c0e23fa53bc901120a4ba447f40e3882a006c11389bf01c629144ad89530dc617644ac4a458dda1b9c4ae85d912ad038e20a801b045a3ec44df83c5078607547e68fbd227213d43038a452266197c46c895312421bc449c91b11ed214043f58879125a3ed40714a75937e28b437686e31612256a539c9bf1206240436f86eb120a2c2447c4a69882a10342d2859f0bc1299e5288ebf14cb0eac72f4a51874a0e9c72b4a4b905a291e376882a8fd3270c20a801b0fd20ca450b4a45882a103430385ff0b121782520c415081a179c2cd92a2910b105420685a50b3e17923f4c9c3143e1fa44e189bf05e20cb419088970772225420683bf001e181c2ec8fb31102498c44d8a090dca02140d7888e8fd3270c4df8899112a181c52088970dbe1bac44d888f07221b5c584869910d222143f4832111060d4c8b691b09483270c1968a1e946f06944154a2d8dda1bbc49d4a21908a1bb441c4a1f882a006c50bd11d142e0ed250cc015012a065c04c4a17871608b2509c2f31f49284644c86e31135283e0d7882883db07b496d4a0d8cea1a3464f4a0b861a4a52504ca2d1a4234641188d14940f244c48a86df122d28163e388b693ff27f444c494d929a253a4fec8870dda225a4a6c94d0dda23f24fdc8f312261bb448a49f592ae254c37388fe938718344df841508260efc4e182f7060619cc33a91d9187a255c4a986c30dca1b9c61d893911fe41a40cd83b693e30abc41449ef912a072446c49ed8826103424c849f09d127ae20a8413065a3a941db49e392aa254c37688fe93bf277c49c49e1905a069449e49df92aa1bac4a949dd91a61ba446f49c397fa270a4edc4150036092411549c38c1a09244e149d992ae1b8c4aa49d780ae211a14ec3290539274e00d800f002a006492441ef83de160a4e8c66103bd273e33382e6939b452c47a49cb93960d241a688b0939722841ab890293932724450834f119927261a483471139271e4e3889f06d223ba4e3c34f06a622c24e2c42f1b25270e20a840d00360f0c2f285e720de40124e0c01b001e15748e240d3a316) (ReplayFast.packedGroup 6 0x1944168aa580f20acc12c49e1951e2782528ca8f127a278c5528a51034a20b2552c3ab074e2a8c6ec4a51877e397c5288aa3856620b254fca0f1532493454c8a97153d2a861ef8dfa953f23740328a85128e2a7644c8a118392284254dc65908c92a161e283bf15092a66545801b001e49ec0ef8a978b4a2552545c59712a92a1632b856a942f14dc2a54a0f80ca0ef24f8c3c5077e15ac2cf9262828319548d940e581ca01940a080e5109701944df83bf1e1d1fa63548dfe82830ef443240e581a2214c4df8413077e005400c80e50fd2218c37886e710b6219c43084d90cea46ac7b4868d25ca215c04c81071096327c0ea866110a2213c1a38e351af640240a08831101a06ac72f47e981a2214c07286550ce60efc61b8c9f24f61a4c42787e910a103964df8413081a13bc43284f10dda124443140d181ca27c450780d08c33254c4ab86df12a903464f88a17031e104c30c80d10a1e03941df893910f2255c27d8e008c3303944f88a17033e063c0ba89bf13be3fc40fbc8791086254c46c80c306261862068c40d01ca27c450b818f00ca26fc20983bf11ae034496789550a1a3c3c24084e881a327c492392e500ca235c1968391081a285c0d1819f031e26fc20983bf01a212042748f0f1059034633a84130036005400c850d01a209c4184820d03ed29e63728952945b24e443088d912ae23ac43c884306a203dc06184fb2621285e2098a1700ca10341de84eb0cbe1ae434980e5077e3fc443088d911d60d446f54a1781ca26fc4ef927b077e21844aa88d906d637aa504c4130cb24b4a4f8c415003627c411380e507720a8c41449f1877203944f849d18036003c32e89d09387072c3f048b38426498a3e1c01b1dd91526206800f01060abc04440e581ca1a741dc40e58a92039419682b1143d152620a801b0a92039400d832d082a447411340e59386021403289bf077e282450c80e5054a0e347fe911d0642498c3e188af11521b9450b85f7116528264e18415003615245044a178dca1bac4598fb3116128264e1808500ca26fc1df800f142628247fe911d251e0c842fb8a550f86204c45788b3035e1b944544a099386275e20a9280810b1034007808493870ac403283bf1c060efc1e0912b1bb526ae2fb822c8ff7140c7e64757877e0fce1f985330ead1f0e7fb8fe08d3b0ac420a801b0a930a941134469a596089a1f9c7fb19e50bde17b83f3127e1b7c49e43f38dca1bac4ae42f792b2256c370893a81cb00540d792ee81c721cc42d88e708d220fa032c0651386105400d80e30642285a071c9c300ca284c4eb89ab0c0e4b9420a801b0a92175c07180e5082a104c1e1830307220e2c34e900481cb0a1411340e38a9215644d585990bae038c0fc8a651386019450983b913ae282497287c3137e10541e283bf00360f0c50c838d223a0bd417b822b01ca3ef45458a0707e608c445888af0dbe22ca1f9c3bf07823a6474d83f3195515264e180651426282407181f913ae105420685e914ca0ee497285c90036003c00a824f145a2864116838b076a0bdc84680b11056205c41291b103921fcc3e28548945b26ac30383c11386019450980e307724b943e183bf071a447414282f505ee28440ff80e5195232f2072c00f002a02840724a11877e0f0451649d79356181c03280e303f20efc2ec85d513ae49544498e9b085a3a82504c9ab25ca105400d8a090bb229e41154a098ce64b945048683193d282603289c3142126ae1df8c37082a103450485e10ab226ac03286731386327c508c32d082a104c9238e91076926ae20a840d141217842ac806513860f0c5088a771356401418183b494ef0efc61b4a1180ca270c17b82ef193e26ae4df89df082610340078019077240540d7819b020e020c4d5811710c1282603280e303f2270c20683bf001e28444eb88ad07722824042c08903460212508c0651386105400d8a11065a285a508c9c300ca284c07181f90bba17241e283c10b5a28442c19181071a447498e830b11b22a5c4a14a458cbe1192508c0e303f2177403289c3077e0e4498e8a65128623640e48dcc8a8b21b42e088f680cb15141df80651142038c0fc89d711fe26fc20a801b0456284447d81c71b9928461e283c30b2e17542ac890112063ef497549d78036003c8734545948a2844126924d150a01944df890312021bac47c864101c60c7433589d711f629dc4f185c9044607d41cd85f711c223f436d8a73058e07a429b850110da151447b83830f8a031c3b24a8580ca26fc5088a45049a493453b89e3082a006c1168a8503a907d61e283c10bea07d2508c06514212a5e0e486510a921f2438182dc948b019446680e303f2299403280e3077e0f044eb88fb039228b674c84291d35275e03285d711fd230e07b8e34912731340e281c711a920d61ef848711ed1f0e1df89c31bb51d7e47988b50b3a278a032c0e303f2270c4df839f112601943af87c3117a0efc76383bf07823b141f98834917b22d44f1859d122122d62cc859713f520d65468cb08f87224c4e18065082a10342f083bf0c0e3b2c1e084331d891d7e4df83bf138601945288ebe8743275c48a4065937e0efc1d283ab1cbe038c14788930b9226fc03289d9148a2a242d1858b0b2e0e8437dc6fb12ba1ba449e46fb8dde1b8c49f43a18df606641d046fb905a))) (q (q (ReplayFast.packedGroup 6 0x1d0426180e515321bbc46c89391286194450584db090e1d74490892d0f4a10fc229412f825e493409782ab0e8203940688065137e105400d82ad0dda1b9c2a089e314a22ab44ae45418a8226fa156c12f05561d040728065137e0ab42a0c4e10cc23f943cb42ad937e01941df80d113c60aac53480e5082a006c41581a5154a299c144c2a7044d04be155874101ca034403289bf078a0efc1e182890a7e15042b089e314d2380c26d8669025e256446d8a890b963ef44578aa515520efc1e082ad13fa072474c84351ad50ab620a801b055904be2a082890a7e15840728741137e0aac53484db0cd203444f18065078a0f0c37686e711ba25747de88ef068e04ba156c2ad106a08b2097c3bf1d2607240e58899025e22c22b0c54105561d0407289bf09c215843d0c9390eff1bc44a94561937e0aac2a080e50e821384272828900ca0efc3bf86f111b61e840e481cb0ac222bc097c2ad04b204bc53347a18f2e10341df8e93074e0d1c72888ed232607523bfd2e5137e1e5c33a868d193e18fc8d588d3127622fc3bf888f03920a34907477fa35622fc97286750d1a327c31f80650b1e24dc0f5858f126e0c3434087eb0fda1f2c7e7900d1eae17b43bf88a88f2f1e5c49f86e712751e5e37886e912b5158644786f1112d1506155874101ca01944df854109c2158446b87050b4a223c374889a8e0b019446b80e50e82138415589bf0adb255c37489388ac3150432a80e50e82138414482ab00ca26fc2a286350d71151632a8673077e327c46b869313ba0724749834711ce1ba447845418512150446e8a971539150614482ab0e8203944df85410a8a01941df8e030512172c0728a11113a2a9440b45458c921bbc26188d91272121c0e484db125a282c490843f0ff21d722a0c2890c920aac4df86ef0e82130c072854111b224e424384db125a248421f84530f4e1c0c8d6849f108515061448649055626fc37787410986039403283bf1c061a842d28883111e0b1426d848711162234338843f08a61e843d387050e061504505428985561d0407280d100ca26fc1df83c10a8a0a242b08a85128e22443778943126a163c24d848712822434550892a8ac3278c4ff859b128e1bb44a24545878a0efc27082e10bf60fde49a86f112890b8654289350dd2235c4a4428985561d0426180e500ca26fc144894711aa1bb4377864d1286251449a84db090e2474495843f104a114c55287a711261c0c505428985560c5407280d100ca26fc1df9197150a278c70182e112b22a2446d86ab20821f1c14488af154a20aa170c9bf00ca0aac54280e50dda23745538feb11610aae3a080d100ca26fc209840d078a0efc2b082ab0ad62a1432e86650cc61d7c480890313c6233427486df0b3616148d88905110e23f43f587f303d215b43e587970aea10b41fb42ab8ac21d0426180e501a201944df88fb13960aac48184e109ca23e447a864f0a8a221c2c785a511fa24043728905235622dc17081eb119a46c43f592b70f96072c80688a10bda1dfe156860e8a8b034447d80d101ca1d04155890309ca23d432784e111f2158426182e1119a07242a289e1120115161df856101a20aac48180e50e82138447c82e1119a072474989cb00ca105400d86550d721a4c47089c9045a0a6c3bf825885c3034403289bf0cc2493435c89010d1a1b9448242ab80ca0efc4e58e030ac21d0407280d1137e0f0432486ab0d42172c45087c5120219ac36f86eb120a23e426d88f50556221c555831d116e079c7498c2d0a82072446682e110721a043f587ed25be03542a24835873617dc8ce42ab8ac2039406880650556206a3e2c0d100ca0efc4e58e03137e1aac2b087c50b4a221a3e2c3bf1d2649340e488cc8ac303442b088fb03861d0426180e500ca26fc1df884b120619244e58e030d56172c450883512021bac47c84db11ea1f140e88887256e4b123e2c8fb0386006c00788cd03be48942c7875b11fa1f1450b48359096272c2b087410826103400d800f106a13a432c91030b4a077a41ac3bf078226fc068884b120601944e58e030d563b9c2c585a311fa20d4479484b8ac21d0426180e501a2138427288f911ea212c47f49e1a56e46c2425c0d111f6193c0e18065137e212c48086e5120a4adc34691b10d721984466484b8036003c2d286a3a4f6077a2b0c74101ca034403289bf0ac2138432e86b911f21a3448286e511fe165c480456181a223fc068890300ca26fc1e283bf07860f0470186ab0d463b9c61885610ebe166c2cb8585110e240447e86df0dd60c740f483df120a23e447b8fbd0b8212244f088e08e831d04068884b141e240a2b6c3ed01a201941df83c3078215b41ef85b111ee465c80049e190da3b7c41c49cb81a223fa3a0c3bf137e019478787408f0f0f7c243892a8e83283c54f80e501a226fc4f181d913c22a8c1df8a6683b326fc4ac86e712ba03444f1841500362ab209fc8b1038626fc4ac86e712ba19d418c866b01a2278c9728a8f127a0f1400d800f078622640ee81d9051e199464f8fbd0b0a1a24477894d058e0de44e581e904061cf43a0876d1f961e1c80c872d075a281409f85f7161221f2556caad044d2ace1e283bf038a071c46e89470cca15aa556c4150036410434c822a95570a6c91d4aa9802a024c04a85f716112a9e4df80d113c6) (ReplayFast.packedGroup 6 0x1d344ff828d04c9049e4228317018a1d8c3b88fba82270e740ca917a81cb0e747af40d181a2051c08789bf14d204fc0e986ed073e01941e082ad01ca236c08985330926123c5f2884513f605fc1f78dc281cb26fc534839f01ca0d9418692590eba1ca44df86ed14d20ab4261810f027e074c0bf8127078214cc296847d10be2f946e38467125d0ab60e8847d11b6124c497884502fe031442f4147821e26fc3768413081a13c449184cb05590346087801b001e1504068927b028e16742d185a91286077c49088d9112a07242658dd2828f49ec087854101a20d944df80650aa60b842c585a50b2e37c435486a50996234448f888b123a0c3492c85370392051c3ad42e18782248448884cb05c2382a2a9c10f01a226fc377800f002a154c488890b0b4a158624f80668aa726fc377800f002a114c033849f0a9701944df83f31236165c2a2c3c91269114e032859f0b4a0fde4a183c912410b861f88c98855b0f0439741d1877e0f0c097c66708c9044e08789bf14d204fc0e9839f13c60194209840d078a0efc00783c3078213c43338fbd11da14cc2968493091e21144fd817f1b56342c07b808310f62c240b68607215d03962498a2081a312445044065937e0efc03280e5021e04bc22981130a82380c06887e912b903464df811301a20efc07282ad0dc60fda068c0e5021e04bc089854101a201944df83bf1e1e240a0c0c6fb120a240c37088f882270ab4229812f0ce6039408780d100ca26fc20a8413081a006c0078655141e044c27581d10932120453b8c9f0d2614bc2d2859703be08b40c082e10a8a29020c0c90511c2233441c88f706a2060430b452f8ada23fa089c52f025e1954072810f00ca104c1df80190d721a4c0858deb1b62044c6df452f8a66283a0e8c2ad01ca03441df88f903a2234a229c0d10a5e114c481812f01ca043c03289bf077e1504787452f825e0efc32a8bfb1419114e22980e5021e04bc2a08065077e14bc701454188261034277849109e114be0728365077e33f2229c0e5055a0efc1fbc1d111b90fce4aa86ef12710ab693d812e83af1e5c638412f81ca043c06889bf025e075c48089030dbe1bac48288f903a60754072810f01a2075c4df812f1206240437588f90dbe24140e98065077e278c70186a90d421aac20a801b055a21b44d58a72855b23840878413081a0efc07b833f1c7a1dd42788729024a05dc0ecc4931071075e03289bf01a204bc4f180e5021e1054206801b001e29a409f81d303ae022404182b30c1e17dc63a41d781ca043c4df812f14d204fc3ab81d38826006408587fb020d04fe54486ed0dce2572097c0e5021e01944df8413077e006409f81d9059a1984097810b141a075c373879711e2255c1f982cd0cc22834087840d077e003c04480830566074c533819910fd075e1668661141a039408780d100ca26fc206800f120a1b9447c82ad0112154c44383bd05ce0c7426184d90386075c47a88fb0c22191495b42ad81a226fc1668661141a241437288f900320394087841300ca04bc0858756855706ac40d42138cea1a349728c9e83b3034403281d9119a0ef44df806501a2039453b810f081a0efc0078213120a1b9447f88f91bd60d9c1a888a111c2088c3498fdd11f614cc6df811d19e6455c365860f1b9a48f40e4858f110d084e3468675021e104c20683bf0032327c32f84eb1ed237ac083835103aa23820ecc9bf078a0efc1e186e703b2197c23284d90f2e19d434692e50669076650780e5021e26fc209840d077e13ac6f583a706ba0d2c6df88df119614bc7e641d38696230a09fc0e501a20efc480813f11b607461ae8dea827f0394068890100ca0efc09788ed069637aa097c661204503960688065137e105420683bf003603943a082ab025e0ab409f81d309c213943cb86750d1a076449d877f25ca46ac64f89d1042607420ecc9bf00ca03440728741055604bc156813f03a613843cb868d09ca070c26183190de224e448d86451fba0fdc95b868083a7070c1df801b001e278c5348e0309b6074c4ff81df24c60c5445a8585129a07a40ec86ed124a23743228c1d074a1f820ecc9e311b6248c4ac864b0d563b540298057144220ac0d082b325c5074e4f1859b0b1e25340e987c90f7a1c0c3f681d911b6282c4ac41d98dda46c446e41d383a61bb449289470a6e19142a541d3928a25643248a1683a3299c8c98c74827f07444df82ab055a019407287410a8229a406889e3025e0efc00d800f027e19940ee8561105a0efc4df80e505560ab406880650e8215044f18a69025e074409f800f003619940ee8561148d074603283bf137e0ab4072874105561504701812f03a607440ec86ed128a172c457413f80ca0efc4df82ad01a203943a082ab0a82278c701812f03860f141e189ff062a114c0eb8585027e253437686a103d22a244578fbd051e23b4101873d0eda3d8a229c9e30036003c22981dc8ac306941598a6688a729a41df853314ce0acc52542ad825e006c00782ad08a6165c351445385561d040728065137e114c27088d70ad9114e156812f03860aac3a080d1137e006c007927b03be2a642c389ed129623644218895117a07a4186835f0c9a015c76a42ad855626fc20a83c500360f0c2d2870513b20ab486e865b05d10ab64df85a505561c142cf812f0386)) (q (ReplayFast.packedGroup 6 0x98e3e99313109a22e2103c31100ca0f24381872324ae0bac451817505ad0606360805b00ca26fc0c0849111fe23d40c1c597093623ec09fc3c911e5016e03289bf073e016c36086e3030204fc4ec849b0922165c084c91501a324941e4894680b7016c4ae89bf01a20e7c4ac83190212251c3218183060e049a0c1c05b12ba26fc0688a69073e256418c8109128e060c4fd84851262190c3358b0922ba21f4477837d058e031c3b089bf13c6051c2d389fe8307256403289bf0792249487287eb0fee1f2c7da8127161221f48ae88ef030611f449841838cd6031c911817d937e0f141e081e50b0625340f583df140a11b427a9252824f278c2f685f70be628144a681eb201904260be89bf073e034402d895d13c616144a68a6912b20c64084812713fe051c4fd839b0bee410436d8b090d3213d4280887d11de24c41be82c707be031c30e417d937e0e7c068805b12ba278c2c2894d12b20c64084812713fe051c4fd8065140a0a340c188b104c6081c14285ed02f90a163a287f70e7a1f2c2b886150d01098e1e083f507e220b41598ecc83070a3418c83c10306081c98683f507e2070c559860d1d99060e18c873d0e8a1db43fb8681078a0f0c309863f1ec63ef4477417d8bae2a8c307414793c607a40f3894d03ea2812093c9bf0b36278a084c0d1137e0e7c2cc89e281a3016c545805b00ca26fc4a380d102120fca068c05b128e0194068893d0213126c48a83c909222492068c05b12ba162c4a7894700ca0f141e185a50b46226448a83c9124a126432c88471f7a060c47781e90cde0de41638499108e0c5c02b8481126203147b780e081931964881405b937e0f141e086ef01a2016c06481270df60fcc7ac90410b2e24dc3118699126a1694473888f069a0c540f485a31216152c24c883f00ae042488188d2824f0324068805b00ca12440a38127093607d40c88487073617dc8208b090db61a2434c84f5093e16940be814506fa0994445891f107a246413188e484cb0f244488941108224ac4748263862a07a40cac0c507be0b1c30e417d9112241c486883b1212238c487831503d2192c0628671087e0b1c1bc861e824f051c03283f7024d051e4df839f078a0f0c2cf86570b0e127c2cb89d912422254421894b090e3ef418a866f03d224b4475843f018a0b1c1bc82ed0f6211ac1ef88bc8193034402d89bf00ca03240be8491032a051c4ec849b0b2e06420a3c065082a121c3fd8b0901ca1a2424f849b028e161c2cb85fe828f17b40a389111112241c486890911c617cc325843f058e0986526890e828f0fdc2f981a1079223044488941108224ac0a388e8834322ec445891f107a24644728147851a19bc02b80c5028d065624d85a508a624420c8c91712920f24493417d937e1bbc1e086fb07e622fc2e089290b4a26fc1f9888f062a079c146858b0b2e168c49b89351216152c1ef84990ae620fc3e9874524b90326068805b137e1bbc06483f3117e21cc2d2888f051a26fc1f986fb078a0f0c2c585a3126e242c337854b0932196441f8fbd0186015c4738147858e44ea064c0d100b6051c2d280d100b612440a380c90b2e126c032858b02fa24744608875121a22444a0848705160c540f3892b018e10fc1ef846b093e1ebc420874324b905f632485cb02fa0f240c8417d911222e40be890e832322ec445891f02fb0a2c18a81e7038e14dc39f414780b626fc1e283c313b2231443c8491090e0dec490892d0ce2051c4a1859f0cae225424f8fbd062a079c146884311d605f4163834d06ee1e0a0a3c0650792049e24d89108193034402d80650036003c00a80190936032442a859725360f2424888568193034402d849b002a026406481270b4a051a093c8a3024e20720a3c49100ca051c40f83c90b2e20920a3c49b00ca051c159817f8b2e124445583c91149051e00780150ac202d20a2c875079221ba064c1a5102a069440780d100b6126c0d081a502ea207440580c30b4a204402b81e7051a1c7a02ec90f0b1e222202dc9bf0dda0e7c00a886313c629a409f805d00b623b434c9041013203244578a371056049e15983948193105400d926880b701744df839f0dda105400d83370d160d340648a2100b60c5418689ff11b64a14115405b937e05fc53482c7066e0e7c09f812710f60df44f1805b24a6140449780c7028a22bc14d833d0ee21d8c0a383ab1bb1051620a801b045e08aa02dc17f14d20684163887b06fa0e7c4f183c507822814415805b115e0a2c39687710ee61dbc3a68785075a05140f281eb0b0625320a2c763028a09820bfca69034221ec1be813f073e278c2f685f30bee253450281eb1056016c457828b0e5a05ce3a4826280b70acc03c805a81930d3434582c7073e26fc3768a69027e049c02e887b06fa278c18b817d018603243b1814b828e17cc2fb894d03d628120a3c1e5137e278c1e283c10b0625340f581e9140a27fc1cd9253054213d4142808b02964c3c19e4127937e278c1e283c10cde19c44a6892f0be6160c28082ff0db503264df86ed00ba21ec1a6837d0ee23ee202ec9bf027e29a41cf89e30dda0f041ce819114ea1fec28185c1235217b42fb88ed125e25345d78a051eaa0b1c345834d03d6049c4df839f13c629a409f8503073a46a44a681eb0226032407a81732032022c554877300ba) (ReplayFast.packedGroup 6 0x32602d88ff00ca165c2d180c9027e23ea041c0df00b6104c20683c101c6020c48280db11f223fc2c588fd030220e40928853036613bc26485c111ee16942d18a8d110e23cc02b8750824b016c04180e311fe165c47d8065024a03240a5413f827e23d2092c05b01c6020c466812502a506062cb88fb00ca126447a83c9094223ca0a9c8ff0b2e23ec0328153029723d41e485a311e5049602d808301c6036c47f859711f6192406f89050b1623f4209840d09d204ac24c849503aa20e42d288f311c20c4444383530a8d036e02d8083024a020c02d80e3092223d4325848711ee05d40328413081a214c27884cb055623d421f83c11072382c22a87a709361c8c47983f101b5020e0718413081a052c24881a709e2069c00c800f081a06bc04184130336041c28a81170559052e07180df08260f0c1e0814b06020be41c8838f07160a1449f88f110fe143c32d847b11be24cc1a990d08297052c071832d0769054e1df83c31535052e0a580df0d3a255c1d780e3065a003c00a801902a61b5c36d818104d22bea0c0c41302ae11d20a9c4150f860a5c8e7814b937e037c34e895701c60194209801b001e005400c83c103aa3f348ae826f1f32054c3c68eed2202041c15782a9033e01840a585911221052e0a586ad0d56336c1f88f24829737d46f786a907de0fd466240e3937e038c0a581d903021bac06f82d713a5076615d81af13bd052e07189bf00b6278c0a5860b14e5052e02d8181137e1bac47c814b01be016c170890481c726fc0c086eb01be016c071890511f20764170c5311f9907664df81810dd6016c07188f903b2066440d41d980b6038c4df81810dd623e40a5c175018604960d2881a8187016c43688e10d1626fc37588f910a626dc19f80f70ee21dd43948125099623d40ec8383058e037c02d8905137e278c061814b1461038e4df81810dd605d406f84130036003c00a8019055a043c16b82f713be49241c88055032e01f44548873020e20fc1b681d511ce0b1c34583832602038c3b884f514624b3c8d485f7126e07ac45f42d7937e1bac156810f02ea104c00c819b035e06b4083880f105e202c16b81d510310b5e061839110520b1c345835907060cfc2f8877109ea28c496791a90bee209c0f58814855b0ab40d381af10190ab600d800f002a006442d81a32491081e1c5931c8303037c02d890112b60e440c08321076a016c48089bf040e0ab44ef418180b6240446d864d03020b5c431854906d6081c43188db01be256c02d890102ea26fc4ef819b035a074c43d884503aa045c18888ed09861caa16bc1a31055060602d890101be256c1c881810e622112150d041044d060606f895b0782060406180c510f61704497418180b6240446d81751056068c42f886281bf016c4df86c101be0bdc30c81810dbe240415082ad835e20aa150c9bf0dbe081c1dc429b8a0a0cfa103c2bb105506064df80df0d820bdc02d8413081a003c00c8903040e06040d7819b034e020c08384f1022e21920c0c9bf01be1b0430c82f700b6240c0c0829b202906064df80df0d82016c481818106420bdc1508207082610342788535090a493c28942a1840e249402d8903030226fc06f86c100ca281c1e490a7128d081e06f805b120626fc3608619040e0a6e15d882c840f1b044df80df25ca016c48181810cce0a1417b8321040e0eea142c41508260c0c1c592d0840f06bc416418181be256402d8903137e1b0430c88dd062606042c7894f0b36251c87287eb0f964c4c7fe88c8830322640c0892501be237402d8903137e1b0430c82f7040e123c44c894712b20c4c17b85b121ca07d43f988c90e8649cc45887551059081e0c0892501be256446e864706260b144df86c10c320bdc2c28599129e281c0f4866d092611f4340884712621fac06283df0f963f2c36285748303037c4ac88dd0c8e0c4c02d8903137e1b0430c82f700ca081c4a786810fd61f2c142889903d20a6c2cc8a0703020fc41d0882d0aea0cac0d692cb0bde232214dc89912b20c4c32386810fda3f3c4a385b10392127416f8846850b26fc06f86c10c3201942cd85a7128e0f24503420781be26fc360861900ca16141034263835e0eea103c9470792163448a418181be256432392c50fe61d0c0f4831300b6240c4df86c10c320bdc206800f237e3f8c0e181c5050e22c42eb8259202a1d5404140dfa4f626fc0c082070922248403288d9090e126c24f892d1222210c1fb83110b3e161c44a894b00ae0f7c06f420792aa1b8449c41818b46165c0c089470d820194209800f002a0f0448a83c9124a081c2c585a50932120449e894f1132019c1d089310a1613dc1ef8cc68303165c4df86e1030224d424f8597093624340078015078221042c585a51282019c44880570f0e32520c0c5a3137e1b84360866d0826003c00a83c10302080c103891b0932120441f85a51252142c2c5888f00ce031449b805706360f7c0f4922117aa331c3e986c70ed5081e93d849f0922234410381c904c5081e24884871232165c10382638b4a222a103c83d0036003c00a83c103f2015c0ef8067195a0f7c2c5891e8407242c2488906830326fc3708181065a01941e4890b0b161694487888924f6233c10184871211080e0e4830f03d226fc37080650792242c1318745040e080c41d82872469))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fa156c0c10caa0ab441142b78cc2205a158c14710350ab60a3881b01821ba414bc213105d0a16378882a84df23dc27b8904835b0a5c44d41478182051c40f865f035a003c00d8015003209bc26c9249050a0bc450f42858182051c40f865f035a26fc1da82ef065a283441586e5105d09be1df83c308c906b606092e5035a197c506882f055a20a415b82b125ca03040d6865f141a0a144df800f078a006c1e186e5105619cc2cb84810bd618f4979925501aa09bc6ea42ad850a208a154ca7912710a9632a8a0c850b051c40f80c105030efc1e184d91489081620a840d078a0c0c682813a835b051c40f416d8cbe05b20bbc65f141905c61f88cd082db0efc1e184e508c9051e15480c1028e04b441485ed01821a3433a83c507864b942f9863d104e197432a8661104a20ac2e88816828f20bc414844d050a208c03282a901820f141df82ab10560c740b6865d0baa15ac2cc858503862074413814703d21fac3f987cb0e8608141f880570aea202c2f7832b035a4b1c40a416d889a0a144118065104a03240b8881502da4c4c2c6882682db05c440a844d055620ac15488250fa61f2c3a287eb24e605b4409880b056248d20b8c44d055620ac154864503f20a941c6886b02ee205c140880b05be05c43db42ab80ca165c24d80c8850b01944df86e5105620a42cb85a3019109be142826e8553113440888290b3601942d380c8852f0a5c27d8868852f13d427b80cd11190a1627a84f7019a2082140c811102e0724412426f89f6203a0f7c3c5078207ba066c3c30782033423d4269877e0f047468e8b07de3a2202dc05b0106240a06fc08301be2572125c4f9126507660e18ab2824b12c409241b98cae27c20cdc64523f5060e32982da8303092c1c9417d86220b6a0bbc32b0cf905be1b18b3c82db0c7c30841538ac6340a0a5c32d1fa9051e32292c4827f107477a412f850206e2096c3911f65020e34f8082824f003487b41258c6637da07bc7fd0a71036e0ba812c818320b4041c0db0105022e0bb80f71b55020e06f89570116020c1c883b70182022c041832b0642210c46c91b10fda3f3c2958369115a47bc4144113800a02d2071c41500360372060c0c112a50376157822681b7036c04580830771036e34e808a81830304248808b065a19cc04180df00ca27ac1db82f90722327c32b849b0321035644988911106072c44040c9904a20741e4881e8187151448d40c181160cb404180df0182030c4ab40c18116020c06f89bf0826103406080c9127e037424a848b09d2249c28584c51b8a148470f40c9865a3f5415d85a3103903061f6808b065a020c2cb80df00ca030424c819101870e441db40c18116020c972867301be03041f6859725ca19cc03283c50c4619640c884a51f5503064f58c9e8117037c02d8065078a0f0c482808b119a030447f85970b16060447d88fd10720c4406183c911ea19647de85a511c2221c1a981e90ba5030e02d80c10186104c20688f3092a13a40a940c38182016c47f849111ea060c03240c1937e016c04180df120a022c466864d12020c4c37588f901823f344708353018627ec03280c7878237b41f78dee8187121429a88f70986123c47a82db23f61e943ae40c180b626fc48086eb11f2022c46683130c9a0b1406f890509ea140428188f710da031c06188e106a6030441c80c913f6036c3e080d481b7016c48083130dfe1eaa06ac48f11e9032602d8901058a0c4c06188e101921ec43fa91b08193016c48080c70cd626fc4f180df120a11b41ef88fd1dbe17cc0be40c3818e016c480866b137e278c06f8905078a0f0c34c8fbd22ba41042f685f3140a25341c381eb0eca0bb43e887b1201a1f0447d866311e9030602d80df120a26fc48086eb11f2140447b850310da031c27a808b119a0c4c24987a911e9022e06f805b120a19d44df83c507860b3406489010c821bac47c80d510a6036c64f8fbd0d1223844db80e311ee022c27a850310da030c19f80c702ee1dc441c87ad09261f0447a408b80b60f0c1e280df120a036c7de88e1058e020c06489010c8226fc37588f901aa26dc33a82cd193e1a240e9866b13c60194092886d14e60e74089816d0bda17dc2f9816f1072022c502894d01820c7c1c081eb0ed614d47d187ff09860a1c35885c9000904961e183c501be016c48280db1f7a020c06489010c8226fc37588f901aa214c209840d027a030c0bb8839092613c429a40e387860f1406f805b120a036c7de80c9120219044df86eb11f2035442983c10b82122443680c302ee20e206dc05b010603244808641137e1bac47c80d510a6037c48280650826103431186670cca039447a84f111f621b426583c913f6121429a88f709ea44f206ac05b137e037c48280e311ea036c4fd848511ee0354311866501ca23ec43680c700b624044df89e301be24142d389ff063a1a043d487eb09ea1f2c09386d481ab24044fd848511ee19ac4f182cd0cea0f141e18c9f1f7a1a2447082c70ebe169c2c688fb13fe253429b831d01aa490206dc05b01c6036c47a40e3877e0f0c26d812e81b7016c48089bf13c60b3406f89050cea01941e283c3079223ec332859b193e3ef44ff88e1258a1fcc3a180db1cba20e206dc9bf13c6166c4ff814700b6240418e866b077e015c76f820510da070c5398607232d) (ReplayFast.packedGroup 6 0x46e05782810caa03dc339805d078a006c00783c307824b9431e829d02361a4c2d285d50bb2077c1b080d51bde0fbc74a411b815e0a0432a867300ba1054209840d078a0f0c00c83c10c7a3414349810b10c203241f78db31c16046c6f6429d8ce619541e283c30c7a1a4c4ed83b8850302bc06f898900b5094e0608415081a493444289c104a602da0cdc6e9032105e62f485970bcd03de93d80ae819338a46f740af82f203044df80af13ea0aa40d780c9056a0ee2064c179015e03244df82a9018227d40d7841507820ee415191370a3603da057c0c902f2037c2ea83bd033614cc064817901be19742ea8415050a02bc7ee869301821c9496040af82f2037c0cd84e1003203242ea865d050a166c7ee8693231a26fc02e80c1081a0f0415d82b30c1600c445981cb05020bac057853318aa0fbc1fa8ccb01b6328a140c00f002a397403341cb90ce218c3738852815f02bc060419b82f226fc06081d7057605e44df81d701820a041dc81a9095503260bc819b019207ba0cdc1790182105418381af033616d40e5829d0c010c1e0bc80c1060e06a4187c0c1137e47f41544307895605e4140c9bf05020aa615489568503030420983c307820aec1dc81970a1e11ec17a8301076907be0eb89be8193032414081ee860727d44df424b860624fc125887e86070c0c43984f710e10c0e27d84fd12510aae4a4892b09fa21d2131c3c9123107be0bc80de8193017416681790322032406081ef139a0aec4df86e5028e030a0f7c6e7137d072e2da81ef0b5505e618381cb02f20aac2da80c100b60c0c1c882b504c50c365f58cb8860f05e4155828a8607016c19485b485d70bac1f883ef19a50bae66483f51e390b361fb805c856f0b144df42b1878a0f0c16642ab839605e402e92e502ee0fda0e5c1cb25ca0b6a152cf59044d0a8614f82268517277c4df41cb810625540bcc0c125ca05e41c882bb0106072c16d895905164c7446e428b81824b9416d8055082a006c0f58699054107ae0608055010622c44e38fef1fb622620e5c1790106030415d839100fa01540f588b1108e25644a3861b0fda3f3c14588dd039647a2145c0c100aa0aec20a801b040e08aa0f5c0c102f201540c1c415003646ac1134179a5ca017406082a500b646ac506817705b63da431f8661028a03244e6831906fa0aac0c188d1123a22ec158885702f20a2c45282b30bb2183c2f685f3123e07ac183900c85170a2c6228f5685631ecc4e188a48307017415583190c7e0f2415b86810fda3f3c0c142ab8cc20ac41e488d106b60d7415588a485630adc1ad835d11560aae3d9885707922172152d2e5054a0b6c02d42a5854a017497288fb07920aac47a42a5a5ca017415282b1137e29a416dc65d14190ac697289350792246c155c17700b50a9697289bf14d21bc4506865f0cba032214bc08f044d07d697282a480bb4b940fa805d052e0aac152c2a500b50aae02e81f511e6242c16d8912852f23cc48589170dd226fa0fac05d018207d40718297072201f49728a0d0cbe1954256429781c607d402e890b078a0f0c48b891125ca26fc37289130ce6169419685970caa162c31e86931fe2238c48688890036003c46781df0392243c48b80c10036003c00a80192026447494688b9247a0d442f78e9684c3022496040e381c6030206ec2a301b9038e15180e30181017602e891084071a2c1bc901883eb020c48a405d80ba22241018913063a03044df8083122a0a5c48686430d021fcc3a1826103ea176430785b10be6245c373875511e507d64898889121a228c93988b903ea16c2130c0c1054e0acc45c8fb71145080e44480c125ca14541e283c30ce6127c2cb84870406020c41d890d1212193c48a831b018a19c421f8655141a18f448b86890d26238c1638385033623cc13082a7056622e445181e725923d8a130c083122a19cc97283c50786195431e869311c609842ec88a3051e0d246ec42618106245433992e5078a0f0c32a863d0d26238c16386890b2e243430785ed0b1609820cdc19b0181017602e85a51225017606082b90106245414b890d00ba051c479405d8c86020c48a89bf03f2017406082b925ca0c643738681122e1fac3f691ab141a1f2c7e788b90cc207ac467900d1eae17b445185d90c1d0a5e06092e50cba26fc50689170dce23cc0cdc2bb028f06bc1dc40c98336248a060c829028e0a5c064881f25ca030432f8a0d05624b844df429789220aaa0cdc91307922512064c44d00ca066c0a382eb093e0a5c06442eb8336051c175848706060a5c22682b100ca26fc412819107921b9c4894303828e03041e183c10d1a400214bc2b1137e317c060865d052d0bae0cd844d1052051c15584a883370ac40a3849b090a12740cd8317063221120cdc0c103360bac32e882485d70ac441489bf05d61b9c2cc894485d720a497280c1141a16644a442b78cba198446a419ba5ca03040cd882b05d60adc50642eb937e0ac4373882e833720ac32782b1105226fc0a380c10d021fb43fa8fcf0f461c047ab8cff074e0d740cd88590f66229a0cdc8290182066c17584c31fda20ca176c3df19850b3616686610c790b861ad889e85bf1a3488442db8de226fa0a3c147137d0b5e1bf837911e10ab6080822a850b0f141df85d50ad5051e0a382ad10360a1441142c58f42)) (q (ReplayFast.packedGroup 6 0x41c0cc8085193d022e0b28794810b103400780890182105400d8767044e1ad415392c080fb19cc32a8c9e80bf030420a801b035e47bc11382a307710056045801500fa19d434682b100620304206800f019a017c2d48085050e00147df80b5011205d40ce818d03ed021600780150cea1a34158801b006203342d081e10182017c03e840d020200146ec8fbf016a45c40448129010a45fc07b41018182105400d82a081ef272447082e11195033608d80cc81c3102c7df40cd802a19d434682b100fa498c066808b082a0f1400d83c1054a16b2066c3c5077e17ea045c183002b01f433a868d056200c406084150826103400d801525ca169c2cc91ab056605dc06683bd011613aa066c0c1001e01e48ff40c7818a213c1a588ca818b0d741a38850802b01f446b807d0062030400a80c500be19d434682b1018210541e2801b001e0f0435c83bd0cbe19742d691ff1eb201e41168ceb03a60752062c07d002a001434680c1022602c40628197025a3eac83583bc818b030403e8113137e0b1429983bc802b26fc0608015055e0a641628f69018702643ca408b83a631d203ec40d00fa183497282db220901f601880c1082a1034061859500be16842d385a90bca031c045849d00f9022e33a89bf0d1a327c31f83c5082a103468282b1018a0334178830b06521b5c8d182c50bfe140c0e9853104462184070884511da022c43d40e18d021fd4380884311b221dc43c40cd849a1054110917103d9031e11781f907820bbc17d8a35187e2f6c11082570e722f9a03ec0c1137e0b141c8807c818710541e2801b0786030c2ac85dd05d1030e06186750d1a0ac406a85d913de250a062c5d9018201e48f2813b03460b7c15b40c38cea1a341588a65015b37441e08c2a80bb102c018c14b015e00c402e80c1078202b40618531093e12440cc848702e203142cb814503220aac27e8262818b0f0402e80af092200c4298817117be105416685870b3e17f44ab8843112a1b0c02b8c9a818702bc32a867325ca327c34983c100ba02b407b8bdf0d1200c40ba80c1018e030c29781a9032e3fc451640c380ba0f040b88bdf01ee00c405780c10b4a165c2c580c5032e092c2408145032213ec06140c5818a06cc246824a818b05d40608193019a040441f892911ce24dc447893f00ae0c6c33880c501c20b1c1c281e91edd04061e0851d035a09bc37488491266254402b82ec818f02bc02e80c108264bcc2878481032e14bc2cb8100815b02bc007801502da019c2d2859f015a031c05740ad815e003c00a816d00ce169420a85930bfa030401880ad0142195433992e5193e1a4c00d83c3041e26fc297928f017105b60768030829702bc068811b8caa084a07bc0af01a21954018805d0182003c00a83c1034606740d289bf01ee167c2cb80670a5e0c3450640f7937e00c406081a5031a06740d180af01a2195402e8413001e00541e080f700ce0c34506850f02e2092c24081018186066c4e640f7937e02bc32a805d082616942978a0d05f2468c286848107ed034602d8413003200c406081a3032e041c0d7808301be21f449e88650826103427780af078a0f0c50480d1124a3ef426388ee806302bc06080830062037c02d814b05762552018c031015e030420a801b037203dc196846881ef07d405789bf020203dc2d2858b023503de07b80ae8237040400d80310372003c0ee805d015e19540bc867301820f141e185af25ca18f4349816d139a046c16b817f090e138429a84f504ca247444581a1038e0a3c153826882db05b40184101806206e40bc89bf015e017400780150b3e165c2c38067032a14bc2488100832b19545068c0b11ad040634389bf0a5e121c20989bf0a5e138429a8513020213d432a86730d760ef431a8253026a05840b3830903ca065441c88f711ea233444388a1018a194c0e280571fa1065616b889511d624b44a58843063606520dcc9bf015e03048f78205037217742cb83bd11ae13842974205937e124446384e50d1a3fb429741b9815e19549728a0d02361ecc1664179815e017424c81b902f208142ee85d907ed081606080df00b60abc0a540d1815e017432a865701a105e60dc80af082a10340bc86550cae17a20bcc27d037202bc199803100ba1054206849f091a05e49728413078228341db924f0772142c102824b04aa05c60b883ef07ea331a0b8c1711e3509f60dc80af093226fc02d8655093e302c506811b0b2e14ba0dcc0af006209f414080af0932020c339805d078a0f0c97283250c7a06e432a80d083eb07d405742818ce603041e283c300f24b0415792e500b6195431e427d815e1264041805d018218d4311827d141a016c068814b064a0abc0dc427d815e127c24c89bf0182037c2df811b0b2e06e48f7852e823726fc02e80c10322030c37483f723fa2732018d2e5006103de29780c789220b32018c0af05021954506811b01ee030420a83c5078200c419683b925960aec15a91ef076e18040dc82ff250d00c600c8413050202bc3398655078a0f0c31e86930216283408d89bf00ba003c00a80c70a5e218424f8491059a2a14018859f00cd00c6060840d0782044c01892cd18a9031e140811b015e19cc32a83c5078618f434980f700ba030420a801b001e00542d280c7262a0acc089860f00ce09e4116827d229d) (ReplayFast.packedGroup 6 0x4272102c24f0b7a049c3f841f7846a08c46fa41f58ac610249138219005a01048279265214507c68ae8e42815f16dc30391d9015d07be07b8e7083db183421091051ca604b20f5c42b19cd07a625a812c824b14b425790670842042c21081dd02490236046927881ab28d42db860723b203520f2c1b91bd20e9c6ec41dfa57e0eca0eec6b522a50496092911481b3036408641d99ad6451474441d79d3a39c46b741d3877a2c720e8c275019902ae0558166839f002c8c141b3828e06ca0e5c53f0389071e09e8214824304842f141c5884a16f47c141c18aee3af20dcc3a320ed06ce8ec8f81021506b612d92908353432c03941a1828e13020cdce4f02cd000e0018e44832b000c2594191800642ca0c1c0032109033e00180ce82ff000c981417d80063dfa0bdc00309fd05e6001854e82ef000c8874171800645320b6c003243d059e00190868297000c8964149800640fa0a3c0030d1d0516001915a825b000c7c3411b8006073a085c00308310076001801c820f0844016817b020e004c4c88c64821328547414107843a45a2080d22f183102be00186070b6e10847c280af22ea18942bb81c10a7903de0018e7281c7059c13540e1880e265a06fc69b045502ae13f80aa81bb09d404b905d0026477c2e1822d008e182c10682d517b20b0c34c81651f55035600185b7084a3e143038e73015e45d42bb923101a344947cb40cd8cee31da063cd630a3a359a062d1490bb503060918ee8816b1aa484540af800616dc210928321f502b600180332156107c13a84190157107c019840516023d6c34b9136812310cc6e040898b7a08b2042c0a10121001e16482cb000d020e331850680fb3b240028d7680cb000c8ae912d1f99017e001839b03e1017615a8d9680b7000c5ee910d0db1015602a81111c6501566838daa806312d44bb402983463f4a00dc23f260d003e33c84a280070194001800f00b5006611f8028802b10b42178d80801f020c0078003002a256424a800301a10056001800f0cf602bc00a85a7092e226442380190b32251c16c87ed1f9e07440018899128e190c18e88dd03920b7200cc00f08be19ec00180192496237400a83c5078626fc17b8fbd03d5005633d80150033003c248848f015d003e06080e3028e003a00ac0030515003e0078003002a0a2a007c00f0182105400d80dd248d005600780030182015415d8083002a165c2d18108802b020c0018415081a02bc4ac85a70b3217a430785f71132249446488b103b21914921400f81be000e018801500be000c03e89be8007000c06081a301c60ee2001c0190006017c00a80310182104c206800f137e0aa429791ef092a0224275876710c1006601885a30032000c02f80150182103400789bf03ae47bc15d826080330064001805f002a26fc18781d6803300c42d1800300be005400c89bf25ca0a74297401980be005415489be80070064206800f0112093c1de803101820064053840d001e0224055809d00be00541f68413003633ac24a847f0a1626fc04282a903ae092c2d385990bb23fc40ef805d1db23cfc66880031d6501761e08001085e35da00cc01900be33ac02e805f002a00c40608415082610341e2801b001e125423f850b015a065c7f8824b137e0aa497285a70b320aec0ef8fbf0bb2341406a8c1e815b017c00a81ee8033017c00a8031018226fc00c81a90942075a00cc9bf00be005401884130036003c00c80850a1e041c0d980ad055216a42ce848b04963fc40ef8dd5022e0522056c03100ba017c00a80850366030400d800f0b4e166415d8fbf0162176450c81dd10d603540564085937e03040cb807d8a5e168c0eb405f80be0b8c4df805f0062126c03e8661002a0304206832113ea1ecc15985d905ce1b2c070407d80be00c40078ff1002a006c4df849b13ea33342cc85a703b9017e01880150182104c02f81a509c2121403e85350a26105400d82ac80fb13848f2405f8062127400a805f00fa0214349848f10ae213c42988310ca603140be8fcf0fda126c43181cb0cfd02164df80c70062123c03e86930d12188c042805f002a03041e080b5093603dc0858101033203346ee8dbb1b5a10d408a8d4d1bc21acc00240cd81820acc15c9263050a0332063c031091e01f4349868900be0054060849b137e03dc08581010332046c06383ab1b79046e48088cd11c220e4322831306a21e7c0be410b8216240446688e1107219141a8833f24be05f2085c0c713aa042c37388df20122122085c8db11da194c14d410190f621b4373887e816b126c4fa407da5ca02d402f80150062030403e89bf13ea01742d38599019a176415981130a663fb207bc92712461b9c47a40cd8036003c0ef80f701aa372a05ac9bf059e01f402f80150182105400d89f5016a0acc14440b5802a0b3c03e805f13ea021401880b521c6275a05ac2230bb20402042c05f002a00c4060841300324a8408581070d26066403e8085044602d4066824f137e27d4080c60f0b1a48f2066c01501824b042ec8302816b01f406082b306050216206800f0112104c950801902161a4c03e80c1020e066402f8015082a006c4df89f5010a02d414b80b2816b188433b8015018210541e082a705721814931828501aa308c2198c16810b017c00a89bf08264a8400c810b0d2601f44fa81cb0182))) (q (q (ReplayFast.packedGroup 6 0x6da162c35706c62d62161cb19162e1bb458742b7955e479c57542b1873a016a156d0fd00410a662b48a8314da2a02145cb891d0e2ef43718b84851319e495541e183c22d4c5b441e183c20d7c1a98b5883c32d041a68b4c838b06ec12681e082df2eec5db86e7170504260848b0702de2d3c1a78b5e82130e7c7d78b0681ab46d4010403b981a0422010c02100760b1a010c021084a44d493f81c4807700ec06a8020847f1494652421588563c8a0e2c5b70c0e15ec847403b804200ec21285b7051104162178d8a807700fc01d8105025104f609e8ada8077181c01d8021084a44d40e28013047d07162bd8f9707d61a5c982403b8c0e00ea0d6c5170a4610bc6d24105820a008201dc021084a44d425f85b723b228d425e9005038a0086010803b1ba101be1ce91a2807700841638021007601bc5f3836f1a3a37bc30385b70af63fd47cb91d9217245841ff913121a61a1c2388e7b0b56401441b83230d2e1a3434c91f90bbe3b0a037c06f004237bc30385b70af63fd48ec90b9190a00ec755836f035a08540fc81ff17b6333c65e812317c614fc37e83ed100e315c2d94215a6321c54819823d21e106b66ba843924fe3b620c2ca270dde28720b6cd9b08723d0a09ecaed0dc62bba057c04b20bd00860108a35015d01be2db86070af63e5c7fa816c804301bc010803f1b9d01be010842b1d5649fc2178d6e804300840d6806f007610bc93f8734804310ac0c281ad00de04f4642821507ea10bc0104215885e0852010d27f00420a2c6bb4215a4fe361a010cd77004200dc8b041efa4fe39920d9c50907d506160c281ad9d5601ba0c2c06f085e10ac93f8ce682fb10bc63c413d86de01ba070d161009a44c410686871cf501be01f8e0b007601bc3ca81b301c204f41fa842b02fa07fc1199055006e06b482d8184835b00fc706417d807e377209ec03b0f2a01bc0d98a35007e10ac0be8523027905f601d8025007e16dc303817d22461c5438990330efa3e340d683ed05023c0c14c923e835b480c891417d8c0e16dc7628ed1083a06b40be82ac8367009451a85b70c12038421581b307ea0ac47368525231e047c38986fd1f1a092416541b38b6e182451a803f056239b4292918f023e1c4c7c681ad1dfa3c0c77382c30d5a4ad471d41ada40e305209ecf030c0e06cc70640e1807e325201dd1bb058e46ec01f8dcf058a46948dd803a80ab4be4049403b858a00fc1668e6d00aa01bc07081ef027a448c1198715206608540c48a35007606b4794421580de00fc16282cd027a08cc73680411c26061e29282aa827b45146ee40e1858a0b34736806f146a00fc070813d015e382a09ed1230e260ce410a813d05c1038616c82c480df00fc67a4055858a0b3415b8a35007e0b5c07b80551df606240704055807e451473682d5004a015489187130672047c85b827f007e320c09e81871e05015607b8e6d146a3b146138ecf00aa00bc8b5852500de1efc38b844d205d0b5685b8d26859b445c16242b7858a3cb48dd82d5058a0adc01f82d905ba448c3898339042a04f41708f231dde147c16642e18a4a48b42158df285bb00fc16dc42b1a690b668a292dc85af00fc85b842b1df90b561629089237639b2167c4391da10b361d192bc859714fc1f242c9885e352a162d1bb007e0b1470442c7807e3822162c03f0bf10aee2178d82840b08f410242ad823238c2102c2331bb104a6215842f1b19021e212824f040a04a40434205884a081201fc2ad007e0aec3ca82c382ca092416042bb807e09243bd86091f9a0b5215cc52125750ade2db8421056b12d408542ad855a00fa158d1d907610ab63048249054f1dec0ea82d48513042c25b86070b6e47642128bef049e051480290ec807f00fc21480af0c7618a431a863905110a2e87f87068513301c601863c83970574686403f885200fc70a403b80824b5c20586070b6e17fc8c080990afa140c8a48509229e00ea0e3c041043200b4097908c827f04ec83c403f886a072c30385b70852301c6018ddf1aa6071c64b803f003e0a2c6fe841d027e156c60a822f028e01c438887090ace374401083ed07ae0a241e9428b8852377c7be90fd1ba1071e2148c03180e072c8748dd105162f8470e8dc31bbe071c891400d801a44a20e5c4350395061e1d58527030d072e15882b5055a181c2148ddf192e072c8be8dfc839710a46e881ff007e0fc40e582a6856b10a46a9905319ed0ac6214917719ed01be037918f1b550ab62148cf68557047c77587150e2640cc19c83ab20e9071e29383ab0e260ce40e3818685533f3410041e59bde07943ee8e5a854f008c8bc83cc854b090c11d8dd8854749ec8f142a18d5a37d214ec5310d9a461a0e0c55507a5038601780e08367156c20e840507ae003469c84610b6e07040d98c14853710b47024299a616096c92286c12301039e07780e71ac1021613d815901090a5e017840918c6106c1ea83d708c6154498b428f8b8a03aa145c0a12232087c7e3428981d600340e0428582461d1a140c41d0ab6305426683d284fb03ac69c426f81d61292135c42d1af105fe25a817e817b02f408642698da61802132c42d1dc1098e2158ee284c310b46f34257885e353a12ac5251cd9094e015809b084a42a2125cc8f228a352a11fc5bd049e1fc2111c42b1aad084e12785bd024e) (ReplayFast.packedGroup 6 0x3e404280a125ca03b42058fc70b4a06dc33c86210c5e1f3a0dbc21f041e028487740f9836e099c7d3802101f20d820dbc0150c1e46ec13341b5a5ca0c5a031c2370fdd005600a80631f4e0c5205cc4290bf101de1d2930b052608dc68b406380c610a400a83152236008403b842d1b2101de2178063802a0c5488d8266802b01dc00a80b900c61ccc0db40b980ee018c0e640779c32018e03180150432158c1518dae80c70d8c00a8077014e41441de8ee5068a101c85f8f5b0b3e018c80a82d480c7101c7ad80a7217e167c07680810956018c1fe85c10369018e772819f014e3e748668407217e118422c80631ffa1f9417c838b017101de00a82630e66074c03b8fa7085e10ac6bb4263802a32bc0e980770852476a0e9cddf00ef074c00a8caf00ee098c7d381eb885e07aa131c1d3002a32bc03b8209885210bc67141d3802a32bc03b836305923444657802522ca10ac0e98fa71b3a10ec8dd8f4a83a710a46888caf020901de1a78363002a34446f786ab00ed073e86a871480ef09640e94015839e01dc1b180151f52414405384291e4a37d41de86ad1345073e00a836300ee073c82880a71e1e0d520e7ce711f5210bc2059051077a35441f78ba50d521aac6bf401580ee00540e784291da63e9c13141cf802a073c03b80ed005a0bec39b41cf802a376c03b8015039e10a468d91bb1a3d073e7388077002a10bc2a18d68802b005403b81cf08523bfc7d3842b1e21073e00a8e7100ee07340dbcfa7085e05362158da080d310ac6c3401580ee10a400a80691dce30bc18b842f1af501a6076807708520054034802d05f637ea034c3630d560e9403b8429002a34b412c81b7163a0ef40348dfa802b01dc076801504720a94689802d0852073a00ac077029a005421783631ce2338435583a50852338c1a48069036f096417e8b1d162249548e49013053900567388363085210bc0db8d7d237600520dbc0270d56485a0a6c07706c60ef40a681b71a4a10a43558d33163a0d2412c41b79ce2009c54a8151885e35fa0a6c40b01da148c35480d717722c745d2825907de00b42e682fb1a4606bc1d28b8c81af009c8b2407780ee354c0028dfc80d31004076853301021de409580690142462203bcc111f4e0ba2034c533080203b40958077036e31ac0344077896a04ac0a6840101ae05440cb8b1100ee082412c43658852362a1b1ce1d05ce3e9c4dd426784ce382218bd2b101420c5a1b0cd9908723d02060c51701810d7e9588c3486bb0a345c1435ba102373a0e7c2fb1a45035e076853302563e8406b8ff91f92073a17ec2591a2625ea17dc2192611014617e82fb00a205221abc42d1e010d561de89a286a710a46fd420984120bda1a8c42919e90b9e70e842b1c4903060918f8f0181054e95f87cc81a70fec7ad855f083e054c019809d1f5a0b9c06940cf803e484a00bc017019d0d3e11a823b1a2d03f620180fc868b107c053834485df11148cd427788b2054c1fd857b12de160471684811cf6088417790950882423a069c04b25620b448d7880110120e6413b902d031e16240694349805a086417b434780562fb21a2d08307d2456219fc3f923e509f62dc85bb04f90cf633b86730b550c9e05887df24d90c9658e86df16350c7e9588c50863b467c36a869702150c6e3f3801701a10c6604f8998862b0b7c70b82df0629055605085331f8e03b410f8155063206d216fc43708560b7a18cd2bf07690c5e5e08800862b00849044313885610b42178da285bf008470d42d78d5a0c5a156c6dd24a64662154cce50876350a14ec29d14662c141a88b0a853b0a741b38355168d0a76527834f149105be0b7829d0de21ba45e5429d82de2e3c3728b8a85130ffc14482e0850711c41f14269885a330211fc98713460d4c4c14207850609a206ac46f062500861568020807f26644d086e51349008601080d5007e1574100824d1f62081c7fe81da81e34ac4078420b898608fa06ecc6301b9034631980d0819f002c06741dd89720a72041c6790105037e20b80de838b12dc23c4129885204a20b0c42103b9055e20d845a827f0ffc5df40f7846e1532068c62b201d02c61fd83e6807f008487482a901ee181c2db82a923b200848bb80d5016200fc068855d062a0b7c105831905ae1b4c0b081e305aa06ec12681c50eb2002c0ab813e85af181c7cb859305ad0b7e010855d05be05841ba8fb085bf00848bb80d5016200fc068860702c20b5c18c42a9807e0344010917701aa0584058860705510586010824d00421574303921521da108416f8f970b260c9c0ed413f82c204fa0abc5312316055c0da42a986320aa416b4319938a3c8218bc12321d5071610089a903890c5651a8c3e8627056c862430f9cda39aa186cb8d14ae0d645ad43078cea1a5c31e8447088612a2067c449019e11ea068c30724fe181c2db857b01a10c1e3038021049a485217bc04508023f0a01dc03b05da0bdc5fb8e7885bb2edc16e8bb886072abc37086eb15f900ee01d83451cfd0bde29085191ced0bb62948a150a3a3a02174c4391c2d0b8e5dd8bb90dc62e0a170d13122de0c2216ec6df1775040e00e810304010b5e16b898c85b31ddc6f742d793421b9c4d242d593462684376898c859b297452d86df14b10b2e52b8a23051a28e2163c967051a258a0dbc1b122c6)) (q (ReplayFast.packedGroup 6 0x1f4143800508521e4c12bc287000a3562105cca504160af212ac42900423842109c425042508662de90bc83a710a401086c8838b01f40d98081036610b493e807d258506ce93f929e8337008494f40a58c1642ea040c42f0e6901f6052808100160f1c39d802100f90206052800b033600140408005085210bc93f8d72833700840408429085a48da03ec42f085601f2080c5bd0215038628f80c680bf19d402f40a5814a091c21781b3085e2fa2060c42b1c4502be2158d9c814b002c94f8021014a13cc3ca80af24fa10a4058c42b1e5502be94f800b014a00843ca842909e602bc70740a588524a7c1b78cf4810b412c18a400b814a32440528ddb0016455405280b1010a0384214903b1d9d02c60059155014a0214132400b80160294070903b25ba002c75480b08017029439b80b1251202c407080a50202002c21480c080174ac408092e500160c9c3dc41018852071468d81d31d15038605284290162038408092f11ae5040697884291d520b3a070c31301620294214842f1f2a35ca060d26f1da502c605280851bc1029605880a5192502c605281b725ca03849728085014a326421780b1191502960528247014a0214060835322aa1bca060c0a5010a4b9412b803321b63554019841f0872436c60481011c3d0296052819b018249f41a9419ba5ca021405280c120761bcc20d82750c164874066819a8183029410c80c0843f10a415d4219814a4b9407080b8841f48740cdc5510abe066a104c41b03df12d40b3416d824a0c52052c0a50535055e3558e06814b02140ab816d254e02949378e6d0852077e70880db1c1d029622e841b080a0f5405280091ef505b60ab808502da071697280b1a56202c48dc83fb23e626bc238855f213d05b693b92ac82af02140ab86f3085e05b421490df1b1d05b621782090852074c0b64157862602142178f95041d002e1fd8e2d07f6106c0ab814507aa2c3400581c52121074e1208d471d81070601a8a2f0aae11fc1eb40a7880a42441e94085810a1cdc05380851bb5029e04280a724ee10ac6f140ad883a16ec88881c0814f029c042c0ad010a06de2148c94810b021405692e5085a038464d40ad885a02b20dac1451c5a2c020aec42b1b49013e1fd905908e614c4716804f03a605748db82e082db42646b640ad810a06d4056821f043207bc0b68dc9003e047c0db927708563d420b6c16d048e077a0b6cdc923221c4c7c6852525624b9493b842b02da3d3a10fc0ad036a10a464680ad010a06d40f78e6d08520954972821f1e6210a400f811f036e3cd210fc429063e46443898f8d02db1834202827d050102b604281b5207602140da816d25ca10a413a860b019a02b467a416d810a06d40f7816d1cda007c08f81b7137505b681d842902d907be60d81ee8433091c67d41efa162389a0efd0df1a91074e298905908e63fec0049027228506de29186a921d506d621781b481c30fe4716860b0af611047fa80e0836b35640d9c42906de35420b6c0211c1d054e6c880211b1d040696a914080ab012c23b847300a902162168e05010a091c060c42f08520dbc6c14085885a0214697842906de349a057c2751de6012c305857b0366180a042c08504d206d42178c80810b10b404280af02da0302076c5311ff50306076842902aa03046fa8eff26321c4c7c6927f1e220a1478b40c188521f6405a8f03016a37e493f80c11e2903b675080211d3e1f640a940af8852021497280af01da06dc08080211e0204668af8314820310a408081190c1609d421487d9016a3c0c8c887131f1a047c292804b1de615ec30183eb085614247748df2836f397c7348e6d047a008473380c103dd02be214801f1d423a647498021015e048c74f8e510d5e149487541b5885232ec02582751de6182c2bd860307d610ac2848cbe82db00840aac42f1b11054e74f80b51d45046693e8efe820310a4780915f1e2503b6214835f076210a40528c88810b10b48da8e0480c301040ef815300c100560428077005e03b400a4085810a1cdc6ef408580ee00bc00a808501db0bdc2c7904c810b01dc85b800080ef01dc07680850042098207cc119099e470a076c08500ee10a400a80f91bb9029e2178d4c810b01dc6ef4081885e09aa03bc077002a029c874860e80ef01dc04292e501da14cc0aa840b0101035e2158d2a80ef035c042810100ee029c9498312820302e403b40d7814e06da03bc0771b0a029c21d8f0a80ef029c042807720a20aa203bc085014e41441338fa71bde08dc8f5871520660d840b6807704be354a053d1bb00420002042c0d7014e00ac87b8015010a010406b80a7206a183a042c0d71f5202141a980d7014e00ac87b8085020210bc1b2410181ae4324042842902020d6c7074101802a021406b80a707da06dc08084290bda0ef40da90491bea1ab479941b5930a03b47e389610b1e16942cd8311133e269c4ce85370c861a045fc856e81af035c9728317036a0d4c04241b581ae06d404280d7000a008488d878081af035c0e98d4e841f10b46cf40d7810a083c06b84291c42382c21b8fa71c3d083e042842901ae46ec08240d781ae0214107802119d1083e00a860f01ae02148dd835081af035c010929f0109035e00a80f903a602142148d8f01ae364a0e9c42f010906de307801481f346ec3074085802a) (ReplayFast.packedGroup 6 0x71c0038023004210bc02780370852002c6c780411da600540228e6d1526061c79940378852008c0058007004200dc7d38041208634da022c0071f4e011201bc00b085e008c2f6806902a5002e034800700e2013c00a8a35004601f42148e6d001600dc14b8e0a80e301f4003804f002a39b40058037085210bc6888d8a8017013c03e8429000e0054736842f004635cc03886f9001501c6027842900e2001a03ec00700460d4482980b880a329c402840458852011470540719a223b3a027c04f00d3001c8dd8022809f10a400391450bf1011668880068047001c6888022806f08ec0054023885a389c00390b7036600dc01187b8806f001c0228f770029008e01180368017149400540238046001c8a281b30e7500de0d98312804706cc18981b3000e01148e382e7085a10ac61092ad1d0a08ec0c3400b800e00bc775811f2195001e00380c7006e10a464a800b25e201c2005c037001601f4041804f0101002e03880370016008c93e8080804749dc027400b8856001c0058069004608ec01b809501023364653804b05560b9a04ac42f00d200dc93b9059190e31f4004811f000e002c0348023047606a2027c03717a2013a041c037041501f693e8071806e01c4216842b195249dc66f4071806e3792028c50f0a2212dc028406980d200dc0db406980d201c401b808080e301a401b817d083e051451a83fb1eb60cbc71690ce80d340ec93b807d1841014625c81c0806f00dc028807103d610a40388051006e01a409f903b05b501a601b807100a2308201bc083006e0144217800700d1020e01b805102524554003800b006e0fec04a857b12de107c19782871eb6157c02882771c5a4b94141909524e2166c55884810aa2020c34886970856032c0d68007001637540ff842f056e369204ac051062600de04a80c124fa02540288036812b0144214807d0f0228d42158405065e11647ad855f083e311c84980aa80fb10147ad855f0aa20cbc8aa841f0066012c95880d310120b448f98ebb16021614241847d028e1594173830705da0b72028c07100a201f493f915f19d101f6028927f085a01f40038e0480fb00cc02883fb083e01f2028c071085233d4028800708520d5c019841f00a210a451a8145160210b4628405180a212bc852813e80a301c41a88095000e10a415d8429006601447cf842f17e1025604a842900e233d204ac1fb000e002c2148023061e28d404a8efb1c5e3a64089823503fe0a543a7901b1fb23c0a04acc631f3d01c603680af012a04a4003800b004608ec00f80710e2a40ac09f8405071201b404a80af08520414003800b0046007c21491651389025600f806d027e02bc04a80070016008c11d80710e2a40ac6af8429025e001c005802322ca0852097c42908563cba04ac42d00da02bc09f8155080a001c0058ef7012a008c00f8429029a3c9a04ac06d027e055401a84050ac60f5c207902908c2116477b80af003e001c0058429050e008c0de8095016e4acc0ee819b0c7902560aa81bd00da04fc01a84050ac60f5c2088ef72052001c00580230476007c0388715206602bc214819b137645940c480eb03ba0c3c9488169025e01b4143825b190602548f0816502d6452400981330e42078c93582c682ab01b4003800b004604fc057842d02aa10a418784050476007c0388715206640ac1c481591ed6384a0accf291d4e0eac01e4155880a418438a902b02aa0e240ee815b0a621c2c00f842902b2096c3c580090092066c580815d081e072c8c5419b98864594629415d8026002420290ab04de15447c94159803e10a473a8ea722ca3aba0aac40508523ab473a825b0f1600240aa8f270836435a0aac01f085205368b28f34815f008c003800b027e05340aa83132072002486d842f003e02bc8b2815c82ab001c005814d004604fc21690610e1e1e6c3898f8d0e2a40ac11d8f9520b249fc0048155085e367c6b2811f0a4a43048e94155a5da013a0a6c13f02aa008c0a6842d251240ec2158f4b208a37ca0aac42d029a04fc81d8023000e002c83087152066007c1438e371cea00f412d91af016e3bcc1cf83fb1d1e012c81d85c9050e48a40ac860f0db60b9c0b791650856161c4d78f4a829b49dc09fc007018f10a46fd8007027e031c0a6927f02a9053621d8d4e827f001c8af927d1e25044e21483ab1e05031e21780688047008c06381cc81c3027477840c78046074a060c00706a501f651a81b4804710bc00380230042380c81d927f0299008e011842d018100de0038f12804728d4011842d22be369a011c0231b520fec2ad926d097238b46594023885a001c8af8d88800f10bc0cd800700460a1c0028c7a804707140db8007885e066c03e8287000a10a4003811304be354400283f507fe265430791610af6434c01b8023018e03842948da48047008c1fa843d09a2264c3ce853f090e1c2488385b0800f10b403e819b000e04fc1438005044504fe1438005085204fc93f8000827f14cc25790671b222fd409f40598846059a003c07d03360a1c002825f015e01f40cd8287000a10a46a8819b085a01f412f8257050e001401183f507fe15ec8b08f6d21a638b4141803704c210f41e584d10f321e7422784510a7e1c2402c81f90b624b9424386831736424c0038a4d0a7a3372130c5170a46369212fc42d0336)))) (q (q (q (ReplayFast.packedGroup 6 0x21200ac0c1098600940a6879502ba39c412985ed002a113409f826b01f100960ae8053010a1e5200ec2ef0039006600c8795002a008403a401580b200943ca9145002a04ec3ca9145002a04a402c813f004a006402c81570f2a451400a80410262009c022802d0376040a013c073004a043c00c815d23821c4c19c802702a6483438a877d206609140aa8113074604cc29086c304c60ae4353930b01ee062c37b825d03fa03fa0abc79500eb39c40ae4027848a0094087807300b200643ca81711ce206a401181570541009602c813f00ea05443ca9145004a01cc122801504aa04a41d18027056a0ee452d42b5848a01d40a886ad0265009e3ca9145002a04a4013869f04d643aa03ac795004a39c42de8073048a08dc0139145002a095403a871306721c543be842102e204a49068153056a1a7c1318132856b13b415a851517fe0302135c5270265074e21980a880e71e548a2810680b31e540128043a34a39c2012c15d00334084866826b0f2a00bc8a28015216e10241ec853f0032016403881eb0086047c11d80730e2a40ac15d4019827e14fc85b8795228a0094163801903a6463c120871520561e548a290b70b9e074a163d12304661c54815853f0b9e075a15dc5cf03d50a0e1188237008504668a284c302ea024e042815d029a021408c812921be041c72c8033027e46443898f8d023e011411980b7001207fc69c8283089a4aa4122813b02a60e8c4b38963012605ac1d941198ace0572042c119010a0b1c0024283837e25c4110832306520cc44b98975050625f208cc08502320012042c2bb059e012c04281d6859f0aec164c1d7058f02a401082bd8866483215dc247029a04a409f80db007248341f8836f01510aae0d680db01f9045608a8150854308ec15042a98dde2e82152c3b9148508668898ccd043107c628481f0854712e434a810a809b0bd4180804d05110a860398f6523a10a7684f90ac8537115c6db416182c2445214bc40508222c041ea86951c990a5622c8db683e7188c31883430635034631180d080d701ac00a41e3849610cc0f140e3842a088c06d823481bf45140f980db01c50246048821e815703f421980aa801b093c09a800d01bd0a4e7be809485070eac1d1900685031b3413ed2e5080a182c2e290910e3a482a13bc0eb1b6e28ba137c697160109ae6888150822b04540604239877207944ba401b848a006c11c807084d30ee41de8a5a84cf189c65a41a18342042a132d049054104de09b87d712cd07b65fe81ec84c7148437a40dd98ba0372068c63501a10866212821881ab12dc06a4261880a09ba12fc1470d6d095e7f986d50d2e13a2084d24d0211040625d8100800f001c16c41e5800e0792064c00701910956003895e84a3001c636424b800e3d12122c0071bdd08d60038d428447001c6a0421f800e39f210ec00718d108560038d0e8423001c6a2420b800e31ba0f9c00719a507ae0038eb483c7001c78e41dd800e3cfa0ecc0071e8d075e0038e1883a7001c76d41cd800e3b1a0e5c0071db9071e0038d3c838b001c79c41c1800e316a0dec0071e7906de0038f36836b001c69f41b3800e3d0a0d6c0071cf106a60038f088337001c77c4189800e3c120c3c0071e0d05f60038f0c82bb001c6fe4159800e30e20aac0071809054e0038e1682a3001c70a414d800e325a09fc00719ed04ce0038e1c825f001c6034129800e370a089c0071801041e0038dde820b001c78540fd800e3d02071c00719a9035e0038f3a81a7001c7a440cb800e39fa063c0071ced03060038db48173001c72440b3800e391a058c0071c7d02be0038f1e8157001c78d40a9800e382204ac0071e31020e0038ecc8103001c620407d800e3c8203bc0071d6501c60038e8c80d3001c75c4059800e3952027c0071d6101160038dd08087001c68b4037800e3ada011c0071a51002e68e80078856008c003842d001600847d38e22804710b412a800a803300546dd400b8016001c02191bb18cd002e0058007003201b42178023008a00dc14392c10856010c07e8fa70a86075a021c0230852001c73885f8806f00640118045000e39c4217806d0086304c07e80370165010e00c8023085e013c2a18042809f0064011842f000e014c2a1824a808b002c003878900ed008e003842f008a010400580231f4e458478940458016353a01bc02d05f608441228ca1253a295200cc42f0032001c01b8429085a0114738842b03e50116214842b0016001c6c383471df9010e005800703b239c46b44037800e006401b8e7103d500de00c800b01ad008e00583528033006401180071f4e10a400285f88047001c51a800b1f4e10a46938c3522ce011200cc007004602a400c8251020d00660278007004602a40159145006e002c10e87d5081618b400c8c2b00860fbc2fc4043800e01ac054802b0faa4b9410e840b008640f47bc8e6d228a3e2c3c88f8d085e0164071806880b3335c6ad4019800e02a401587d500b200641f78007015200ac3ea8e0a80330064003914502a101a600380a900561f548a284291ab901662148ea6809f001c01180a9005645143ea80458016087a01bc4af006e01640114037885a001c7d38e268047001c7d38350801701a40118021006e10a400580b0806f06cc2148023001610bc0038a350042313c6c7804125ae) (ReplayFast.packedGroup 6 0x53405d801910120ffc22691bc816b02d40e240bb81ee03fc07c40a58f2a00ec29a9145029a02940db81ad036602ec0da9191023e1c4c7c680d100420a440ee40d1862a03da05dc3190f2902963ca8025015614d49729145029a029493e880907fe47cc23b857f015e1b6c1848687095a1134028816f042206f40658019803e0062057c79525ca0bc413980f0814b1e54012803b25ca02bc0de80cb00fa10cc0698275014902be01280ab007614d497282df015e05bc6398ff304ce468c34680ed0602197c7e040af8f2a0b7c01292e50d0603447e680af0daa1b6407681630c6e4bea057c79502823f343438025007614d431984bf0d2a02ec138847b018e01840f180af0d52027c4cd40af8f2a078c048828701aa036c05740c78f2a1a5497290730d9e15f406340d58f2a10142c8815d20e6024407780e281a31e54341853505be00ec0688b9d080a266404f842704be0b8a068c7950a6a00ec05589f3228a053402b8ae91332164c04f829f0c0603f2055c79504da02aa067c0db03b102ae3ca803b228a0534068860b0c1a02ac07980d301ae087c12586a901aa46bc04f80cf01c503ce068860b0c1a10dc055c795015648cc07b40d18f2a451401280d101f603ca07ec0fd01ff10cc06a40f3807614d4639816f23460c0417880f281a31e5401d92e5037a032c712843701a6029607080d10422027c7ae8163014903463ca802103b245140a6801f023e034207ec09105be03e2057c79523e600ec29a80d7043e092c10e825101fa034c3548b31170e2eb45cf80af07520dec1ef84670e962ed40f3859315d903ee3ca91450666009497280e101e503e60ef879481ef1e5415581dc81df1e540f180db01ce02ba076c7950c7a424c2bb907281cf1e548a292b9029903863ca82f50602057c2ed40df886e077206ac431015d02ee3ca815f0175034697b8244818f1e5473185da817b024408c8060816b1e5406380db01ad00963ca8025086607441054097804a10cc1054093a40212547ad4087867a0dca042c9f913ee1b8c4f240838f2a005409d8c608103109c0b3407584da1e52039c7950252075c06d920c80bf1e540b290c2807f00fc7f992cf05a901760b280bc80b3051c7c44051848e1e52021c417044e08a4009833701f5008e2618767002b1e54972805102b601748ae8531004602740708169252e005400880090026017c1518695045603bc03f81b0804704fc02880432236053473780730046016402e915d00ea072c05781051efa080401b4075886602a402cc05100ba056c02c4023800a06a40be81cd004608ec05a407380a239bc298805d0cea4b940ad927700e618c425c82a30d2a1b4488584750c1e039c6b082f30b06415a039c05100ba457433a92e500e9010e02e867500a2010c03984af23721a5436b90630012106c25791b925ca035422e915102c23dcc1ed40738086014403940758dae418c1cd80090026472c5804073a4ee0182021c04300e606240e38e6f00160012039c15b1c82008c737807280870174028815b0086016602590630dae12e407640438086014473780588087446c021814c80e705c4002404380e6010c1498188808708cc1438171000a010c0be407380a201748ae8073050e01440b88005033610cc0824073850e0624973804e80c3035c219809480bb014490684330a62056c2888473015101660418433039501460fd827f252e416c0098c5d18c60184008805109760344818819d034a0162028c05d18ba056c62c8c6300c20754298805080bb008402e406180423d84002815c80bb3d840ad90370026096439340598b8a0982021d06d0e2a40cc01e8035874a0912015c02b0dde1ba457f402d9456457438d40158dae05ac016400d8ac600d4698400b802a09143ca91a50b7a093c12381bf030208640218175020e0e8c006800b024e1d641dc823913020da44c7400d8b7a10940b8800d0215002e02283a3001605d40ff82310182054c0a18059158e2a448b887db0441016602e89b314de2a1a021c24f0f2a091c8d28015048a04a404e8087042605342cd8045020e07fc1188970802b05fc8be879507ba0052016c39b012d00562128151002a04a2015cae30dc22b82013c9b914c2015c511401d8016091200cc7bb2551002e0a6800b003a00640224025a562020200cd0e90f2a0064738845d02b900763ca800b008a00b40208019004a057473881bb049a0072012c1f50f29002e0a68795005634440ae8e71234a01640ba802b00160094098400b8f2a05d40e18019139e45140138795228a002c688815d00321134021402b82a2053400c844d0f2a00ac04d8073027d00ae0a6802b00ea04fa015c7950082451400c8175005602143f1809301be0574203928b20ca3e7484b859f0b36124c03082e720a6449c36d816e81bf1e540ba83c71ce2109400a40938f2a4074808815d084a39c2042c79504a604d4738901d02b901d60a6815100321134039cb130e263e34090813280b3047409f4025829a1e54688815d1ce20084688815d03d20092021c13f020e0f3c0e480f680170814118800a804f0794152402581be001200ac79502ba00540218084802b009400a815d004e130c3b3813f23821c4c7c681010986054c8a3844d0032024a013c00501b6075a012c02502b900560ae8015004b1e5490680211ce2)) (q (ReplayFast.packedGroup 6 0xcea074c0d122aa01c2073c0d1000a057420d8bf3003e083a072c2b101c73f3404b40e180d6037e00e812881bb068c01240d1a5ca034206dcadd0dde2be206cc18f0109028605081088123014c00e821480a7014c048407380a601ca033c0670299035e203814c81ab03a40a6406b80d60532017c02f029901be037814c80ab01540a6404180820532021c1750085006633a801881a702d413b40d1804205b2067c62b03e5026e043809a818f031c047401b8036023a066c283011d0126024827880030004047405d89760172033c04100cd032e5819253242101a603481ea818f3f5c10a401b803607dc0f540c580d6422c0a64071800a0572034c071009e01a4830823b039d00ae015813c8183461438a402d805a1e5202ec05d0f29000e00182688037000c00d40bf8006079205ec71b0f2902ee6b087948173000c50940b78e321e5205ac2d30f2902ce0019274816341c43ca40af9b721e52056ce8f0f2900163ca8003000902ae001911c80f701ec3ca40a9a06a1e52052cef30f29028e83187948143000c923409fa4521e5204ec8010f29026e0018e2a8133426c3ca409798b21e5204ac0032025024600180b6809301243ca4047808e1e52047c003020d0236001860e810f09fc3ca408580060ee2040c003076901f6001825880eb09ec3ca407380060882020c0410f2901c6001807080df02843ca4061813a1e5202fc14f0f290166047879480ab026c3ca405198521e52025c0850096280c37789e880971b8437489e68087000c1dc81b9026d00e63938794804b0a2c01286eb0dca1bc45ca4025804a1ba43778bce804b2e443708b9280071e5400190b1015210c4001801502a5000e0018128803309bc0b340038006008400c920c80071e54021800324fa10c405440038006054a00cc5ed00720094025879507f2006419f805508e249dc04b92e5083a02b4885855b135e06842f082b32531012e2f68043809601b403940258f2a012c03680db25ca009406f879502ba4b94012804b0032016438680511ece02e4088826d04920464021812d036d0166025801923ea0302028c7950bda025c00c8051023207b405940518f2a012c3868f67022231fc95240398f2a012c03680db059100963ca915f00060af40ae80030122012c03680ef0f2a049408c80948007182c001401f98c61e52001c795004a4b9413a80030b86081c839857d0189000e01292e505ea0bc4343821b0072007c20285b3241615dc001401f8f2a00e4226821b04ea014415f822f00960574928801e807300949728021009601640ae801f07da00e40eb401f8f2a086c13a8051057e08bc025815d23d61c4c7c687110f1e1a1c17882f522be4b940128021228a053400f8019241614fc1e682eb17be0fc4058830f19ae0254296816f00461b347b940598d0e0bc417a84052416157c02c90c7215635c484940598f2a101434382f105ea09d400c86cd04fa44bc00880bf0a060262001c0eb07a2000a028c0a5055e0064153404da45629ea025c051027d00de3ca848f20f500c600a831480331e5485a8031241a074c3ca8031012e0064972844b10120ffc2bf80af009a01d48d7809f006e017c3068179010d00de3ca8075235e027c01b92e5101215fc02580af05121a1c8af80310db601341ff91f30af20064225809700fa021c0bc806101c60cac157806f07c201641928b1e80fb1e5403a91af013e00c4306807280df4b941228243047a07ac10b829c80c30ff40b7805989ba016202fc7950196033c06940378f2a4b944048031012e0064225845f00a215e40bb807280631e5493e87950c1609d400c84b5006e00c484d8fcd00de0362018c795006e4b9413a860b019a038400c84b500be00c403084110c0241cc7e6857d0b0e164406c8163010d01860f7801880bf1e5400c808d004201f4104815c8063006425a81670f2a00dc02f82750c16033400c84b5082218047e68fab01b2031c2e0832b00c200c427184a680c31e542088275096a137c4bb405f8f2a0a1c97282750c16033407085ed003212d407a802307fa3f3406c816301ca0ac41068689018e137c26b830b00be01845958b7f17222b845af864501010186185806117562dd457c8b3b01031a041c081e701461faa030cb7715020d2c122405f80be1bb47aa8b3915ee2dcc0f3834d02e6080a02fc05f0c821a045ad830d164e375c3f5405f965229645ae8adf07020d640f38173203100de3ca82750c16033400c808d004212d4972816500be14b483e829b006e392c68686cd01da057400885db0d0a01f435e814b0582139c157802398e6008c37786eb1715008e5c686f1179100663ca801902ca12ec01180211eba020401bc79502ca09d404c800925ca12ec83480e10c160a5414b8601040e0a02011c7950032457c03080ab048e1e548af81e3012245140a6802301c6036c077919101a6057438986a90a4e10147c684d3089a4bf401b82411cc214fc13683d90012392a055c7950032457c05e401980a2006405582df01a102ae3ca801900a200ec8a2814d016a038c0558244812f025c3ca40ab803e048c97b82d703b100663ca80190c1602ac84d407d80fa0764073821081573f3405282af0ef5029606e879480331e5412380a50c16183407b8019086e087a00cc795014a182c30680b501ee038c0558535228a) (ReplayFast.packedGroup 6 0x245c381e1058a4a1493d82c28013003400e8019002a003c202802d0012007c972808d0072006c01385f30d9e16c41e8805a804f0064007800101ba0a6200dc001003202340478015001e06940cc80e3003600ac14680270b6217d451d8a3f1479009e2c28050803f007420280010032023c00785b30b6a007c2a881a5035e00dc0268f590595002600c801d001a00b4202800100de002400f81a50356009a00fc019001e000401181a32435002600e84050002006400792e5011a012400f8009095a06748c5819305320e5c04b40098b86021c00a80010332027c04b80091f9a44dc1ec4039880a116401c808d025e0a3a01cc7fd212216d2006c019005a007420e8001003201bc0478039003607fc006804480730064010801d002a003c9298b030db61b5405282ff0c62160c202855b0b6100b6002800100c2001a00dc0190002003c00d81a514522892015c019001e000416681af0531007600c801500fd0066000801d001e02140158001005a008c9728053001601c40468033083e0062016c00f010a00ac00286750002014c005853500e200cc20f82a300d60be4580402b800a000401283fd25ca014c005853500e2023400f8f9e8053000400ec055005d0046029800b083e01c2007c001001e00440cb807c80230014000800f00b2023c008806f032601840cc818d00be045c16585a3003a00a402b8185143500a64de89b10dde26d200eca6314a61bbc52f4011802201c400e802f083e01cc01f8028803b003c045801c80230084044800f00020054037819303322c0c015400f800a0004008802d0082018400780210db61b5492992cf05f2011c0678138801f00440168fcd012e0014000804100c200b4038806f0022023c36d86d524a6023496782ff080a18c405285830b5e14fc2b18047033a069401c8043001e07fc0344041800a00440168fcd011e14d401d89890112025c929808d165e0d74021402f8002014c025402d8002005404180110ce601c401780330126107c32b804122ba00b400e805d05f212ec0c8404197e60062017c01500e219cc0008053008200bc06b80a30292019c06a833301750046008809501020076002801500e2023c33980010252007408a83ab00a600cc20f814501320276002813504ca000a04cc00503822c0204ac01501130004041c00b00a6037a040c4bb017a121c289407f862a01c2025c00100de037a008c011007f02642c580508023000407080110052011c0ce81a5005702e4015804b0b4600fa023c00500020184023808f048a0e9403aca5b0d5a0542014c00501c2000402985350016023405c4011865a00440404013811a29ac53e86e114fd0046002800100ea0e2c0618011002608b40448225082e0234014810d010a018408b824524f6475203ec32d249d00fe02b803e80e7039418e406b805a170c0bd404381b62ba201fc03f16f603a45be403f807e2e7c3748ba8807f1b8c154403994022e9402b8af8805b016c15186d680370c0c15b4001800200e401680210036005401f806b12fd00fe01080ca807300b400580470036005401680210016023c01c803f12da018c11b8244807f006c00a802d00424b3c021403980360054016800b0042000401c8043034e0ca4190832d048a00fc06680b303b500e601c804380860912035c1530d864832031c1b50d8608d2021c01b002a00b400580210002023c1d28237036a08d415686be80730014016800b0002091409c8081015603341a08c488037001400d802d0016023c01c80c70a4e0eac0218535010a262a021c0050106010a01cc02d0016000400280390106045c4b24039800a14d401d8978805b001403181c5011e00b40e3823b000225ec01c808c80c7075c016808f0d5204fc11d8f6b018a04a201cc039002602a2023c005000d00b60008f9d00e10006000802d00163eb4038402d827e006c01680e1045e41b47a981d6805b0014003801b00020914356896b0bb225a2000c001021e023c12283a5005a096c031813e805b0014000813b0272017c9084001800a023c005807f016209141de808d074a006c1328b8d01b20274000401b800a054200bc00500d614d2007c005038e1aa4111400581a2001420d8070800b0344038915501a2039c002808d0a6603840298085017e2632002c02d01ce0344002825708ba01c2002c08f01ce04cc0688095011a02dc00280ed065e003c77b801b00fa09141d28b11010a068c4bd4005815a03440738133011a001401680e108ba115c0c3810503361b0c5e28ba707be2ec423d80170902011c17a83050b5616cc08d8072816f03442028070801f003c19d92e5096202da076c0d100e1003e068800502b21174202800e817302e417186ef0dd22f3204ac0d10cee02543198637096226b407640958cee034404a800525ca057405bc45d032a029a04ac0b7011e039c09980d1011a09141d280ef0172025404240b985c62e3c3708b8c812b04ac12280d101ce023404a80b9031e02742c186250c623f7c3a9823e81df135408540b78cee105c29d85c701da039c09980d103061ae405b8655011a129c0b7819f010903b606884e908ba0cd40028c36816f171c01680e7026603440c186b90caa02340b78085012a02dc040819f05ea0f82074c6e116f100b6074852d095e005407380e101a2014c038802d0262))) (q (q (ReplayFast.packedGroup 3 0x3400481f90002023c1228535002e0e9403081a5000e296c35681c7046e0062008c0150116004425d9069016a0004014805300160514850807101d60a54053401180220002006c001001a006c008c0110051006e00d80bd0546022c38580af0976003400082450052014c03d800b2142019404681f100e2034c01180790141006e002800d0012006c7e6802f0016091401d807103c200cc20f82e521e9006e00d8008801b002400a800d1f9a006e01285a501710036002800100c2001c122808f001a003c11b800f000201bc04783a5001207e400cc0c11e99003e002800100c200540da8519038d00360478245074a) (ReplayFast.packedGroup 2 0xef434f8001011e0084122800b038e001c0488015001e06d403192450f6a2012001c005001a000403080110006068c0d780091006001c1c583910136004a008c031001b0214001c005001a023c12283a50006001c09c8074800700140478245074a0004030800b019204d4001809d0d560712006c0050022)) (q (ReplayFast.packedGroup 1 0x91411b806d000e000c1de869f000200540378f4d0e2a1c4c81987691f1a0dc419b803d00160a1410080768017001400183bd0402013a004c0050006) (ReplayFast.packedGroup 0 0x4cc0008035011d00060028003077a02240028009011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28264 : (runProg 6 (evenMask 217) (s28264,get4 s28264 0) p28264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h39 h56 h74 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28264 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,(R Z5052 u56 56),Z1006,Z1006⟩,⟨(R u108 Z1853 108),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2856 u103 103),(R (R Z7252 u10 10) u74 74),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z294 u69 69),Z4256,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1193,Z5190,Z1193,Z1193⟩,⟨(R u108 Z2252 108),Z6738,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7474,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨(R u91 Z1388 91),Z5431,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6923,Z2414,Z2414⟩,⟨Z3337,Z7739,Z3337,Z3337⟩⟩,⟨⟨Z790,(R Z4827 u8 8),Z790,Z790⟩,⟨(R u27 Z1564 27),Z5730,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,(R Z7126 u94 94),Z2639,Z2639⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4020 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z5083,Z1036,Z1036⟩,⟨(R u101 Z1939 101),Z6390,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,Z4328,Z384,Z384⟩,⟨Z1234,Z5242,Z1234,Z1234⟩,⟨(R u108 Z2269 108),(R Z6771 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3160,Z7529,Z3160,Z3160⟩⟩,⟨⟨Z687,(R Z4608 u56 56),Z687,Z687⟩,⟨(R u91 Z1421 91),Z5516,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,(R Z6982 u94 94),Z2445,Z2445⟩,⟨Z3437,(R (R Z7775 u104 104) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z816,(R (R Z4898 u8 8) u56 56),Z816,Z816⟩,⟨Z1615,Z5773,Z1615,Z1615⟩,⟨(R u116 Z2689 116),Z7164,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5115,Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R Z6572 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨Z1250,Z5304,Z1250,Z1250⟩,⟨Z2325,Z6846,Z2325,Z2325⟩,⟨Z3211,(R Z7634 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z726,Z4676,Z726,Z726⟩,⟨(R u85 Z1487 85),Z5591,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2548,(R Z7013 u104 104),Z2548,Z2548⟩,⟨Z3510,(R Z7810 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4940,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5852,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3763⟩⟩,⟨⟨⟨Z188,(R Z4176 u56 56),Z188,Z188⟩,⟨(R Z1169 u21 21),(R Z5153 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2157 108),(R Z6617 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),(R Z7435 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4472,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5371,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2371,(R Z6890 u94 94),Z2371,Z2371⟩,⟨Z3267,Z7676,Z3267,Z3267⟩⟩,⟨⟨Z763,(R Z4749 u8 8),Z763,Z763⟩,⟨Z1514,Z5669,Z1514,Z1514⟩,⟨(R u116 Z2582 116),(R Z7074 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3572⟩,⟨⟨Z934,Z4999,Z934,Z934⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨Z2800,(R (R Z7232 u10 10) u74 74),Z2800,Z2800⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5061,Z1018,Z1018⟩,⟨(R u116 Z1860 116),(R (R Z6212 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2889,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z298 u69 69),Z4276,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1202,Z5195,Z1202,Z1202⟩,⟨(R u108 Z2256 108),Z6743,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,Z7502,Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),Z4560,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),Z5443,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R Z6935 u94 94),Z2427,Z2427⟩,⟨Z3353,(R Z7745 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z802 u8 8),(R Z4849 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z5737,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2677 116),Z7135,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u8 8) u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5087,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6462 u104 104),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2934 121),(R Z7296 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z391,Z4344,Z391,Z391⟩,⟨Z1238,Z5253,Z1238,Z1238⟩,⟨(R u108 Z2273 108),(R Z6792 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3172,Z7534,Z3172,Z3172⟩⟩,⟨⟨Z699,Z4624,Z699,Z699⟩,⟨(R u91 Z1425 91),Z5539,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,(R Z6993 u104 104),Z2455,Z2455⟩,⟨Z3456,(R Z7786 u128 128),Z3456,Z3456⟩⟩,⟨⟨Z820,(R Z4903 u8 8),Z820,Z820⟩,⟨Z1625,Z5788,Z1625,Z1625⟩,⟨(R u116 Z2693 116),(R Z7172 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1125 85),(R Z5123 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2106 121),Z6589,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R Z7372 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4416,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5327,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,Z6853,Z2345,Z2345⟩,⟨Z3236,Z7647,Z3236,Z3236⟩⟩,⟨⟨Z747,Z4692,Z747,Z747⟩,⟨Z1502,Z5595,Z1502,Z1502⟩,⟨(R Z2564 u52 52),Z7034,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3538,(R (R Z7817 u104 104) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z898,Z4967,Z898,Z898⟩,⟨Z1726,(R Z5869 u56 56),Z1726,Z1726⟩,⟨Z2753,(R (R Z7200 u10 10) u74 74),Z2753,Z2753⟩,Z3783⟩⟩,⟨⟨⟨Z192,Z4192,Z192,Z192⟩,⟨(R u85 Z1175 85),Z5173,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2193 u44 44),(R Z6621 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z7451,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z600 108),Z4492,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1364 27),(R Z5399 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2376,Z6899,Z2376,Z2376⟩,⟨Z3274,(R Z7691 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z768,(R (R Z4764 u8 8) u56 56),Z768,Z768⟩,⟨Z1518,Z5691,Z1518,Z1518⟩,⟨Z2587,Z7083,Z2587,Z2587⟩,Z3578⟩,⟨⟨(R u27 Z945 27),Z5011,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,(R Z6071 u104 104),Z1815,Z1815⟩,⟨Z2804,(R (R (R Z7237 u10 10) u74 74) u128 128),Z2804,Z2804⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z5070,Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z6314,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2914 57),(R (R Z7263 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4292,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5211,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R (R Z6752 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),Z7510,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,(R Z4576 u56 56),Z673,Z673⟩,⟨(R u27 Z1397 27),(R Z5460 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2433 u103 103),Z6940,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3375,Z7760,Z3375,Z3375⟩⟩,⟨⟨Z807,(R Z4858 u8 8),Z807,Z807⟩,⟨(R u91 Z1586 91),Z5750,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2681 116),Z7143,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5091,Z1106,Z1106⟩,⟨(R u39 (R u37 Z1969 37) 39),(R Z6495 u94 94),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u121 Z2939 121),Z7334,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4364,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1242,Z5266,Z1242,Z1242⟩,⟨(R u101 Z2307 101),Z6819,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3183,(R Z7540 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4644,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u91 Z1429 91),Z5570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2468 108),(R Z7001 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3470,Z7794,Z3470,Z3470⟩⟩,⟨⟨Z825,Z4910,Z825,Z825⟩,⟨Z1649,(R Z5834 u56 56),Z1649,Z1649⟩,⟨(R u116 Z2697 116),(R (R Z7178 u10 10) u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3722⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,⟨Z1133,Z5135,Z1133,Z1133⟩,⟨Z2134,Z6596,Z2134,Z2134⟩,⟨(R u57 Z2955 57),Z7401,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5340,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2353 u38 38) u45 45),(R Z6858 u104 104),(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨Z3253,Z7655,Z3253,Z3253⟩⟩,⟨⟨Z753,Z4708,Z753,Z753⟩,⟨Z1506,Z5616,Z1506,Z1506⟩,⟨(R u116 Z2570 116),(R (R Z7044 u10 10) u74 74),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3548,(R Z7848 u128 128),Z3548,Z3548⟩⟩,⟨⟨Z920,Z4985,Z920,Z920⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z7207 u10 10) u74 74) u104 104),(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z2777 u38 38) u53 53) u56 56)⟩,Z3789⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4224,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨(R u108 Z2198 108),(R (R Z6625 u104 104) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7458,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1379 91),Z5403,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,(R (R (R Z6906 u10 10) u74 74) u94 94),Z2380,Z2380⟩,⟨Z3283,(R Z7700 u94 94),Z3283,Z3283⟩⟩,⟨⟨Z774,(R Z4784 u8 8),Z774,Z774⟩,⟨Z1524,Z5700,Z1524,Z1524⟩,⟨(R Z2616 u52 52),Z7093,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3593⟩,⟨⟨(R u91 Z973 91),Z5030,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2834,(R (R (R Z7242 u10 10) u74 74) u94 94),Z2834,Z2834⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4004 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1031 116),Z5075,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6370 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u57 Z2923 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4308,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1230,Z5232,Z1230,Z1230⟩,⟨(R u108 Z2265 108),(R (R Z6758 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),Z7522,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u27 Z1401 27),Z5492,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z6972,Z2438,Z2438⟩,⟨Z3432,(R Z7770 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z812,(R (R Z4885 u8 8) u56 56),Z812,Z812⟩,⟨(R u91 Z1596 91),Z5767,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2685 116),(R Z7150 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R Z5111 u56 56),Z1110,Z1110⟩,⟨(R u39 (R u37 Z1973 37) 39),(R Z6540 u104 104),(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2943 121),(R Z7347 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4384,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1246,Z5295,Z1246,Z1246⟩,⟨(R u101 Z2316 101),(R Z6830 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7545 u104 104) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4660 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1450,(R Z5581 u56 56),Z1450,Z1450⟩,⟨(R u121 Z2516 121),Z7007,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3495,(R Z7805 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z859 65),(R Z4917 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5848 u56 56),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u101 Z2732 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3747⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4160,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1147 u94 94),Z5145,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2145 108),(R Z6605 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),Z7425,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4456 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1329,Z5360,Z1329,Z1329⟩,⟨Z2367,Z6869,Z2367,Z2367⟩,⟨(R Z3260 u128 128),(R Z7662 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨Z1510,Z5656,Z1510,Z1510⟩,⟨(R u116 Z2578 116),(R (R Z7051 u10 10) u74 74),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3566⟩,⟨⟨Z930,Z4994,Z930,Z930⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨Z2794,(R (R (R Z7227 u10 10) u74 74) u94 94),Z2794,Z2794⟩,Z3813⟩⟩,⟨⟨⟨Z287,(R Z4240 u56 56),Z287,Z287⟩,⟨(R u85 Z1187 85),Z5185,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7463 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4528,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1383 91),(R Z5413 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R (R Z6911 u10 10) u74 74),Z2389,Z2389⟩,⟨(R Z3290 u56 56),(R Z7733 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z780,(R Z4806 u8 8),Z780,Z780⟩,⟨(R u27 Z1554 27),Z5710,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2623 116),Z7116,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3599⟩,⟨⟨Z989,Z5041,Z989,Z989⟩,⟨(R u108 Z1846 108),(R (R Z6188 u10 10) u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,(R (R (R (R Z7247 u10 10) u74 74) u94 94) u128 128),Z2843,Z2843⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1011 u52 52),Z5056,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1854 116),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2857 u103 103),(R (R Z7254 u10 10) u74 74),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z295 u69 69),Z4264,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1194,Z5191,Z1194,Z1194⟩,⟨(R u108 Z2253 108),Z6739,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7478 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨(R u91 Z1389 91),Z5432,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z6924 u104 104),Z2418,Z2418⟩,⟨Z3339,(R Z7740 u128 128),Z3339,Z3339⟩⟩,⟨⟨Z796,(R (R Z4834 u8 8) u56 56),Z796,Z796⟩,⟨(R u27 Z1565 27),(R Z5734 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,Z7128,Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4024 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1070 85),(R Z5084 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1940 101),Z6396,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z385,Z4332,Z385,Z385⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨(R u108 Z2270 108),Z6784,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3169,(R Z7530 u128 128),Z3169,Z3169⟩⟩,⟨⟨Z691,Z4612,Z691,Z691⟩,⟨(R u91 Z1422 91),Z5526,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,(R Z6983 u94 94),Z2449,Z2449⟩,⟨Z3439,Z7782,Z3439,Z3439⟩⟩,⟨⟨Z817,(R (R Z4899 u8 8) u56 56),Z817,Z817⟩,⟨Z1620,Z5778,Z1620,Z1620⟩,⟨(R u116 Z2690 116),Z7165,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5116,Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z6578,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),Z7367,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4404,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1252,Z5305,Z1252,Z1252⟩,⟨Z2329,(R Z6848 u104 104),Z2329,Z2329⟩,⟨Z3219,(R Z7638 u94 94),Z3219,Z3219⟩⟩,⟨⟨Z728,(R Z4680 u56 56),Z728,Z728⟩,⟨(R u85 Z1493 85),Z5592,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2560,(R Z7014 u104 104),Z2560,Z2560⟩,⟨Z3512,(R (R Z7811 u104 104) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z883,Z4945,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3775⟩⟩,⟨⟨⟨Z189,Z4180,Z189,Z189⟩,⟨(R Z1170 u21 21),Z5155,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2160,(R Z6618 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2980 121),(R Z7438 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4476,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5372,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2373,Z6892,Z2373,Z2373⟩,⟨Z3268,Z7679,Z3268,Z3268⟩⟩,⟨⟨Z764,(R Z4752 u8 8),Z764,Z764⟩,⟨Z1515,Z5671,Z1515,Z1515⟩,⟨(R u116 Z2583 116),Z7077,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3574⟩,⟨⟨Z935,Z5000,Z935,Z935⟩,⟨(R Z1812 u103 103),Z6066,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2801,(R (R Z7233 u10 10) u74 74),Z2801,Z2801⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1019 116),Z5066,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6214 u10 10) u74 74),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2892 116),(R (R Z7259 u10 10) u74 74),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z300,Z4280,Z300,Z300⟩,⟨Z1203,Z5196,Z1203,Z1203⟩,⟨(R u108 Z2257 108),Z6746,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),Z7503,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4564,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,(R Z5450 u56 56),Z1394,Z1394⟩,⟨(R Z2429 u103 103),Z6936,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3359,(R Z7746 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z803 u8 8),(R Z4852 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R Z5747 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2678 116),Z7139,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4040 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5088,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z6464 u104 104),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 Z2935 121),Z7298,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z393,Z4348,Z393,Z393⟩,⟨Z1239,Z5255,Z1239,Z1239⟩,⟨(R u108 Z2274 108),Z6796,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3173,Z7536,Z3173,Z3173⟩⟩,⟨⟨Z701,Z4628,Z701,Z701⟩,⟨(R u91 Z1426 91),Z5540,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2458 u44 44),Z6996,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3462,Z7788,Z3462,Z3462⟩⟩,⟨⟨Z821,Z4905,Z821,Z821⟩,⟨Z1626,(R Z5812 u56 56),Z1626,Z1626⟩,⟨(R u116 Z2694 116),(R (R Z7173 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1127 85),Z5124,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2112,Z6590,Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R Z7374 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4424,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5328,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,⟨Z3237,Z7650,Z3237,Z3237⟩⟩,⟨⟨Z749,(R Z4696 u56 56),Z749,Z749⟩,⟨Z1503,Z5596,Z1503,Z1503⟩,⟨(R Z2565 u52 52),(R (R Z7039 u10 10) u74 74),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3539,Z7835,Z3539,Z3539⟩⟩,⟨⟨Z901,Z4979,Z901,Z901⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z5870 u56 56),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2771,(R (R (R Z7204 u10 10) u74 74) u94 94),Z2771,Z2771⟩,Z3784⟩⟩,⟨⟨⟨Z193,Z4204,Z193,Z193⟩,⟨(R u85 Z1176 85),(R Z5174 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2194 u44 44),(R Z6622 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7453 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R Z4500 u56 56),Z608,Z608⟩,⟨(R u27 Z1365 27),Z5400,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2377,(R (R Z6901 u10 10) u74 74),Z2377,Z2377⟩,⟨Z3276,(R Z7694 u94 94),Z3276,Z3276⟩⟩,⟨⟨Z770,(R Z4766 u8 8),Z770,Z770⟩,⟨Z1519,Z5693,Z1519,Z1519⟩,⟨Z2592,Z7085,Z2592,Z2592⟩,Z3579⟩,⟨⟨(R u27 Z954 27),Z5020,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1817 u103 103),(R Z6072 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2805,(R (R (R Z7238 u10 10) u74 74) u94 94),Z2805,Z2805⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3992 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1028 116),Z5071,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1898 101),Z6316,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4296,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5212,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R (R Z6754 u10 10) u74 74),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),(R Z7512 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4580,Z674,Z674⟩,⟨(R u27 Z1398 27),Z5462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),(R Z6948 u94 94),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3376,Z7761,Z3376,Z3376⟩⟩,⟨⟨Z808,(R Z4861 u8 8),Z808,Z808⟩,⟨(R u91 Z1590 91),Z5751,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2682 116),(R Z7144 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5098 u56 56),Z1107,Z1107⟩,⟨(R u39 (R u37 Z1970 37) 39),(R Z6496 u94 94),(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u121 Z2940 121),Z7337,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4368,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1243,Z5276,Z1243,Z1243⟩,⟨(R u101 Z2310 101),Z6820,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R Z7541 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R Z719 u74 74),Z4648,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1430 91),Z5572,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2474 108),Z7003,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3472,(R Z7795 u128 128),Z3472,Z3472⟩⟩,⟨⟨Z826,Z4913,Z826,Z826⟩,⟨(R Z1653 u94 94),Z5844,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2698 116),(R (R Z7179 u10 10) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3724⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,⟨Z1134,Z5138,Z1134,Z1134⟩,⟨(R Z2138 u44 44),(R Z6598 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2956 57),Z7402,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5347,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),(R Z6860 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3257,Z7657,Z3257,Z3257⟩⟩,⟨⟨Z754,(R Z4712 u56 56),Z754,Z754⟩,⟨Z1507,Z5636,Z1507,Z1507⟩,⟨(R u116 Z2571 116),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3550⟩,⟨⟨Z924,Z4986,Z924,Z924⟩,⟨Z1759,Z5989,Z1759,Z1759⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7209 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3792⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4228,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1182,Z5178,Z1182,Z1182⟩,⟨(R u108 Z2201 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7459,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4516,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1380 91),Z5406,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,(R (R Z6907 u10 10) u74 74),Z2381,Z2381⟩,⟨(R Z3286 u56 56),(R Z7702 u94 94),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z775,(R Z4800 u8 8),Z775,Z775⟩,⟨Z1525,(R Z5702 u56 56),Z1525,Z1525⟩,⟨(R Z2618 u52 52),Z7109,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3594⟩,⟨⟨(R u91 Z979 91),(R Z5038 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,(R Z6138 u104 104),Z1825,Z1825⟩,⟨Z2837,(R (R (R Z7243 u10 10) u74 74) u94 94),Z2837,Z2837⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4008 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1033 116),Z5077,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1936 101),(R Z6372 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2924 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z380,Z4312,Z380,Z380⟩,⟨Z1231,Z5235,Z1231,Z1231⟩,⟨(R u108 Z2266 108),(R (R Z6762 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),(R Z7523 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z681,Z4596,Z681,Z681⟩,⟨(R u27 Z1402 27),(R Z5503 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,Z6973,Z2439,Z2439⟩,⟨Z3433,(R Z7771 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z813,(R Z4887 u8 8),Z813,Z813⟩,⟨(R u91 Z1597 91),Z5769,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2686 116),(R (R Z7151 u104 104) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z5112,Z1111,Z1111⟩,⟨(R u39 (R u37 Z1974 37) 39),Z6552,(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R u121 Z2944 121),Z7353,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4388,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1247,Z5296,Z1247,Z1247⟩,⟨(R u101 Z2317 101),Z6839,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7559,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4664,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1457,(R Z5582 u56 56),Z1457,Z1457⟩,⟨(R u121 Z2525 121),(R Z7008 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3496,(R Z7806 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4918,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1657 u128 128),(R Z5849 u56 56),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 Z2734 101),(R (R Z7190 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3749⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,⟨Z1148,Z5146,Z1148,Z1148⟩,⟨Z2148,(R Z6606 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2976 121),(R Z7426 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4460,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1330 u10 10),Z5366,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2368,Z6871,Z2368,Z2368⟩,⟨(R Z3262 u128 128),(R Z7664 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z759,Z4728,Z759,Z759⟩,⟨Z1511,(R Z5659 u56 56),Z1511,Z1511⟩,⟨(R u116 Z2579 116),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3568⟩,⟨⟨Z931,Z4995,Z931,Z931⟩,⟨Z1763,(R Z5998 u104 104),Z1763,Z1763⟩,⟨Z2795,(R (R Z7228 u10 10) u74 74),Z2795,Z2795⟩,Z3814⟩⟩,⟨⟨⟨Z288,Z4244,Z288,Z288⟩,⟨(R u85 Z1188 85),(R Z5187 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2222,(R (R Z6731 u10 10) u74 74),Z2222,Z2222⟩,⟨Z3052,(R Z7465 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4532,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1384 91),Z5415,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z6915 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨Z781,(R (R Z4809 u8 8) u56 56),Z781,Z781⟩,⟨(R u27 Z1558 27),Z5715,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2626 116),(R Z7118 u94 94),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3602⟩,⟨⟨Z995,Z5042,Z995,Z995⟩,⟨(R u116 Z1847 116),(R (R Z6194 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2850,(R (R Z7248 u10 10) u74 74),Z2850,Z2850⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1013 u52 52),Z5057,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2858 u103 103),(R (R Z7255 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z296 u69 69),Z4268,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u108 Z2254 108),(R Z6740 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),Z7481,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z660,Z4552,Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z5439 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,Z6926,Z2420,Z2420⟩,⟨Z3341,(R Z7742 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z798 u8 8),(R Z4836 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),Z5735,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2674 116),(R Z7129 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5085,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z6456,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7286 u10 10) u74 74) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4336,Z387,Z387⟩,⟨Z1236,Z5245,Z1236,Z1236⟩,⟨(R u108 Z2271 108),Z6787,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3170,(R Z7531 u104 104),Z3170,Z3170⟩⟩,⟨⟨(R Z694 u10 10),Z4616,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1423 91),Z5529,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,(R Z6986 u94 94),Z2450,Z2450⟩,⟨Z3441,Z7784,Z3441,Z3441⟩⟩,⟨⟨Z818,(R (R Z4900 u8 8) u56 56),Z818,Z818⟩,⟨Z1621,(R Z5784 u56 56),Z1621,Z1621⟩,⟨(R u116 Z2691 116),(R Z7166 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z5119,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2100 121),Z6580,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R Z7369 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4408 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5310,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,Z6850,Z2341,Z2341⟩,⟨Z3220,Z7643,Z3220,Z3220⟩⟩,⟨⟨Z729,Z4684,Z729,Z729⟩,⟨(R Z1496 u94 94),Z5593,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2562 u52 52),(R (R Z7015 u104 104) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3515,(R Z7815 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z894,Z4947,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5865 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7196 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3776⟩⟩,⟨⟨⟨Z190,Z4184,Z190,Z190⟩,⟨Z1173,Z5156,Z1173,Z1173⟩,⟨(R Z2168 u74 74),(R Z6619 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2981 121),Z7448,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,Z4480,Z596,Z596⟩,⟨(R Z1357 u74 74),Z5381,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2374,(R Z6893 u104 104),Z2374,Z2374⟩,⟨Z3270,Z7680,Z3270,Z3270⟩⟩,⟨⟨Z765,(R Z4753 u8 8),Z765,Z765⟩,⟨Z1516,Z5688,Z1516,Z1516⟩,⟨Z2584,Z7080,Z2584,Z2584⟩,Z3575⟩,⟨⟨Z936,Z5005,Z936,Z936⟩,⟨(R Z1813 u103 103),Z6068,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2802,(R (R Z7235 u10 10) u74 74),Z2802,Z2802⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1022 116),Z5067,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1890 101),(R (R Z6224 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2898 116),(R (R Z7260 u10 10) u74 74),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z331,Z4284,Z331,Z331⟩,⟨Z1206,Z5203,Z1206,Z1206⟩,⟨(R u108 Z2259 108),(R Z6747 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R Z7504 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4568,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z5452,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),Z6937,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3372,(R (R Z7747 u104 104) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z805,(R (R Z4855 u8 8) u56 56),Z805,Z805⟩,⟨(R u91 Z1584 91),(R Z5748 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2679 116),Z7140,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5089,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6493 u94 94),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 Z2936 121),(R Z7299 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z396,(R Z4356 u56 56),Z396,Z396⟩,⟨Z1240,Z5256,Z1240,Z1240⟩,⟨(R u108 Z2275 108),Z6797,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3174,Z7537,Z3174,Z3174⟩⟩,⟨⟨Z706,(R Z4636 u56 56),Z706,Z706⟩,⟨(R u91 Z1427 91),Z5550,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2462 108),Z6998,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3463,Z7789,Z3463,Z3463⟩⟩,⟨⟨Z822,Z4908,Z822,Z822⟩,⟨Z1627,Z5821,Z1627,Z1627⟩,⟨(R u116 Z2695 116),(R (R Z7176 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1128 85),Z5127,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2117,Z6591,Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R Z7375 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4428,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5333,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2350 u38 38) u45 45),(R Z6855 u128 128),(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨Z3251,(R Z7652 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z751,Z4700,Z751,Z751⟩,⟨Z1504,Z5601,Z1504,Z1504⟩,⟨(R Z2567 u52 52),(R (R Z7041 u10 10) u74 74),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3540,(R Z7836 u128 128),Z3540,Z3540⟩⟩,⟨⟨Z906,Z4983,Z906,Z906⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z5871 u56 56),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R Z7205 u10 10) u74 74),(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩,Z3786⟩⟩,⟨⟨⟨Z247,Z4212,Z247,Z247⟩,⟨(R u85 Z1177 85),Z5175,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2195 u44 44),(R Z6623 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7455,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4504,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1377 27),Z5401,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,(R (R Z6902 u10 10) u74 74),Z2378,Z2378⟩,⟨Z3277,(R (R Z7696 u94 94) u128 128),Z3277,Z3277⟩⟩,⟨⟨Z772,(R Z4767 u8 8),Z772,Z772⟩,⟨Z1520,Z5695,Z1520,Z1520⟩,⟨Z2594,Z7086,Z2594,Z2594⟩,Z3589⟩,⟨⟨(R u91 Z967 91),Z5021,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨Z2806,(R (R (R Z7239 u10 10) u74 74) u94 94),Z2806,Z2806⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3996 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,Z5073,Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z6366,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4300 u56 56),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5218 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),(R (R Z6755 u10 10) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R Z7513 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z675,Z4584,Z675,Z675⟩,⟨(R u27 Z1399 27),Z5472,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z6949,Z2435,Z2435⟩,⟨Z3378,(R Z7762 u128 128),Z3378,Z3378⟩⟩,⟨⟨Z810,(R (R Z4864 u8 8) u56 56),Z810,Z810⟩,⟨(R u91 Z1591 91),Z5752,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2683 116),(R Z7146 u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5101,Z1108,Z1108⟩,⟨(R u39 (R u37 Z1971 37) 39),Z6536,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u121 Z2941 121),(R Z7343 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4376,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1244,Z5292,Z1244,Z1244⟩,⟨(R u101 Z2311 101),(R Z6821 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3201,(R Z7543 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4652,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1446,Z5578,Z1446,Z1446⟩,⟨(R (R Z2485 u104 104) u128 128),Z7004,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3473,(R Z7796 u128 128),Z3473,Z3473⟩⟩,⟨⟨Z828,Z4914,Z828,Z828⟩,⟨(R (R Z1654 u94 94) u128 128),Z5845,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2699 116),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3743⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,⟨Z1137,Z5141,Z1137,Z1137⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6599 u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),(R Z7403 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z570,Z4448,Z570,Z570⟩,⟨Z1307,Z5349,Z1307,Z1307⟩,⟨Z2365,(R Z6861 u104 104),Z2365,Z2365⟩,⟨(R Z3258 u128 128),Z7658,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z755,(R Z4716 u56 56),Z755,Z755⟩,⟨Z1508,Z5644,Z1508,Z1508⟩,⟨Z2573,(R (R Z7047 u10 10) u74 74),Z2573,Z2573⟩,Z3563⟩,⟨⟨Z925,Z4988,Z925,Z925⟩,⟨Z1760,Z5993,Z1760,Z1760⟩,⟨Z2790,(R (R Z7210 u10 10) u74 74),Z2790,Z2790⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4232,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1184,Z5180,Z1184,Z1184⟩,⟨(R u108 Z2203 108),(R (R Z6627 u104 104) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7460 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5409,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z6908 u10 10) u74 74),Z2382,Z2382⟩,⟨(R Z3288 u56 56),(R Z7703 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z777,(R Z4802 u8 8),Z777,Z777⟩,⟨Z1526,(R Z5703 u56 56),Z1526,Z1526⟩,⟨(R Z2619 u52 52),(R Z7110 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3595⟩,⟨⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1831,Z6162,Z1831,Z1831⟩,⟨Z2839,(R (R (R Z7245 u10 10) u74 74) u94 94),Z2839,Z2839⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4012 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1034 116),Z5081,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1937 101),Z6382,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z381,Z4320,Z381,Z381⟩,⟨Z1232,Z5240,Z1232,Z1232⟩,⟨(R u108 Z2267 108),Z6769,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,Z7526,Z3155,Z3155⟩⟩,⟨⟨Z685,Z4600,Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z5504 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R Z6974 u104 104),Z2443,Z2443⟩,⟨Z3434,(R Z7773 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z814,(R Z4892 u8 8),Z814,Z814⟩,⟨(R u91 Z1598 91),(R Z5770 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2687 116),Z7158,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,Z5113,Z1112,Z1112⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6564,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z7356,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4392,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1248,Z5298,Z1248,Z1248⟩,⟨(R u101 Z2320 101),(R Z6840 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7566 u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R Z1469 u21 21),Z5587,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2537,(R Z7010 u104 104),Z2537,Z2537⟩,⟨Z3508,(R (R Z7807 u104 104) u128 128),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z866 65),Z4919,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5850,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7191 u10 10) u74 74) u94 94),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z4168,Z184,Z184⟩,⟨Z1155,Z5147,Z1155,Z1155⟩,⟨(R u108 Z2154 108),(R Z6607 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),Z7428,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4464,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1331 u10 10),(R Z5369 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2369,(R Z6873 u128 128),Z2369,Z2369⟩,⟨Z3263,(R Z7665 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z760,Z4732,Z760,Z760⟩,⟨Z1512,Z5660,Z1512,Z1512⟩,⟨(R u116 Z2580 116),Z7059,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3569⟩,⟨⟨Z932,Z4996,Z932,Z932⟩,⟨Z1765,(R Z5999 u104 104),Z1765,Z1765⟩,⟨Z2797,(R (R Z7229 u10 10) u74 74),Z2797,Z2797⟩,Z3816⟩⟩,⟨⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R u85 Z1189 85),(R Z5188 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2250 108),Z6733,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7466 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4536,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1385 91),Z5416,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6917,Z2401,Z2401⟩,⟨Z3322,Z7736,Z3322,Z3322⟩⟩,⟨⟨Z783,(R Z4810 u8 8),Z783,Z783⟩,⟨(R u27 Z1559 27),Z5716,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2627 116),(R Z7119 u94 94),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3603⟩,⟨⟨Z1000,Z5048,Z1000,Z1000⟩,⟨Z1848,(R (R Z6198 u10 10) u74 74),Z1848,Z1848⟩,⟨(R Z2853 u103 103),(R (R (R Z7249 u10 10) u74 74) u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3890,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z1014 u52 52),Z5060,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1859 108),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2886 116),(R (R (R Z7256 u10 10) u74 74) u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4272,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1201,Z5193,Z1201,Z1201⟩,⟨(R u108 Z2255 108),Z6742,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7482 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4556,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),Z5441,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6934,Z2424,Z2424⟩,⟨Z3352,(R Z7743 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4845 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z5736,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2675 116),Z7132,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4032 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5086,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1957 u104 104),Z6460,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2933 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z390,Z4340,Z390,Z390⟩,⟨Z1237,Z5252,Z1237,Z1237⟩,⟨(R u108 Z2272 108),Z6788,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3171,Z7533,Z3171,Z3171⟩⟩,⟨⟨(R Z697 u10 10),Z4620,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u91 Z1424 91),(R Z5538 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z6992,Z2451,Z2451⟩,⟨Z3443,Z7785,Z3443,Z3443⟩⟩,⟨⟨Z819,(R Z4901 u8 8),Z819,Z819⟩,⟨Z1622,(R Z5785 u56 56),Z1622,Z1622⟩,⟨(R u116 Z2692 116),Z7170,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1124 85),Z5122,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),Z6584,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),(R Z7371 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5316,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,Z6851,Z2342,Z2342⟩,⟨Z3221,(R Z7644 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z731,Z4688,Z731,Z731⟩,⟨Z1501,(R Z5594 u56 56),Z1501,Z1501⟩,⟨(R Z2563 u52 52),Z7029,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3536,(R (R Z7816 u104 104) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z896,Z4949,Z896,Z896⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7197 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3780⟩⟩,⟨⟨⟨Z191,Z4188,Z191,Z191⟩,⟨(R Z1174 u21 21),Z5163,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2188,(R Z6620 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z7450,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4488,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5398,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2375,Z6896,Z2375,Z2375⟩,⟨Z3271,(R Z7688 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z766,(R Z4757 u8 8),Z766,Z766⟩,⟨Z1517,Z5690,Z1517,Z1517⟩,⟨Z2586,(R Z7081 u128 128),Z2586,Z2586⟩,Z3577⟩,⟨⟨(R u27 Z941 27),Z5010,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1814 u103 103),(R Z6070 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2803,(R (R Z7236 u10 10) u74 74),Z2803,Z2803⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1025 116),Z5068,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1891 101),(R Z6251 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7262 u10 10) u74 74),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z334,Z4288,Z334,Z334⟩,⟨Z1212,Z5205,Z1212,Z1212⟩,⟨(R u108 Z2260 108),(R (R Z6750 u10 10) u74 74),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),Z7507,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z671,Z4572,Z671,Z671⟩,⟨(R u27 Z1396 27),Z5457,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),(R Z6938 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3373,Z7756,Z3373,Z3373⟩⟩,⟨⟨Z806,(R Z4857 u8 8),Z806,Z806⟩,⟨(R u91 Z1585 91),(R Z5749 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2680 116),Z7142,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5090,Z1095,Z1095⟩,⟨(R u39 (R u37 Z1962 37) 39),(R Z6494 u94 94),(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z401 u104 104),Z4360,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1241,(R Z5264 u56 56),Z1241,Z1241⟩,⟨(R u101 Z2304 101),(R Z6798 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,(R Z7538 u128 128),Z3178,Z3178⟩⟩,⟨⟨Z712,Z4640,Z712,Z712⟩,⟨(R u91 Z1428 91),(R Z5568 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2465,Z6999,Z2465,Z2465⟩,⟨Z3465,(R Z7790 u128 128),Z3465,Z3465⟩⟩,⟨⟨Z823,Z4909,Z823,Z823⟩,⟨Z1640,Z5829,Z1640,Z1640⟩,⟨(R u116 Z2696 116),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1131 85),(R Z5134 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2122,Z6592,Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4432,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5337,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2351 u38 38) u45 45),(R Z6857 u104 104),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨Z3252,Z7654,Z3252,Z3252⟩⟩,⟨⟨Z752,Z4704,Z752,Z752⟩,⟨Z1505,Z5606,Z1505,Z1505⟩,⟨(R u116 Z2568 116),(R (R Z7043 u10 10) u74 74),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3546,Z7846,Z3546,Z3546⟩⟩,⟨⟨Z913,Z4984,Z913,Z913⟩,⟨(R (R Z1737 u33 33) u38 38),Z5872,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R Z7206 u10 10) u74 74),(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R (R Z2776 u38 38) u53 53) u56 56)⟩,Z3787⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4220,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1178 85),Z5176,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2197 108),(R Z6624 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7456,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4508,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1378 91),Z5402,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,(R (R Z6905 u10 10) u74 74),Z2379,Z2379⟩,⟨Z3280,(R Z7699 u94 94),Z3280,Z3280⟩⟩,⟨⟨Z773,(R Z4774 u8 8),Z773,Z773⟩,⟨Z1522,Z5699,Z1522,Z1522⟩,⟨(R Z2615 u52 52),Z7090,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3591⟩,⟨⟨(R u91 Z971 91),Z5029,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,(R (R Z6102 u10 10) u74 74),Z1819,Z1819⟩,⟨Z2824,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z2824,Z2824⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4000 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1030 116),Z5074,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),Z6368,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4304,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1229,Z5228,Z1229,Z1229⟩,⟨(R u108 Z2264 108),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R Z7520 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z679,Z4588,Z679,Z679⟩,⟨(R u27 Z1400 27),Z5491,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,(R Z6951 u104 104),Z2437,Z2437⟩,⟨Z3380,(R Z7767 u128 128),Z3380,Z3380⟩⟩,⟨⟨Z811,(R Z4867 u8 8),Z811,Z811⟩,⟨(R u91 Z1592 91),Z5760,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2684 116),(R Z7149 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨Z1109,Z5110,Z1109,Z1109⟩,⟨(R u39 (R u37 Z1972 37) 39),(R Z6538 u104 104),(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u121 Z2942 121),(R Z7344 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4380,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1245,Z5293,Z1245,Z1245⟩,⟨(R u101 Z2313 101),(R Z6829 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3205 u128 128),(R Z7544 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z721 u94 94),Z4656,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7006,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3475,(R Z7803 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z829,Z4916,Z829,Z829⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5847 u56 56),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u101 Z2729 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3746⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,⟨Z1140,(R Z5144 u56 56),Z1140,Z1140⟩,⟨(R u108 Z2144 108),(R Z6600 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),Z7424,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z582,Z4452,Z582,Z582⟩,⟨(R Z1328 u10 10),Z5358,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2366,(R (R Z6862 u104 104) u128 128),Z2366,Z2366⟩,⟨(R Z3259 u128 128),(R Z7659 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z757,(R Z4720 u56 56),Z757,Z757⟩,⟨Z1509,Z5650,Z1509,Z1509⟩,⟨Z2577,(R (R Z7048 u10 10) u74 74),Z2577,Z2577⟩,Z3564⟩,⟨⟨Z927,Z4989,Z927,Z927⟩,⟨Z1761,Z5994,Z1761,Z1761⟩,⟨Z2792,(R (R Z7213 u10 10) u74 74),Z2792,Z2792⟩,Z3811⟩⟩,⟨⟨⟨Z285,Z4236,Z285,Z285⟩,⟨(R u85 Z1186 85),Z5184,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2205 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7462 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨(R u91 Z1382 91),(R Z5412 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2388,Z2388⟩,⟨(R Z3289 u56 56),(R (R Z7704 u94 94) u128 128),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z778,(R Z4803 u8 8),Z778,Z778⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨(R u116 Z2621 116),Z7113,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3598⟩,⟨⟨Z985,Z5040,Z985,Z985⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6186 u10 10) u74 74),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2841,(R (R (R Z7246 u10 10) u74 74) u94 94),Z2841,Z2841⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4016 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1035 116),Z5082,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1938 101),Z6384,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2929 57),(R (R Z7278 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z382,Z4324,Z382,Z382⟩,⟨Z1233,Z5241,Z1233,Z1233⟩,⟨(R u108 Z2268 108),Z6770,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,Z7528,Z3158,Z3158⟩⟩,⟨⟨Z686,Z4604,Z686,Z686⟩,⟨(R u27 Z1404 27),(R Z5505 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,Z6980,Z2444,Z2444⟩,⟨Z3436,(R Z7774 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z815,(R Z4896 u8 8),Z815,Z815⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨(R u116 Z2688 116),Z7161,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨(R u57 Z2067 57),(R Z6570 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z455 u74 74),Z4396,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1249,Z5300,Z1249,Z1249⟩,⟨(R u101 Z2322 101),Z6843,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7633 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z725,Z4672,Z725,Z725⟩,⟨Z1470,Z5588,Z1470,Z1470⟩,⟨Z2541,(R Z7011 u104 104),Z2541,Z2541⟩,⟨Z3509,(R Z7809 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4939,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5851,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z7192 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4172,Z186,Z186⟩,⟨Z1158,Z5150,Z1158,Z1158⟩,⟨(R u108 Z2155 108),(R Z6610 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z7434 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4468,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1348,Z5370,Z1348,Z1348⟩,⟨Z2370,Z6876,Z2370,Z2370⟩,⟨Z3265,Z7673,Z3265,Z3265⟩⟩,⟨⟨Z761,(R Z4741 u8 8),Z761,Z761⟩,⟨Z1513,Z5661,Z1513,Z1513⟩,⟨(R u116 Z2581 116),Z7073,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3570⟩,⟨⟨Z933,Z4997,Z933,Z933⟩,⟨Z1773,(R Z6000 u104 104),Z1773,Z1773⟩,⟨Z2798,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2798,Z2798⟩,Z3817⟩⟩,⟨⟨⟨Z293,Z4252,Z293,Z293⟩,⟨(R u85 Z1190 85),(R Z5189 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2251 108),Z6734,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3074 u52 52),(R (R Z7467 u104 104) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z645,(R Z4540 u56 56),Z645,Z645⟩,⟨(R u91 Z1387 91),Z5417,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R Z6921 u94 94),Z2411,Z2411⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩,⟨⟨Z789,(R Z4812 u8 8),Z789,Z789⟩,⟨(R u27 Z1560 27),Z5723,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2630 116),(R Z7122 u94 94),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3604⟩,⟨⟨Z1001,Z5049,Z1001,Z1001⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6200 u10 10) u74 74),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2855 u103 103),(R (R Z7251 u10 10) u74 74),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28264 ok28264)
