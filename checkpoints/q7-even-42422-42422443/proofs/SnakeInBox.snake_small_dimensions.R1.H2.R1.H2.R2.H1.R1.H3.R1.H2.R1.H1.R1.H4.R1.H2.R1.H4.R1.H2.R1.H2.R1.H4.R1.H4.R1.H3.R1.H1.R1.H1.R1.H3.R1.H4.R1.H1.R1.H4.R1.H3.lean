import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 57349) (lf 57349)) (node (lf 122608365592719) (lf 810731502253277208) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845856923) (lf 1035933474257371200) (lf 16845856923) (lf 16845856923)) (node (lf 134706081112293) (lf 6936714439023520940044) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 221195) (lf 3342675) (lf 221195) (lf 221195)) (node (lf 3154452519) (lf 8412499009715336232988) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 1044933529236733964) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 84672327663636) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525670533) (lf 1135014318682636312) (lf 117108525670533) (lf 117108525670533)) (node (lf 59927477723173) (lf 9298275992726942973982) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 1112510066051481648) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 120957017227296) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 1135024766928781398) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466515) (lf 9150539918246993887276) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 81372987424776) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 127558247841886) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 954846690329395224) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221912093) (lf 1117018059967332448) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777095) (lf 120955675049996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95668115988614) (lf 3539301) (lf 95668115988614) (lf 95668115988614)) (node (lf 26940786647049) (lf 864776896805077020) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 1044933529370951694) (lf 141300197744829) (lf 141300197744829)) (node (lf 13503584176538181550126) (lf 120956211920916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 130303739076749) (lf 8412526037910170271784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 16577511494) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 103365099356196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521223397525) (lf 1144052856904466556) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002857885867424759956) (lf 837765194645454894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510666338460) (lf 96766150443016) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304358756543) (lf 8781713156148537688168) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074117765) (lf 3260721) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 6641539521041959993372) (lf 1335331) (lf 1335331)) (node (lf 103916399599773) (lf 846775145363636232) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274537) (lf 9445795892225754628108) (lf 7047274537) (lf 7047274537))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 101716168319113) (lf 9298185919634883772444) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 846761400327438362) (lf 1630403) (lf 1630403)) (node (lf 17248919785) (lf 96767358402586) (lf 17248919785) (lf 17248919785))) (node (node (lf 88520954912905) (lf 1116999921649516590) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040452239) (lf 1026913080728879144) (lf 16040452239) (lf 16040452239)) (node (lf 8120885333) (lf 15973376110) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315186360) (lf 8707709976285125509168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730837) (lf 6641539518842936737816) (lf 121508719730837) (lf 121508719730837)) (node (lf 2023615) (lf 9298276001523035996206) (lf 2023615) (lf 2023615)) (node (lf 1144036915530088606) (lf 8707754990291166740488) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889394241))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 9150341751067296202780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 1153019920025387016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1925227) (lf 8191147080333092323342) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15772016803) (lf 9150395795362336374814) (lf 15772016803) (lf 15772016803)) (node (lf 745539) (lf 806241101328810020) (lf 745539) (lf 745539)) (node (lf 2007251) (lf 8781650062872800903194) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953460911) (lf 7084360466799689891884) (lf 12953460911) (lf 12953460911)) (node (lf 8120967193) (lf 1071978769118249054) (lf 8120967193) (lf 8120967193)) (node (lf 70926889492573) (lf 129754989428796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915343) (lf 6862963498122637312024) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 9371810782835944980538) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 6051225687487578062860) (lf 15772475619) (lf 15772475619)) (lf 3227907)))) (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 8191210140627843104910) (lf 7822257240352062128152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 9298185939426093072448) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008067021611234) (lf 8707601870102859120652) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1206988891270258698) (lf 3244381) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745435815) (lf 7896017197248293535772) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 720654013691068430) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639725) (lf 6936696429023057936404) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309074) (lf 963877533110681628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685025453) (lf 8412490009113151242280) (lf 12685025453) (lf 12685025453)) (node (lf 14430134419) (lf 12616958003) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 130852622024736) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 138551552344160) (lf 51131384569883) (lf 51131384569883)) (node (lf 93091568025198314593337364) (lf 1135001672419639340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 6051225685288554807304) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 129757942218856) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 873787397950718084) (lf 3391779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10625756967207516225564) (lf 963853889584152600) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 1144050653250650208) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 130851279847436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171593) (lf 3457383) (lf 1171593) (lf 1171593)) (node (lf 57727649128457) (lf 954848889352650780) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 1153019920428040206) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911023) (lf 130851816718356) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61026184060967) (lf 7084387486198430908456) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 16577691740) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 122056797306916) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 6420169582758764707864) (lf 103914386186389) (lf 103914386186389)) (node (lf 516135) (lf 864786792409727022) (lf 516135) (lf 516135)) (node (lf 1826911) (lf 103363220307976) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 11208532131) (lf 7895918118056491204636) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 16577003528) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121032745) (lf 81373390077966) (lf 8121032745) (lf 8121032745))) (node (node (lf 5570256915) (lf 3539315) (lf 5570256915) (lf 5570256915)) (node (lf 6789194545579406164104) (lf 9298275991627431346204) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 806234503990509600) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941681) (lf 8560136011600552755226) (lf 1941681) (lf 1941681))) (node (node (lf 6789122479188201341064) (lf 954870335466537012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 26941189365801) (lf 1144006672785342504) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510272537) (lf 17180917879) (lf 6510272537) (lf 6510272537)) (node (lf 8523833403) (lf 127555160834096) (lf 8523833403) (lf 8523833403))) (node (node (lf 8117414157133615939732) (lf 711652310450946072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361316282518) (lf 9150422829054728552500) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 8560289124092278980616) (lf 8657838175) (lf 8657838175)) (lf 14167680482238152835136))) (node (node (node (lf 2751537159) (lf 3277117) (lf 2751537159) (lf 2751537159)) (node (lf 99517413499043) (lf 6862963500321660567580) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592287) (lf 1112473779751305228) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 108861181181966) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371656237060) (lf 3277185) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 128654538801314) (lf 8412553054010376405022) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 11006828580) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 6493992592248802672672) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 1035935129564659776) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953460909) (lf 7822257251347178405932) (lf 12953460909) (lf 12953460909)) (node (lf 6376104027) (lf 1071986465699643500) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 8781641074365243818044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572064459407374) (lf 9150359763266782461976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711688377) (lf 1026922976333529146) (lf 16711688377) (lf 16711688377)) (node (lf 59930430972003) (lf 8559982881516640485388) (lf 59930430972003) (lf 59930430972003)) (lf 3178761)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 18144022470681) (lf 8486340027006813945880) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 9372062987713613070400) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820260004) (lf 8707655913298387664908) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 15503515811) (lf 7084387479601361141788) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 12013649934) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 8781370836397368541204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 1144021518205829148) (lf 2080579607) (lf 2080579607)) (node (lf 15906218149) (lf 7084333443002902364200) (lf 15906218149) (lf 15906218149)) (node (lf 6241820755) (lf 891816092325429308) (lf 6241820755) (lf 6241820755)) (node (lf 16712114389) (lf 8707854082677108604960) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477261) (lf 1117018065000661092) (lf 33537319477261) (lf 33537319477261)) (node (lf 101716973625493) (lf 9371972904725949218860) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839366271999406669852) (lf 6051252706886319079432) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9335178535360133824700) (lf 140753327095916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910173) (lf 1134990677303361560) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 9372081032898448162936) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266164902) (lf 8191345237617185357836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1319053) (lf 3260781) (lf 1319053) (lf 1319053)) (node (lf 89464347826477860678565896) (lf 9298122869240100470812) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602264933595545776) (lf 9932529684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144045712696983726) (lf 8781713109969049321492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910025) (lf 94564442988588) (lf 1677910025) (lf 1677910025)) (node (lf 61027123585039) (lf 9297996775047603634216) (lf 61027123585039) (lf 61027123585039)) (node (lf 118211661586583) (lf 15570108467) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034793) (lf 140748495257636) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730843) (lf 7822122132363240767512) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515687) (lf 1026916379263762478) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 122054918258696) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841401))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 15235080355) (lf 9297870667660967264284) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472861) (lf 999873890375589896) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712016103) (lf 6051252710184853962766) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123400) (lf 9150341752166807830558) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575395639430) (lf 10738393120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2105521) (lf 127553684439066) (lf 2105521) (lf 2105521))) (node (node (lf 828750302635278472) (lf 1116999922052169780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11215908654132681343016) (lf 9371972902526925963304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 794709) (lf 1153030368271532102) (lf 794709) (lf 794709)) (node (lf 16980598971) (lf 8560280138883256778800) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454295) (lf 9297870665461944008728) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825639449) (lf 9298023803242437673012) (lf 3825639449) (lf 3825639449)) (node (lf 6510321697) (lf 78074720927756) (lf 6510321697) (lf 6510321697)) (lf 17249067257))) (node (node (node (lf 10268778631) (lf 3408193) (lf 10268778631) (lf 10268778631)) (node (lf 125905692598437) (lf 8412490002516081475612) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 9395658764) (lf 8523341883) (lf 8523341883)) (node (lf 1958123) (lf 129751902421006) (lf 1958123) (lf 1958123))) (node (node (lf 117108525670547) (lf 878294296514854936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 1026907583170740254) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1062947929356861476) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8781388857392947822624) (lf 2056371) (lf 2056371))) (node (node (lf 981886983818403986) (lf 963886881576763476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1450153) (lf 7822284272944942678060) (lf 1450153) (lf 1450153)) (node (lf 6376087579) (lf 5460866824533992112136) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180253) (lf 129755660517446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326811) (lf 7822203197156533583896) (lf 122606352326811) (lf 122606352326811)) (node (lf 1531963) (lf 9150611983537613340730) (lf 1531963) (lf 1531963)) (node (lf 64328745918501) (lf 6493974566855176880140) (lf 64328745918501) (lf 64328745918501)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 864774697781821464) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 1026937269984690260) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029808365639) (lf 8560136003903971360780) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9961593105864873598986) (lf 3514795) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8486285992611741450374) (lf 9150422815860589019164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862469153) (lf 999877188910473230) (lf 70922862469153) (lf 70922862469153)) (node (lf 13503584176538450182222) (lf 103364025614356) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 103915728511141) (lf 9297942731852075089960) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785941) (lf 1071960077420576828) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 8781713116566119088160) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 1135033563021803622) (lf 51129237020685) (lf 51129237020685)) (node (lf 134702859460757) (lf 9150395804158429397038) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053766869) (lf 90169080578056) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023726687) (lf 8781650099156684619868) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 9298194924635115274264) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 806229004821676040) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274597) (lf 8707863078881247084556) (lf 7047274597) (lf 7047274597))) (node (node (lf 1450145) (lf 3211631) (lf 1450145) (lf 1450145)) (node (lf 128104447402121) (lf 1134992876326617116) (lf 128104447402121) (lf 128104447402121)) (node (lf 1597507) (lf 1112519959777230868) (lf 1597507) (lf 1597507)) (node (lf 1958121) (lf 8117288053041151606810) (lf 1958121) (lf 1958121))) (node (node (lf 2214797321) (lf 1116999921515298860) (lf 2214797321) (lf 2214797321)) (node (lf 11745419407) (lf 9298023796645367906344) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 15838576691) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284712) (lf 8707863092075386617892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682637) (lf 9150287705672744402968) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466535) (lf 1144009971320225838) (lf 1466535) (lf 1466535)) (node (lf 139652943790294) (lf 140746616209416) (lf 139652943790294) (lf 139652943790294)) (lf 70927023808577))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 7822176177757792567324) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905906333) (lf 1044909888327450632) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241449) (lf 90169483231246) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (node (lf 15772016813) (lf 9150368773764572102686) (lf 15772016813) (lf 15772016813)) (node (lf 860169) (lf 1112516662047604768) (lf 860169) (lf 860169)) (node (lf 111830139851395718072385586) (lf 8707755000186771390490) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859659795) (lf 107214866743354) (lf 50029859659795) (lf 50029859659795)) (node (lf 1369129474381414440) (lf 9372080988917983051816) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 696345) (lf 1071977669606621276) (lf 696345) (lf 696345)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165847) (lf 756688306724732952) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639529) (lf 9150620987438333214772) (lf 8120639529) (lf 8120639529)) (node (lf 6778806307) (lf 81373255860236) (lf 6778806307) (lf 6778806307)) (lf 141304224751809))) (node (node (node (lf 11342651529) (lf 3162443) (lf 11342651529) (lf 11342651529)) (node (lf 8412490009117514285188) (lf 9371720694350722990108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 891811141905858572) (lf 12953575599) (lf 12953575599)) (node (lf 68726792429613) (lf 8707908115977032499214) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525703317) (lf 878304192119652376) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538393350157) (lf 1144001175227203614) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 12013928496) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 8560136014899087638560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 1135023667417153620) (lf 18143888236557) (lf 18143888236557)) (node (lf 417827) (lf 9150449846254446313516) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 5682263782215928414216) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719037) (lf 127558113624156) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031887) (lf 9371729699350954491928) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107355) (lf 954868680561950784) (lf 12685107355) (lf 12685107355)) (node (lf 13134604257418583777316) (lf 8560009903114404757516) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 7010483411371519295630) (lf 8412526029114077249560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 1116998268757999680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 90169349013516) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3227993) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 9297942725255005323292) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 1062947927746248716) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399468076) (lf 8117261028144852451348) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 59926403915789) (lf 7084324435803647606824) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 1044933531652653104) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 122056528871456) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237069845) (lf 125357412614240) (lf 51129237069845) (lf 51129237069845)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 8117233999950018412552) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 129757271130206) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 9150539907251877609496) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311917) (lf 1135032458745249888) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608413863) (lf 122055186694156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171597) (lf 3359079) (lf 1171597) (lf 1171597)) (node (lf 57727649128485) (lf 9150449837458353291292) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744801) (lf 1062947927880466446) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943847) (lf 122055723565076) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 10671546503) (lf 10671546503)) (node (lf 130304812884109) (lf 8486313014205142695976) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154714497172) (lf 14764703795) (lf 134154714497172) (lf 134154714497172)) (node (lf 991351) (lf 8707709969688055742500) (lf 991351) (lf 991351))) (node (node (lf 103914654638235) (lf 5829873772398985314328) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002839869819446395028) (lf 8412553062806469427246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553297944732) (lf 7305703361494888349704) (lf 138553297944732) (lf 138553297944732)) (node (lf 140204578824415) (lf 9445804952201567518828) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 6862900449926877265948) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 9127223304) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121032805) (lf 9445804899425009385484) (lf 8121032805) (lf 8121032805))) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (node (lf 128105521160357) (lf 9371972895929856196636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 16577151002) (lf 1728707) (lf 1728707)) (node (lf 1941737) (lf 8781442897289941483546) (lf 1941737) (lf 1941737))) (node (node (lf 101715631349909) (lf 1135014320159031342) (lf 101715631349909) (lf 101715631349909)) (node (lf 131404458745999) (lf 1035920280117837864) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167513) (lf 16577839214) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 108863462883376) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 6862900447727854010392) (lf 121508719730829) (lf 121508719730829)) (node (lf 1368215) (lf 7084387492795500675124) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 8560280116893024223240) (lf 6510338141) (lf 6510338141)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 9297915703657241051164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 806222408020246540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449976939) (lf 8560081961807954444302) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15772115119) (lf 9297969747952281223198) (lf 15772115119) (lf 15772115119)) (node (lf 876635) (lf 846775147242684452) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 8707908122574102265882) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 963877535526600768) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953460911) (lf 810742497369554988) (lf 12953460911) (lf 12953460911)) (node (lf 991257) (lf 1062977067421630568) (lf 991257) (lf 991257)) (node (lf 70926889492541) (lf 130854501072956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52231030431771) (lf 7084324427007554584600) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622837) (lf 8412670162993851039802) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 6936669403027247153164) (lf 15504007331) (lf 15504007331)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 8191210140627843072142) (lf 7896044216647034552344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026781) (lf 9298194946625347829824) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074085041039229092) (lf 6936768482219049484300) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11342766215) (lf 810733701276532764) (lf 11342766215) (lf 11342766215)) (node (lf 9371810785588751483038) (lf 806234502782550030) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16980484325) (lf 87970862596116) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230218758660702340) (lf 107212853477404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 9150359772062875484200) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 12617932860) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 140748226822176) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 139646433230915) (lf 18143888187405) (lf 18143888187405)) (node (lf 93091568007182266614972436) (lf 1144008871808598060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555767837) (lf 6493947543058389352456) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 130857453863016) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3457315) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225560) (lf 8412679151501408124952) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810909) (lf 1144052852273938528) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266394310) (lf 140746884644876) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1319055) (lf 3539303) (lf 1319055) (lf 1319055)) (node (lf 89464347826477860678582308) (lf 8412670146501176623132) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197728417) (lf 806232304161914900) (lf 141300197728417) (lf 141300197728417)) (node (lf 17114718383) (lf 140747421515796) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 61027123601455) (lf 837761896110571560) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376054855) (lf 14898937907) (lf 6376054855) (lf 6376054855)) (node (lf 2089207) (lf 127554355527716) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 6641530511643681980440) (lf 121506572230805) (lf 121506572230805)) (node (lf 93696104730989123072213014) (lf 8486367060699206123566) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364451359) (lf 8117414143935113560072) (lf 69825364451359) (lf 69825364451359)) (lf 9445881518900173848766))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 1351843) (lf 711654509474201628) (lf 1351843) (lf 1351843)) (node (lf 139101174472885) (lf 891787497708085256) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257893) (lf 8191020979543525720078) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 9372062967922403770396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 126458200121538) (lf 846775146974248992) (lf 126458200121538) (lf 126458200121538)) (node (lf 2105577) (lf 108861986488346) (lf 2105577) (lf 2105577))) (node (node (lf 720660063086346376) (lf 107214464090164) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737416622125) (lf 8486529186987256873000) (lf 35737416622125) (lf 35737416622125)) (node (lf 991319) (lf 17181892736) (lf 991319) (lf 991319)) (node (lf 17114833147) (lf 129754184122416) (lf 17114833147) (lf 17114833147))) (node (node (lf 8117414157133615939724) (lf 8412426949922274918424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 8781650052977196253192) (lf 6510338081) (lf 6510338081)) (lf 141304359002361))) (node (node (node (lf 2751537157) (lf 3309885) (lf 2751537157) (lf 2751537157)) (node (lf 125906229436579) (lf 7084324429206577840156) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523358271) (lf 806232303625043980) (lf 8523358271) (lf 8523358271)) (node (lf 1941739) (lf 120955809267726) (lf 1941739) (lf 1941739))) (node (node (lf 86321931657363) (lf 3309953) (lf 86321931657363) (lf 86321931657363)) (node (lf 128655344124076) (lf 9150422816960100646942) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 16577232932) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 90170691190816) (lf 2023603) (lf 2023603))) (node (node (lf 837756402579759250) (lf 1116999922857476160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953460909) (lf 837764095133827116) (lf 12953460909) (lf 12953460909)) (node (lf 6241869907) (lf 1112519965682810988) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658419772) (lf 120959567364166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615255) (lf 9297933715856727310360) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 1035930175722487866) (lf 12416524441) (lf 12416524441)) (node (lf 59930162520101) (lf 8707556834106585333772) (lf 59930162520101) (lf 59930162520101)) (lf 3227913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 9150422813661565763608) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 9372081002112122585152) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611172) (lf 103363488743436) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9961448981879698046982) (lf 3277151) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745419399) (lf 7822257242551085383708) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 9530433550) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135037413930598572) (lf 90169885884436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080563219) (lf 954870333990141982) (lf 2080563219) (lf 2080563219)) (node (lf 12684992653) (lf 783718700582027304) (lf 12684992653) (lf 12684992653)) (node (lf 51132995624981) (lf 990895284127760444) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114357) (lf 8781641058972081029152) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 1135032463510175844) (lf 51129505521677) (lf 51129505521677)) (node (lf 134702591025317) (lf 6862999539014284247086) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861148) (lf 87970057289736) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872510601273245884) (lf 140753461313646) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 10805829785) (lf 1143997876692320280) (lf 10805829785) (lf 10805829785)) (node (lf 106115557187765) (lf 806221308240166920) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870067985174806694) (lf 8560280119092047478796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1450125) (lf 3309933) (lf 1450125) (lf 1450125)) (node (lf 97318121824421) (lf 1026906483659112476) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 12013699092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040960233) (lf 9445804903823055896596) (lf 16040960233) (lf 16040960233))) (node (node (lf 18143619751945) (lf 107213927219244) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702695) (lf 864783493874843688) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 15570722920) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950943288) (lf 8191345250811324891172) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638229) (lf 7895909108658213191704) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515671) (lf 1035923578652721198) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 127552476479496) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841377))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 1859747) (lf 6346436651858344083484) (lf 1859747) (lf 1859747)) (node (lf 103915996946589) (lf 999873892053663752) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638257833) (lf 6936696425724523053070) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 8560118009301034107016) (lf 7084324430306089467934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 860231) (lf 16577200160) (lf 860231) (lf 860231)) (node (lf 1153052362330144944) (lf 129752707727386) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 828750302635262088) (lf 1135014320561684532) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1369121227842879528) (lf 9150620980841263448104) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120967253) (lf 1044956071842349148) (lf 8120967253) (lf 8120967253)) (node (lf 17114816747) (lf 8707854091473201627184) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022454287) (lf 6641584554839210524696) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639541) (lf 9371810779537410097204) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313249) (lf 5682263784414951669772) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537))) (node (node (node (lf 11342520455) (lf 3440961) (lf 11342520455) (lf 11342520455)) (node (lf 125906229436549) (lf 8486276978811053899804) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 12013633548) (lf 4228243487) (lf 4228243487)) (node (lf 1925347) (lf 130851414065166) (lf 1925347) (lf 1925347))) (node (node (lf 117110136283283) (lf 878296495538143256) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538393350181) (lf 1035914782559698974) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 1071955128611618852) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 96767761055776) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621714) (lf 116561319559252) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581233) (lf 864785692898099244) (lf 1581233) (lf 1581233)) (node (lf 14967087323) (lf 76974940848136) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 130855172161606) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365609119) (lf 783709904489005080) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104751533025091634) (lf 9298185936127558189114) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 13134604257418583777378) (lf 6936696424625011425292) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 9298023787849274884120) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 1117009263874277460) (lf 35738221977645) (lf 35738221977645)) (node (lf 108203214782563847118798886) (lf 8707709956493916209164) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10671480967) (lf 3375461) (lf 10671480967) (lf 10671480967)) (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 999897533097164814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13503584176538450182190) (lf 8117414150532183326740) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 103915728511117) (lf 9371729708147047514152) (lf 103915728511117) (lf 103915728511117)) (node (lf 134705007206549) (lf 13288128563) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 6936768495413189017636) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569877) (lf 1144040762276560998) (lf 51131384569877) (lf 51131384569877)) (node (lf 134702322458773) (lf 9297969756748374245422) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733455517) (lf 8191093033839028895752) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634747966) (lf 8781713149551467921500) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 12953329821) (lf 9298275989428408090648) (lf 12953329821) (lf 12953329821)) (node (lf 103916399665325) (lf 738665109102297096) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273498665) (lf 8781650055176219508748) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 792721504878035080) (lf 3285391) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 101716705222821) (lf 1144000075715575836) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 806232304564568090) (lf 581699) (lf 581699)) (node (lf 16040927409) (lf 8560009910810986151962) (lf 16040927409) (lf 16040927409))) (node (node (lf 88520954929301) (lf 1135014320024813612) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452263) (lf 9371810772940340330536) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 15839158380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 8781650068370359042084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719763613) (lf 9297861658262689251352) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466519) (lf 8486529190285791756334) (lf 1466519) (lf 1466519)) (node (lf 122610177982622) (lf 8117459179931387346952) (lf 122610177982622) (lf 122610177982622)) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 55528357437477) (lf 756690505747988508) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084401006900703232156) (lf 1112516660436992008) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835899561) (lf 8191093037137563779086) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550774947) (lf 6862999530218191224862) (lf 12550774947) (lf 12550774947)) (node (lf 745551) (lf 1062947929088426016) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 8560280126788628873242) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1116999922454822970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11879702701) (lf 783720899605282860) (lf 11879702701) (lf 11879702701)) (node (lf 8120868889) (lf 1112519964609069148) (lf 8120868889) (lf 8120868889)) (node (lf 9372081034554964132026) (lf 120958896275516) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636831121423) (lf 8412471985918548705304) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639513) (lf 864793389479493690) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 8117234002149041668108) (lf 15504023779) (lf 15504023779)) (lf 17249050817))) (node (node (node (lf 756688309476966532) (lf 3195211) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526037914533249156) (lf 6862972507520915324956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 990890333708189708) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399517284) (lf 9445777878926756741134) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 99516071190661) (lf 99516071190661)) (node (lf 59927477755949) (lf 9150611968144450551838) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167571) (lf 11812134960) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8707709967489032486944) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 1144030866671910996) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 6051198663690790535176) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 129757136912476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 6862999526919656341528) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845873339) (lf 9150539929242110165056) (lf 16845873339) (lf 16845873339)) (node (lf 130307766132963) (lf 8707583855704349605900) (lf 130307766132963) (lf 130307766132963)) (lf 3211535))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 548869) (lf 548869)) (node (lf 8191075032088930599054) (lf 8486313005409049673752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 1135012667535917120) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 7305649320498383061004) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1206980094170578948) (lf 3178845) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6912598055) (lf 6862999529118679597084) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 1071955127001006092) (lf 12819226783) (lf 12819226783)) (node (lf 16980484331) (lf 8191048004439824875540) (lf 16980484331) (lf 16980484331))) (node (node (lf 6641530511650192507012) (lf 878307490923020316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 59927477723149) (lf 7822194198753371848744) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 1062947930162167856) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 127554087092256) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 126456924258400) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661720085) (lf 1026915279752134700) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 8191020976244990836744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 130856782774366) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3293473) (lf 1597587) (lf 1597587)) (node (lf 10625612834976808796184) (lf 9298113859841822457880) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 1117019159478976608) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143526599) (lf 127552744914956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805698697) (lf 3408231) (lf 10805698697) (lf 10805698697)) (node (lf 31338833158153) (lf 9298023790048298139676) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171361) (lf 1112518859862933518) (lf 106115557171361) (lf 106115557171361)) (node (lf 17114718443) (lf 127553281785876) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 8707709976289488437388) (lf 9150395800859894513704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 14765416540) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 108862657576996) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682651) (lf 6198808653873847435288) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002857884217955877012) (lf 9150422825756193669166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135028616763703452) (lf 8191147077034557440008) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445881521099734106334))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (node (lf 6644080675) (lf 7084261378811794538524) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021021) (lf 12013600776) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738601) (lf 5682263785514463297550) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 128104447385737) (lf 9150620974244193681436) (lf 128104447385737) (lf 128104447385737)) (node (lf 1859779) (lf 1044933530176258074) (lf 1859779) (lf 1859779)) (node (lf 15906709681) (lf 103364428267546) (lf 15906709681) (lf 15906709681))) (node (node (lf 101715094446217) (lf 1144021519413788718) (lf 101715094446217) (lf 101715094446217)) (node (lf 8781505959783715618958) (lf 1116985074618466344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794711) (lf 17180917811) (lf 794711) (lf 794711)) (node (lf 8523849851) (lf 120958090969136) (lf 8523849851) (lf 8523849851))) (node (node (lf 6936696433977169445004) (lf 7084261376612771282968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2023591) (lf 7822257255745224917044) (lf 2023591) (lf 2023591)) (node (lf 70925010329693) (lf 8781641045777941495816) (lf 70925010329693) (lf 70925010329693)) (lf 14167680482238421467200))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552483) (lf 6420241642551826022428) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 806225706555179020) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 8707655914397899292686) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 15772115107) (lf 7822257243650597011486) (lf 15772115107) (lf 15772115107)) (node (lf 12175328519692063621130) (lf 11006271524) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056439) (lf 8781713113267584204826) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 107215269396544) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450159) (lf 9297969755648862617644) (lf 1450159) (lf 1450159)) (node (lf 12691900407449786155032) (lf 1071984266676387944) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 70926889361469) (lf 140750105870396) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86441664369572614550798358) (lf 7822194189957278826520) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 8486457139288823463994) (lf 12953526441) (lf 12953526441)) (node (lf 8634112179769926238370) (lf 84671790792716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 8191210140077751713934) (lf 837753100017549336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 9371981922920320254016) (lf 68723839311931) (lf 68723839311931)) (node (lf 1062977070778040484) (lf 96766418878476) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11611119757) (lf 3293533) (lf 11611119757) (lf 11611119757)) (node (lf 15503532199) (lf 8486313007608072929308) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 846775145766289422) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 8117288049742616723476) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 1116999920441557020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 9371720700947792756776) (lf 12684992677) (lf 12684992677)) (node (lf 8043744303020015894674) (lf 12617441340) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 8191345248612301635616) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477269) (lf 139651063988320) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916265447589) (lf 8486529189186280128556) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 84671522357256) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 140753058660456) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3522851) (lf 872488965) (lf 872488965)) (node (lf 10625756967207516209176) (lf 9150548914451132366872) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 9150621013826612281444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266394278) (lf 8707754992490189996044) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1450127) (lf 3178861) (lf 1450127) (lf 1450127)) (node (lf 89464347790445215167578120) (lf 9298113862040845713436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197695649) (lf 806234503185203220) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411994799) (lf 8781641052375011262484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 878300894926897196) (lf 13745439023113) (lf 13745439023113)) (node (lf 61026184060943) (lf 8412553059507934543912) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 14899634270) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 129753378816036) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 6862891440528599253016) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515699) (lf 9298023799943902789678) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 108860778528776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (node (lf 15235063971) (lf 8412426952121298173980) (lf 15235063971) (lf 15235063971)) (node (lf 106115557073053) (lf 891787500996575240) (lf 106115557073053) (lf 106115557073053)) (node (lf 136904835916005) (lf 84671925010446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 9372080982320913285148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117661100425350) (lf 10737836064) (lf 117661100425350) (lf 117661100425350)) (node (lf 17248886961) (lf 120956614574106) (lf 17248886961) (lf 17248886961))) (node (node (lf 828750302635278484) (lf 1026927929504596020) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737416622121) (lf 9150611973642008690728) (lf 35737416622121) (lf 35737416622121)) (node (lf 712729) (lf 1044943977214443590) (lf 712729) (lf 712729)) (node (lf 16980599019) (lf 130853695766576) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 8486213926217247342616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362543157) (lf 864790090944610356) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 8707908112678497615880) (lf 70925010329633) (lf 70925010329633)) (lf 17249067261))) (node (node (node (lf 2751668233) (lf 3350935) (lf 2751668233) (lf 2751668233)) (node (lf 99517413531813) (lf 7822194192156302082076) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 806234502648332300) (lf 4228341807) (lf 4228341807)) (node (lf 16040943843) (lf 122055320911886) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 128655344107682) (lf 864777996316704798) (lf 128655344107682) (lf 128655344107682)) (node (lf 15705260226) (lf 990890335318802468) (lf 15705260226) (lf 15705260226)) (node (lf 2056419) (lf 7305649331493499338784) (lf 2056419) (lf 2056419))) (node (node (lf 981871590655615122) (lf 1135014321366990912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1450157) (lf 9150422824656682041388) (lf 1450157) (lf 1450157)) (node (lf 8255152219) (lf 1153051258992459884) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658288700) (lf 122059079008326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357615247) (lf 6862972505321892069400) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 1116994970223116346) (lf 16711622825) (lf 16711622825)) (node (lf 64328745951333) (lf 8781343810401557757964) (lf 64328745951333) (lf 64328745951333)) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 9297996766251510611992) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 963886874932985940) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 7305757406889440149516) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503581351) (lf 837755299040804892) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 16577052686) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 8117306064141126238228) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 107212987695134) (lf 5838725143) (lf 5838725143)) (node (lf 15906349229) (lf 8412499016312405999656) (lf 15906349229) (lf 15906349229)) (node (lf 7852499029) (lf 1112510066856788028) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 8707863089876363362336) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 1144039662764933220) (lf 51131384602653) (lf 51131384602653)) (node (lf 103915996881045) (lf 7084360467899201519662) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492372788973043740) (lf 6493992579054663139336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089087) (lf 8781641079862801956934) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3375401) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910169) (lf 8486529178191163850776) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187757) (lf 806222407751811080) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908841) (lf 8707854071681992327180) (lf 1908841) (lf 1908841))) (node (node (lf 1319049) (lf 3342701) (lf 1319049) (lf 1319049)) (node (lf 92919941079177) (lf 1035913683048071196) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933327044768) (lf 9933086740) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1958125) (lf 6936696432321592819738) (lf 1958125) (lf 1958125))) (node (node (lf 2214797333) (lf 1026927928967725100) (lf 2214797333) (lf 2214797333)) (node (lf 12819243183) (lf 8412580081105698816040) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951430) (lf 15570231400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 8707854084876131860516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682645) (lf 702645111196188696) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023609) (lf 1116988373153349678) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 129751499767816) (lf 140202699612319) (lf 140202699612319)) (lf 70927023841345))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 1044909887320383496) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835915945) (lf 87970459942926) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745468579) (lf 774706003769131038) (lf 11745468579) (lf 11745468579)) (node (lf 581641) (lf 990890335050367008) (lf 581641) (lf 581641)) (node (lf 958563) (lf 130852219371546) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 1369129474381430828) (lf 9298275998224501112872) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510256153) (lf 1112516666074136668) (lf 6510256153) (lf 6510256153)) (node (lf 17114816731) (lf 8781641067768174051376) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165851) (lf 6862945483724127797272) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543145) (lf 1135006070466150452) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 5903624713299868942348) (lf 8657838113) (lf 8657838113)) (lf 17249067201))) (node (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 6641602578041397330052) (lf 9150359765465805717532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 9396215820) (lf 8523341855) (lf 8523341855)) (node (lf 2056427) (lf 140747018862606) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657349) (lf 878297595049787416) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941055082509) (lf 1116979577060327454) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1153019921904435236) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 103364830920736) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1035944475614822484) (lf 1286173) (lf 1286173)) (node (lf 434227) (lf 8412580083304722071596) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 78074452492296) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 140750776959046) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87421577519247) (lf 9150368770466037219352) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 9150620990736868098106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134568226422340206628) (lf 87970325725196) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 9371810764144247308312) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 9298185950421209350228) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214755541699262988326) (lf 8781496932788888633356) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11745222791) (lf 3391845) (lf 11745222791) (lf 11745222791)) (node (lf 22542605918217) (lf 7822284264148849655836) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241696) (lf 999877190588547086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13503516619794991923246) (lf 8781496937186935144468) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429659287) (lf 954870334661230632) (lf 14429659287) (lf 14429659287)) (node (lf 103915460010125) (lf 6862999535715749363752) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 13289021510) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 6936804533563976614036) (lf 7084387489496965791790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103053717661) (lf 8707601867903835865096) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 8781713150650979549278) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 12953329817) (lf 9372062965723380514840) (lf 12953329817) (lf 12953329817)) (node (lf 103916399665309) (lf 806234502379896840) (lf 103916399665309) (lf 103916399665309)) (node (lf 8121032807) (lf 9445732841830971326476) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 97318121808009) (lf 8486529180390187106332) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 806234503587856410) (lf 680003) (lf 680003)) (node (lf 2105583) (lf 8707583863400931000346) (lf 2105583) (lf 2105583))) (node (node (lf 84122774184073) (lf 1144021519279570988) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226767) (lf 954855486422417448) (lf 12819226767) (lf 12819226767)) (node (lf 6510272597) (lf 15838666860) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 8781713118765142343716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386137229) (lf 6198817661073102192664) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564839) (lf 9150620984139798331438) (lf 1564839) (lf 1564839)) (node (lf 139652943790238) (lf 8191246156226359771144) (lf 139652943790238) (lf 139652943790238)) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 55528894308389) (lf 8412471988117571960860) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697964) (lf 1062947927477813256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712016041) (lf 8707601871202370748430) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 15772000419) (lf 810734800788160542) (lf 15772000419) (lf 15772000419)) (node (lf 876623) (lf 1112518861070893088) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 8707854079378573721626) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751783081) (lf 8412499018511429255212) (lf 106114751783081) (lf 106114751783081)) (node (lf 991329) (lf 1044957171353976926) (lf 991329) (lf 991329)) (node (lf 2072701) (lf 122058407919676) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165839) (lf 8486258962213521129496) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526453) (lf 9150449853951027707962) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 8781316788803793485836) (lf 15772459235) (lf 15772459235)) (lf 17249018049))) (node (node (node (lf 106507) (lf 3293515) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 7822203199355556839452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1112510063635562508) (lf 17114341567) (lf 17114341567)) (node (lf 1639370194860933164) (lf 5903651739295679725588) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 117108257235077) (lf 117108257235077)) (node (lf 59926672416781) (lf 9150620975343705309214) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 16577331248) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 8781496943784004911136) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 117660831187030) (lf 51129505521691) (lf 51129505521691)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 6493920521460625080328) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 130856648556636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592731) (lf 7822230218754297856024) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393243) (lf 963875879816708160) (lf 138001394393243) (lf 138001394393243)) (node (lf 128108474425509) (lf 8781370831999322030092) (lf 128108474425509) (lf 128108474425509)) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 9150395792063801491480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 1144019866924875840) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081079461) (lf 8117306059743079727116) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1206988890263601156) (lf 3195229) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766243) (lf 7084360458003596869660) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 1153019920293822476) (lf 17114325167) (lf 17114325167)) (node (lf 139104127639781) (lf 8781343814799604269076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686309) (lf 774711501327269928) (lf 11879686309) (lf 11879686309)) (node (lf 14698602707) (lf 1071955129416925232) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 129753110380576) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 136352529055840) (lf 51129237069837) (lf 51129237069837)) (node (lf 93091568025198314593337380) (lf 1116987273641721900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 8781316786604770230280) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 140752387571806) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 10625756950164884652056) (lf 9371900836136794882072) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33538661785629) (lf 1135043453861691488) (lf 33538661785629) (lf 33538661785629)) (node (lf 127008828350631) (lf 129751768203276) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879440521) (lf 3424615) (lf 11879440521) (lf 11879440521)) (node (lf 31339370061833) (lf 9371810766343270563868) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557105825) (lf 1071955127135223822) (lf 106115557105825) (lf 106115557105825)) (node (lf 17114718439) (lf 129752305074196) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 1433647) (lf 9297969753449839362088) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 14764925020) (lf 134155184283796) (lf 134155184283796)) (node (lf 974951) (lf 120957285662756) (lf 974951) (lf 974951))) (node (node (lf 86322065875085) (lf 6346382606463792283672) (lf 86322065875085) (lf 86322065875085)) (node (lf 466983) (lf 9297996778346138517550) (lf 466983) (lf 466983)) (node (lf 138553297895580) (lf 8707655911099364409352) (lf 138553297895580) (lf 138553297895580)) (lf 9445881521099734106302))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 10699552943005363372067) (lf 7822131141761518780444) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557138605) (lf 9127780360) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258153) (lf 5903624714399380570126) (lf 7047258153) (lf 7047258153))) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160329) (lf 9298194926834138529820) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821735768159698950) (lf 1062947928685772826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105581) (lf 8117414153830718210074) (lf 2105581) (lf 2105581))) (node (node (lf 101715631349897) (lf 878307492533633076) (lf 101715631349897) (lf 101715631349897)) (node (lf 1450033) (lf 1134999473396383784) (lf 1450033) (lf 1450033)) (node (lf 8120967255) (lf 17181335680) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 122057602613296) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 7822131139562495524888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2023575) (lf 837768493180338228) (lf 2023575) (lf 2023575)) (node (lf 53332690051105) (lf 9445723832432693313544) (lf 53332690051105) (lf 53332690051105)) (lf 14167680482238421270592))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 6641602571436743295004) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 806229005090111500) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 103363622961166) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102266259734690) (lf 837756398552432670) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 12013830180) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 9445804907121590779930) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 1026927930309902400) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879686313) (lf 7084387488397454164012) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1153049059969204328) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8707854098070271393852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550765582) (lf 774702705234247704) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526425) (lf 9150548933142830039098) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 8117261023746805940236) (lf 1876069) (lf 1876069)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 8412553050711841521688) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 9298276011418640646208) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099005867797004452) (lf 7305703363693911605260) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 94568470126724) (lf 3342685) (lf 94568470126724) (lf 94568470126724)) (node (lf 11745419427) (lf 9297969746852769595420) (lf 11745419427) (lf 11745419427)) (node (lf 35738356162593) (lf 9529876494) (lf 35738356162593) (lf 35738356162593)) (node (lf 16980484269) (lf 8707583860102396117012) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11611185293) (lf 6641611585233067819048) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 16577429564) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8560280130087163756576) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 1035953271707844708) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 8781343808202534502408) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 130857722298476) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 10805829789) (lf 1116976278525444120) (lf 10805829789) (lf 10805829789)) (node (lf 95509714830349899919622172) (lf 9298276032309361573990) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076843046387410583718) (lf 8781541968785162420236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155209) (lf 3195245) (lf 1155209) (lf 1155209)) (node (lf 89464347826474012186542088) (lf 963856088607408156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7121298999747529801888) (lf 846775146168942612) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773485231) (lf 8781650059574266019860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619768329) (lf 878307491996762156) (lf 18143619768329) (lf 18143619768329)) (node (lf 61026049777679) (lf 9150422822457658785832) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 14899142750) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 130852890460196) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 7084252369413516525592) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 954858784957300782) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 120955406614536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2105473))) (node (node (node (lf 1543626759) (lf 3506485) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 9150296715071022415900) (lf 1368227) (lf 1368227)) (node (lf 139101174472877) (lf 990890333439754248) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608659625) (lf 8191048001141289992206) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 8560118005452542083208) (lf 756691605259616286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126457193447558) (lf 12013797408) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908913) (lf 122056126218266) (lf 1908913) (lf 1908913))) (node (node (lf 828746454143238280) (lf 1035935128759353396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737416605737) (lf 9298185926231953539112) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885273) (lf 1062958375723958342) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 140749300564016) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 9150296712871999160344) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 9150449850652492824628) (lf 3825639465) (lf 3825639465)) (node (lf 8657838173) (lf 8781713103371979554824) (lf 8657838173) (lf 8657838173)) (lf 141304359002305))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119098552453) (lf 774704904257503260) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341791) (lf 846775145632071692) (lf 4228341791) (lf 4228341791)) (node (lf 16846282987) (lf 127552879132686) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 117108257235091) (lf 117108257235091)) (node (lf 128655344124066) (lf 9150449838557864919070) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 1112510065246175268) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8707601881097975398432) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952629915) (lf 1144021520621748288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953460905) (lf 9297996777246626889772) (lf 12953460905) (lf 12953460905)) (node (lf 6241869851) (lf 1153052358504087662) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672121417788) (lf 127556637229126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014166282395) (lf 7084333434206809341976) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 1135009369001033786) (lf 16711622809) (lf 16711622809)) (node (lf 59930430971941) (lf 6051252709085342334988) (lf 59930430971941) (lf 59930430971941)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 7822284261949826400280) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 9150548947436481200212) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029942616135) (lf 8117414146134136815628) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9961593105863866925062) (lf 3342687) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15503515783) (lf 8412553052910864777244) (lf 15503515783) (lf 15503515783)) (node (lf 35737953509409) (lf 891811142040076302) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438291503) (lf 96766955749396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 878296496611885096) (lf 10268893331) (lf 10268893331)) (node (lf 15906218125) (lf 9150368779262130241576) (lf 15906218125) (lf 15906218125)) (node (lf 6241820693) (lf 1044938479656304700) (lf 6241820693) (lf 6241820693)) (node (lf 16980549845) (lf 8781695102167609573408) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 1117019164512288870) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702859460773) (lf 8486313017503677579310) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 6936714436824497684488) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023825007) (lf 8707908146763358076998) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 12953329823) (lf 9150620972045170425880) (lf 12953329823) (lf 12953329823)) (node (lf 106115557187741) (lf 806225706286743560) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 8781641047976964751372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450121) (lf 3162479) (lf 1450121) (lf 1450121)) (node (lf 128104447402149) (lf 1116978477548699676) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602263833815416992) (lf 1044933529773604884) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248936169) (lf 87971265249306) (lf 17248936169) (lf 17248936169))) (node (node (lf 1677893641) (lf 1035935128222482476) (lf 1677893641) (lf 1677893641)) (node (lf 16040468655) (lf 9150449844055423057960) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 16577790056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 8781641061171104284708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 8486204919017992585240) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 1135002771931267118) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 130851011411976) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808609))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 55528088969251) (lf 7084306414808068325404) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971869) (lf 1044933528968298504) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712016101) (lf 8191075022739054264334) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 12550791341) (lf 783713203023888414) (lf 12550791341) (lf 12550791341)) (node (lf 7047012361) (lf 1044933530578911264) (lf 7047012361) (lf 7047012361)) (node (lf 1007715) (lf 140747824168986) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 878307492936286266) (lf 32437673631771) (lf 32437673631771)) (node (lf 1369129474381430824) (lf 9372062974519473537064) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 991317) (lf 1112518865097424988) (lf 991317) (lf 991317)) (node (lf 17114816699) (lf 8781650074967428808752) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022421519) (lf 7822176175558769311768) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543129) (lf 9298185932829023305780) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 6936642381429482881036) (lf 6913040483) (lf 6913040483)) (lf 17249050873))) (node (node (node (lf 11342520453) (lf 3162439) (lf 11342520453) (lf 11342520453)) (node (lf 8412526040113757855906) (lf 9297933718055750565916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 16577036300) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 8560280120191559106574) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 878300893584719896) (lf 99516339658901) (lf 99516339658901)) (node (lf 59926672416805) (lf 1134993975838244894) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 11811577904) (lf 6375989263) (lf 6375989263)) (node (lf 1728691) (lf 8117414157129253093408) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1117009268907638868) (lf 18143888236565) (lf 18143888236565)) (node (lf 483379) (lf 8486367059599694495788) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 8190993954647226564616) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 122060555403356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076311) (lf 9297942723055982067736) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819341499) (lf 9298276008120105762874) (lf 12819341499) (lf 12819341499)) (node (lf 13134604255219359170596) (lf 8117288045344570212364) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 7896161310237346398232) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 1117010363385905238) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608643271) (lf 108861046964236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11745353871) (lf 3457381) (lf 11745353871) (lf 11745353871)) (node (lf 26940786663433) (lf 7896071240443822080028) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 1112511163281424398) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503584176538449985582) (lf 108861583835156) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546515) (lf 107213658783784) (lf 10671546515) (lf 10671546515)) (node (lf 130304812884133) (lf 7084360464600666636328) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960574963860) (lf 13288529990) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443416757) (lf 8707655926492527198244) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736280084) (lf 1144050657881211000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9002857885867424759972) (lf 7822257252446690033710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553297944788) (lf 9445471630853560107016) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304358887647) (lf 9445804944504986124382) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 864779649745649816) (lf 9372080980121890029592) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021045) (lf 738665113665699848) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 8781713105571002810380) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 9150611967044938924060) (lf 128104984289445) (lf 128104984289445)) (node (lf 811075) (lf 846775146571595802) (lf 811075) (lf 811075)) (node (lf 1958065) (lf 90170288537626) (lf 1958065) (lf 1958065))) (node (node (lf 88520954929289) (lf 878307492130979886) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 9298113868637915480104) (lf 16040583343) (lf 16040583343)) (node (lf 712789) (lf 16577822828) (lf 712789) (lf 712789)) (node (lf 1121531563521933496) (lf 103365904662576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 6346391613663047041048) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564823) (lf 9298194936729743179822) (lf 1564823) (lf 1564823)) (node (lf 139652943757470) (lf 8560181037701221892104) (lf 139652943757470) (lf 139652943757470)) (lf 70926889590849))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 55528894341157) (lf 8486258964412544385052) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697948) (lf 1071955126732570632) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1117020816129425576) (lf 96766553096206) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 15772115117) (lf 8412526032412612132894) (lf 15772115117) (lf 15772115117)) (node (lf 647179) (lf 1153019921635999776) (lf 647179) (lf 647179)) (node (lf 2007267) (lf 8781641055673546145818) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 1144021520219095098) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11879702697) (lf 6862999537914772619308) (lf 11879702697) (lf 11879702697)) (node (lf 794649) (lf 1062971569863491678) (lf 794649) (lf 794649)) (node (lf 68727732019293) (lf 127555966140476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030448159) (lf 9150341748868272947224) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622761) (lf 9298023806540972556346) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 5903651734897633214476) (lf 15369789603) (lf 15369789603)) (lf 3162371))) (node (node (node (lf 122891) (lf 3342667) (lf 122891) (lf 122891)) (node (lf 8412526040113757855876) (lf 783712103512260636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 999897532962947084) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399517228) (lf 6936669407425293664276) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 117110136316053) (lf 107212585041944) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538124849165) (lf 9298194927933650157598) (lf 33538124849165) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 891811144321777712) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 108862389141536) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 1117010368419266646) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466531) (lf 954857685445673004) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 6936642379230459625480) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 140752253354076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 7896017195049270280216) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325083) (lf 9150548936441364922432) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681061) (lf 6493992581253686394892) (lf 130307497681061) (lf 130307497681061)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p31938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a633a86f8a24f0c3c892c24b05d9229e46788a6a24719c4175484590da2112890c5010df1231646286d8a23f00740b950f1803e09e2864c3410ce243c240ec899103922be45788d52191137e26f8088a23b146488dd0fb0df144662f3867ca22f08942af8228a22b1754114511382f244460ea85cb221f04e4113510d826a00bc071510b804213b2856c1fb2159201e46a8806a2133ebc1f39107877e12ba882c7f3104608b2881c13501c544062dc872f024a14e287fc0e71013232c40450fd849609ea87dc4c50ce613b287cc6750ce61be287bc13320ae0894407c80f11a6207a87ac5730b45209e4368826a0a31cbc828466d8cde19b437c50f3892208a2878c2ef003e0282877c1cf014143b601284eca1d715fc0b750e984a60bba873c3f105d5433602090cca1cb131437c50e38ae64302870c12b00dd437e1879008a1bb092c17350db8b9604e4116506d849609d2598c51b20d92c9e5988407164d17162e28592a0af137c26d9056a1b312341aa50d7802e05c2702c2a11c094356020824b217d434e2bf817290d322ec43450d185f60be471647f790da1fda867c38302560412866c30f011d432e09c8224904722ec41150c9907a0d52863c67121270bbc84982eaa18b235444350c38ce20bbc01384eca18319c427650bf861e09d285ec5730b7942ee1a090b98ce2402285bc7170f1542d60ca8592a16703343c950b1805a4292857c67105dd42b606690ab8afe05b2854c06d0459429e0168086a14b137484445c18e5e1cac2e050a38e5e1cac2dc50a18402121c050509f849600a284ec3b90dea18b284dc2c100f542661c6827aa12f0fe40b7509582f241f40609054902b22ec40a509384960c92848c24b05dd423e02c84cea11b0a8c7f1508b861a092c13c5089a10a021a446c769060a067433f8fb7011112b6459888c8947128c25683c8a10f0e041bf8028a10b3edc33f5083854209827f0c02d05523f82840c621099d210e44a8842a0ff0b1c0a2807aa0fb01f4019818b010941ee141826ea0f300cc0458fb70cf922ce44a88b2a0ef0fac0a8507589d616ea839c6a509d941c60908536a03b1cac241901c8f531cac3d4506f888641b63a8878a8ff31fe446987e890ff21fc272506b88fa12c23f5c8cb0fd51d063948740a0d323544574fcf8e523f3a833c3ef1f9d419632e905ea0c711f43ea84b487eb0ddc1fa506187660ebc10148e190de237e47088dea043408424d505f8e520fb439d505d8ae207840ae505b877e12d282cc23b0965415e060815ca0ab0574829cfbb0fd941462808538a09f0f0c101484b919e212a826c0dd0711217e470885ea097061c74050498cb24092823c28d0c5d41167458dd902f23a02424c1791d0d1f8e3f188490711406e39483ed20353fd6394865b0e750f6e1bb846f02ae1c8c1ed81111fe9410e38a868b0f11410623d84b4a07f1ca41f6870d0cba1cea817c715205d40f632c827ca0770f9423e836f09613f1e155883587563f1c41a4ff583ca0eac7fa881a90a3066c6f347e58fca21421c4c375071140e6395874b0f4940de0c18eb6906f230441b503581be162c0ab8e82a0671c543c643a586f60e92818c74b0f1540be345878a919b1cac23e87a68413407c4664205840a0efc104502d8306377a815c22720531fbc813c8d51041409638a868b0c123c3e37687889cff39fc0c38e9a9db71c643c64e339db638cc0bc8f0e9153230445450238e521c3c81183b10e75230e394871307c61cea3f3c7e711861b62811c5db0c5d4086438901f91b6212280ec7570f51214e3f388530755228e47088a2a0371c3439d4e7d832639f280cc71d0745405e0c381791d1940561be872b0eae1be21cfc37b073d0e8e1bd83a2a0273d2c3b08f44a02311b4807c74707e70ddc1f9500d8e961e9a805c66b2013092c174500793d2154c4f2480b9176202a801c5010a451e4e2bc816c873b0dec1ce478f8f261b743c74fed8e5e047428085368c271ca43878fec8c1b1ca480145e387563f1c43744b78e5a0a442f1862c82a7183436f86128297054c1d9814a896712dc1d784b2a00b2cec59987b7166d400e1f687110e7d40060f88fff819a05b27fec71b0c113fee1f582d09ff30ef42584ff787d21d027fac8cf10ad133e26084ce9fe71ca41f687408a4f1cbc35284ed0a0e16c43aa8537077e1ea228fc51f0dc2149a7f8c11d02a10b4e1468630859b0b341d882d29fdb0fb439f4a239fda288c516853d145d3fbe1f787409fdb3fac514854114413fae2a38553143d3fa614a85db0c593f9e38787389fcb04942db84890a6e1bbc3d44fe3806a0bd47f0c0871fbf0d4c7eec7ef11aa20f27edc7f3111722ec4454fd98cd613b27ebc2530df120ce44a88329fab15ec37c4fd3865a025a7e8c57f09d920c601a8831010f01f40434fcf8e1a1cf204bc07f012d3f361f384b49f97236c462487791a621da7e4c3ab108e3f1e47088529f8b009c00f8621099d3f0e09982269f83014404b4fbf8fda3ef646987f8827f04fc1e44fbb91a6203a7dcc81111aa1fea7dbc8b3112a1fd2418c2630fe2232c4184fb58b121c143b64fb381d603d40144fb189061d5c2014faf87ce08f40a84fad852a18ca7d5c28d0c593ea604683249f4f0f341ba825f08360e1a7d2c11d0a6d09be2eb861a84cb13a4132826f0051) (ReplayFast.packedGroup 6 0x7fc10083c8a407142429c41478b8e051a900c34d160d47fe0d591fd819a05c28fdc5730b3d43be19390ef044947e6067852d0a1909ae1358028a3ef219c36c51f5875e081a8f9c1d523e315c40ae515780b601741e441f983f2455a8f7c66109d9203e2b781d302ba203c11351838ade074c8c1815ca3db007c13d51038a2e440a8f5c1dd0b9647a68ef91e7844e479641187fea3c7018c1e451df89ee477a82bc1d320ae02528f0c0c101c5477e0ee8094a3bb014427991db83a605e48ecc0951f7e02128b3c24b22cd475e1f08150a3ab19c47e851d385d20bb4144847f068947461908041011d473e18b808ea39b0214405c80b0fe5472e17a8086a3931a2c32f51c784a617928d5c713235547160f088baa3870f9416551c189ee078404c4267819a04141338028a37f041438f8106a37b19a433386f8a377041408391b98e3e0e7a8dbc0c102fe22628dad1550df219a427651b3877e40328d8c34105dd46be27b9016a35b45cc3fcc7f900dd468e27b91a2a3570f8c39e5163804609e2087d163074104260878017021146a61888278a34f15dc2bc9134861719ac18582e8a34b160437c51518682196a3b8c7810ee245548a886f8a347078404a51a18fde022a8cfc7fb0fde02228cec3df0e3e0e828cdc7ed011546667df808a8f5b120c3ab87ac9153176c3164855915221528cbc5010a6d45ce27c9172828f15a42c8413f828e04fa8bcc56922f146563fb8084a3270c9c32d519188fe44d28c7c7170f19463628280d4a3171e7c2dc51898eb2100a8c3c3c9230b047c0918028a30720543ff8094a3031d84341517f8de618428bec621099545ee89a90e8825b04b403751798b8616428bbc059005145d63b0867ea2e7011c7e9517183423ffa8b7c6d9054a21728b4c05f064e028288ec249005143de2b7815e91cf219c47350bf833200cc045509d89c6164a84ac04322d141fe45e869ca0e33eec2b7907102b941ee2b484e4a0f33eec2b7816120e3003c42b506781820582263c699098e1e5429485bea0bb15c445d5055808e02520a1c2fd214d04ee09d81430791405e02380969fd7017c0504247848e2152475c32d1f8123a60f0889911b7001c04a48d98cc60cb434f48d580be4202469c0470fda3ef404b48cf80b2130484f48cb86fa4472464c041217d231e0409094918b05dc87b48c180fa41e245dc03320a90f6e10883da916f00ec83f48998102417243ac72720f521b60bf90168e6715847f5426f8e4e09ba30ec7270c39186e393861a8e471c8c399479d8e4a1e723cdc7250f35131e25d84c682b702040ad4161810205820afc08102bd0576040815c813301fc04c438786ea0e1a1c5c3750715024e03f8092812b01fc04a408580fa0212044c07d0111022e03e808a905321d4414486790ea219a41cc8751071216e467885a905b233c416481790da205a406c86d1019200e436880289cb2354272482f91aa20ba40cc8991031091e4608246913f230444f489d91b623123f0c8db0fc1225646d88d89123236c44e486191b62182441c89511d521ae44a886a910322ec47440139196004a43ec8cb1105215e46988568fbf234c3ef487b91a622da43cc8d311211b6646486d890b7231c36c44ff910213fa272c87b09c9216643e84e490af21e427243ab90b60eaa42ac859075520b642b83aa905721541d542479056091a414c82d048d1f86414824680271f8400947df8fbe004a7e0c4f300fe3f02823c72920cd40fe3969046a0471424838500d8e5640327fac3ed1fe919363269022a0771f5481d4fe58e563f927f7c7291fdd3f9e3948fe69fef1ca47fb4fe98e5a3fa2169c72d05a5132e26084ca8f4b1cac3d247ad8e561eb23d3c72b0f4d1436261850c8e7f1ca439f473b8e521cea39cc7290e711eae39587aa81ab0e0406a473d8e521cf21d0c37b074118be396862e9f5b1cb47d646338e5a18ca315c72d0c553e9e3848fa69f571cb47d5462d8e5a18b2318c72d0c61134626084d0899b130426645e5898a17927d2c72f1f4914d639785348a6f1cbc29b453b8e5e14ea375c6eb2139402e3eb903e8cb70c4480546138cb6184a449c8bb1125415603e817f01824154045516d80460b6c0b8516b860e40228b4c3c902860e440825167860e09e28aac57722a9427e01e909e917b225445e51658f321a7a8b1c04304f145863a882eca2bf015402b83c8a2bb198c34f515b8ed2164a8acc1390ba208b27e5c3ab0db23f2c42a427f85860f2213bc27f003209da8abc1f5079145562ba86f8858f0b1c1e4485d875621d442e481191aa2042874c67321d1454e1e4805d06720282813c593045a221e81388869d6b3ad46f98de302fa385a75aceb502f2064c7634eb59dee061c75a47ef91aa1fba68acd131a2a0f228a8c4c309d9453e7ad87611ec9453624c8f64a2970bbc7d8c37d1f6145262b985a0a28f1aac86151458eaa1ea28a1c7690cfd450601682a9010e44fe7ee835896ab2d545a387b716b144f67ee8354a2770cf41e4511d8b4616843a88717223944c623d91310415100e1be84810805377e6ef819102f606546f35139868202826efd139033a06246ef51399bee061475c51378ba6164a89ac37d080544ce1a0867105d144c61d984ae8a731cbc29c466d8df219b426284eca25f208c112512d85520d62895c49106a9)) (q (ReplayFast.packedGroup 6 0x10c753536f816e36d43679358a1e30054878469f900222f434f536d803e12dc267536b8c2a185c8478f70a6d3225c4018094a6cf3e249b2c4d31ee14d8e1739361804605c29afc3f9019a13ac0b8535d8ade074c0af535b835a06f47698ea703a60304993535989b23e229abc17300460b9a9aac32d26a73f7c04453518eca10ba9a7c1d30452208440f88111f7a026404984db000e05720f5c0d103d605b29a6c19521e54d2e01d82f105ea0be47968f6104960b149a4c39504e94d1e9a382f105ea40247965347810e022401a819d1e5a3d849a2c30d201112ae0d984ab08c54d0e15a824904e94d060c3815ca67f117422d875d02ea164c99ecfdb01114cee18f866b26414ce630385ff0df10e2e1e9838aa66f1da43319084a66b0ddc237885ca6670f8407f814ea6630a0c30ec5d70c394cbe02f8625099d4cb61fc82eaa5e3160c1fe92f0a6571e1c0dd86930b46181c2ff9154a6530c4489253278ade05f40ae5325832a171c2b4915aa647064404552378ad221e47de85c723be07740229236a643092c1fc82eca63f0bf4043531d89324bfa852c2fd21494c6e3a9927aa63305d40425317824a14da98ac193232b164c8ca888ea627414c04252558ae64952988c193256f4adc04452d9a5b2082a8f1c06123c54c3e47487eca61b07ec0b9530b89ea1e6434c5309823216ea5fdcbfb0aae15446014bfb97f215745fd5307830a23a2982c04b10a54c0e5c3855b16fd4c06125827ca5ff175411652fda4ce0e2a97dc4c109d926ae1c289aaa5f304cc11652f780be133297ac11d0a714bce1df83af02a14bc68768170a3db00548f652eb86d212ca7a0c02304f53c8e02687de9c37078482a4e1185fe022a5afce591ce217bc73744278386023a07ec4cf0a7103be07e80ef0051108629b8542882b108421384151785299e5af840b14ce101c535440b96be102c2088b6096cf03040198f4102c12d7e5348b5f083a2d9a5bdd2eb1c352dbe78f8e1096cb3c8c5bd8b65080e2dba791cf2316ce104c5b04f23881a107c5af433f81fe3c8a08dc4d51edd045e08d811700510cee19d833f07914bbe3bf85a6a5db1824188860ea5d70bf478f509f89ce427a974c5ef1c494b9e7388f831da623a67dd8fbd09ee23a2965c32725954b967a381e11cbd1cce8e087330ff6000c8d052e389a6387a970c12100514b7e1bf825322a93d0640a87f301153c8e38f83a286030c047054f1b860a0c0c78d4f1f9e463d0417f8f1e9e470be417a8f229c374b5470d92dd85e6382296dc04701254b662428481215d307e388873e945b4b6460f8a290aba28b260fc5630abe307a96cc5450a96153451752d7949e292c2b089a2a5973b0496580c11d2d4b5617e82f705f63802918c7012461269652d8561134927762b089dca5a713ac047801905d937fe0c2808886030c046ff52d180c2133a967c04302094b366818cff89a633fa965cf470e66397a964c537024e133a963c5ef19cd4b160608732944729445208413148522661aa92471f811cce8e08fb91131150e5118733258a15242a18c1aa58b305c2aa8c1e8e67156c399854f18294b0e8af807aa5833dc426b8db4a57f145c95c52bd85fa19fa95dc8db02b94ae60cc929b256f3f6c2c852b580b21332959c50f0b4d4ac61aa883d10761fbc7de80870002024a90fc32d243d4abe0bc82fd01114ab61498345090a4aae24385bca5530ffc20087a6a54f1e642d75085a10a022a952c317254719ac17651798a2e45e2950c145071e041294fc7f51002021c0008094a53b008c176529b806606640425219826605dc06080e3100a3ef47dd9218a533033494bc3f902e14a5613a82790cae230a949c7ab0f4a0ebc36e873ca5231aa4947c2950c590a3e0149087051e0f223a7c74d0e9e13b2946c015003e09f2945c0592101494601a85ef24a14a26338916aa50f11dc89a52859e021d8478352838f9a121c355900ca5031c643a89135075e11fc32d839ea4ff1ed493ec46b093949ee83987a6a4f31b6c3748522a4ef059420152758e961ea22e2c5690b8949ce2b984eca4e300d41818086a4df0004042526d8bde20c2935c307049613ac2bc857720120bb419a9134a4d341d42dc84890f4d499e41b884ca44b48947ff52658ae616ea931c1a50af21682930c4eb0b41497e01f81bf011d49762bf81a71ffd496e01692598326021292bc75d0b4540060d09000a4ab1dec2cf5253a0d219f2928c67d1f6e021a927c033010d49368df86f8a497084c1aa524986a60264923cfbd107549162ed84cea137051484d52438c460f22920cfbd247546c62bf820aa0ff19c48d84859a0fe216291fc751226948f6003806ea44315f4910523b80a213cc04a52399f76439c0af52138272484a91bc5ad0a52133291ac32d01313f4e27c8fd2a4671d842e98596a4630f4c391522f839e0572916c5a30b421c5c3a686f8a45703048f952298eae120c3d352278af2082c912c48102e1178e2f1849aa3d307742e391e89f9715b47e55223828e477c401888ea44319d4276521f83a613e404c921d8d3a486e45e8800a433011c82b521789e648560e99054a427011c8f552118cc619f2163c12b00f50ae615c82c6a41f15cc7ec520d89ea215a905c3e107414826406888ea37b14648de51a9849646a289dc3392275481e2a18226a40b) (ReplayFast.packedGroup 6 0x13ac2b381ed05de008c1208019106209841c183cd0e120e24423859900de012602493048b3304ac082810b02ea06cc2878f0704464ada0f6c48d005a0fc41fc84411da6061c0af8161039e001c037812b042e08fc783404d8126389c7bd936f1e96019c0f684e709d6159c53987791ee201342cc88131fc6005400f8f2d072a09d4946865925823e222ccc0931c4e29cc09d936f1e9600b4193900905d24d1c7968023048200643fa87f105ea20cc3f5835904c201bc2cc90ce8ef3024c7138a730ace13ac273813b26de3d2c0169049064e1de480482e905d64cb49a38e711e5a007c1f88ed30fda1fc402382f5099a061c7dd92e70fd60d642d9935d00de12342cc93751e0d41260498e2714e64dbc7a5802d00ce204c7f1801d002a007c02f80631e5a0bb4738839526420fc413a928d1da619647fd8187259e02140d987ed1e0e3eec9ae4a73a6de3d2c14d82a11e5a0e54021906c9027024c713936f1e9600b47f18f2d0086092c99082ed00523b4c1f880bd030e4c4c0b0477980be024c713802d0142073c3bc8187010a48e43f64779a65a3b4a0f6c0931c4e3dec09d936f1e96019c0f68f2d05420bd47f183590b324a64769818714a60b3431a86590ca619745388a7314ea0a142eb86ff0be6226c45184d50c39166601691cb0fe21fac3f68fbb0542035c0ba81a903663b4c783856f0b320fc40af8161042e48f22ccc497005a472c3f887eb0fea20cc2468467064e0bd415084051a7a34e417382eb048219c413182611f1e1c241c1838906524cfc423822310a61186024806e83db024c7138f7b02764dbc7a5802d00ce0e54021824b04fa09d414d86591f1207b40ba81a9036602147698f070fda3eec960846107e20bb417386710ce60c9c369860906ae1de49c94461898215bc0b0935d017a39c402f802883db010c125839504ea0a6c13e80931c4e3dec01692991da6061c2b780850fda1fc47dd87eb03da0fc40b080bd000e438408241ed88b611843ed904882774dbc7a580931c4e00b441e87ef102604ec7bd80872536021417882f91d4e05d40c38f611da64d7c990413b902620ec7de883d0fde4dbc7a580931c4e00b4043808505e20be40ba8f6102761664753818b02fe3c1c769932107f219c40b78f8f03da45cc73845998276204c0498e27005a4dbc7a5883d0fde092c04382f91ec202140ba82f100ce0e54021827d04ea19647c492c1272e1dfc2cc938708c14e5e26090c10da516663bf84aa8277204c0498e27005a4dbc7a5883d0fde092c04382f91ec202140ba82f110763ef40338d3b1a7e13ac2b9857920120bb47c18ed307ee05e40bf8e1b1e0e3a9c738839500860ce413e82750276196416883e50212166423153958b46168427687850eea1464872537d82ea02ac783818b02f24df4753538787f23c1c9c2c1791da54dee1c682c304e944b617c937b0115204e41e87ef26de3d2c0498e27005a472c79647e9854201ba049c0b11e0e024c76980a31ce2011c9b78f4b0fd23cb402090e31f1e45cc19688010ffa1ffc42187eb10464e140478175035e069c0d68f7b1d4e3d840178133092201bc11682a90ba63e243658f908fd302c478380931da6028c738804726de3d2c150803110263e3c35e86b91f223e2424c87e9270e44b441f87eb027201ba9c3c2f105e6023c0d68f608fd300c49b78f4b054202c478380931da6028c7388047003600fc753813300de1fa47de91df23aa3e0a409c03126de3d2c15080b11e0e028c738804722e60cb440087fd0ffe210c3f5882306ae01bc24c82230266085c7c893871025485e8b9832d2719438e35c9358902b0fe47b04093a6de3d2c0518e7101263d848718ea7102a23160c081d3092204cc46250e381263d849b78f4b014639c48718f7b242e45cc7c786bd1f221e3c3b2849301623c1c25985d31809386e27b8e1aa42f438c7bd80931ec2028c73888150ffe208c400884326de3d2c0e98491269a174c7c886bd0d963e3c7c4832d05520d5a871c03f01263d849b78f4b014639c40df808f05e202c478381d3092205ec87188010ffe210c411835900da0892871c047242e45cc8ef8f711f1e3e0c26090e2a71b491c1a940938162024a873c0412719024e8738f9101263dec9b78f4b014639c478381d309324e24753813302ee2316462822523ca41529c4c1c326b700fc959c313011d439e0498f7b0386028c73881b70efe02c478381d320aa20044218813005e4acc90c4093812620560588f0681274dbc7a580a31ce2024c0e9817d102a3e442e98499269e08a4193832d10423e3c40883130ce2439c9ae481582fa028c73881d3008e06dc82a91831002030442188139d4e00fc9b78f4b014639c435e808f1f1e0cb49c441b789f21af47c74093808e05d40db81bd1e0e3a9c0e9935b005e04cc0608813102a460c3f587ff118a01bc1a68092a727123422e539189d21ac29c7c49122b14e3618e808e9f87063c7e1535189264d429c5c3eb05910e761f0839ca7134dbc7a582f1270a0d4c1508f2ca70f05d411390f302663d840de8ea6a70b4dbc7a582f1063a44ac7b053838ce21ac29c0c135044d426e01e909a8d3f1a7c04b537f87fe0b9a9bed0b31da54dee0ba8185032e06747698ea721663dea9bcc4e900514dde02781d701294dd6095823ea6e746fc28e8106a6e3))) (q (q (ReplayFast.packedGroup 6 0xbb2163c04d1b6a02bc713857f0e0a02449b78f4b23963c1c0db8f9109323e3c36984f9065a34e404c82f105ea0be49a587ff1e5a3d847538823007a0b1412583f903160b9c11292ad058d1c163828f7100a213cc8e58f0703a63b4c2bf81cf0ede16f4355876a847f4d2c11f476f8e0a3dc402884f323963c1c0e98ed30afe073c9b78f4b036e3e4424c85bd0ed619c48ea90c3004e0fe417492eb0baa25923b5c795036e4dbc7a58f8f25520cb40b9869f004a47ba382d1cb1e0e074c769857f039e02449b78f4b036e3e4424c804d1b6a13042ea870523aa3e3c19692210b7a23345d4470580b2133c2bf86a92556433a0dbd1cb1e0e01346da86cb015239c4382876b1ee20164267929121f606dc0e981dd1da615fc7c141b78d7a4dbc0268db501521c14365876b1ee24db402c84cf25221784867847f05da0bc47c78f4b1ce20cb40db8f8923963c1c9248d3905461244796830d1ec11dae36590a88e0b1b2c7c49365009a36d402c84cd099e130435e8f8f26de3d2c0548e71065a06dc0578e270d963e249b591cb1e0e34ec69f87050b9617447c18f7b0a5a15cc8f7921f0d3a3b4c45c88bf0fde200c27680970132178400081cf245a44b40d88f608e0b01346da8059099a1af4365936d09823e3c9b78f4b015239c41968f890f5e472c7838d3f17622ed43eb87dd0fa22edc5d48bb9091e12443829023005201dc01e8b1305463cb2382c7450b5214b43ce88e3112a1dbc3b585870df61c1428e8bae9763190c2ab8bb1175e49147fe51cb809a438e05a8db4a1c30d647ee8088a19f0a541a250cb809a36d427b8876a153134c7c45097a6d216b2824c803112d34f622684b29a730264539d24706a921de0548e708ef3064c044470b807a0e3416082748c330d4c1ea83548b333d8417c8e26884f0c4c21344c785e644aa241c1c321cd091e0d7808e847f41f4753420d806a472a0f6c2f1217504ee2bc9296818b3eac26740938f0a1be2026d35926de3d2c3658f910276124c7b0804d09323c1c0dd848d0d723e3c0628e7122e61ff43f587fb0fde13e419680470126389c0168d3b1a7e091c34f86612396021c0428f2d05e20d3c12582e905da4c8403783f71da604ac1a2817f047e0f0c753820d0ae64e5209dc6b91f1e4dbc7a580c51ce245cc3fd87ef09f20cb402386cb1f22013409d80931c4e00b40ac835706aa3cb417c8f6103da1a7c98c824683db4dbc7a580931c4e0be47b082f1005a1984042932103da3b4a123cd3b1a7e1e543cc8f830ae616e487d85a30b421e143ba912083db4dbc7a580931c4e0be47b082f102fe29cc753415b8af206c484b40c58d963e4409d936f1e96024c71380c51e5a091c0ac40c584964dbc7a586cb1f2202ac783849903da3d8418680c50276024c713802d02b60284193835714e63a9c099818b20fa1fcc41192fe82b70c340e7809f05ce0ba41f883f909d23b4c0bc80850fda3eec0ad80bd01824dc401441ed818a1b2c7c8813b26de3d2c0498e2705f2124c85383550fe60c9c41180a10156073c7838191219503163658f9126de3d2c00a801f00b601740628f6103da091e24c870a83db04ec0498e2726de3d2c69d8d3f02b23cb4186937b03a30f2489d83f705cd056615082f506b103163658f91009a04ec9b78f4b0126389c17c8493214e0d643f98823018a3e0c04d937d01563c1c2e690a8818b4dbc7a580931c4e0be485387f310461fb443b87f5117a04ec3658f9109261ae47c7835506561fc41ac805f1ee213c425d8021009a01f42b984ed0cc2215c04d8021009a15cc276866124424dbc7a5829f05420a9c35c8f8f00be3dc427884bb008a007436580931c4e00b403e8d3d1a724df42de84c724f602ac30c84831e0e05cc0368ed3044a05640e882470025013609d936f1e96024c713807d1a7634fc7bd804d1ec20be40ce90a70fea1fb43f9886b1f7a222c0628ea703da3e3c8b98e710b323e243658f9109261d949a8835906aa10c42e283f105360a8419383831f0643a4796824b008609ec17786050cc213a427586750df2033c014805f1ee212ec27888570ade4c347694599a6de3d2c0498e27009a3d8417c90a70fda3ef40f68f8f22e61de473840c58b3239c40498e2726de3d2c0268f6105f203143658f890ef34504248870b81563c1a062c1ed26de3dec2cc8e71018a1b4a0f6d36f1e96024c713804d1ec20be40f645998126389c9b78f4b009a3d8417c90a70fda3ef48b98f8f03db1ae435e8f891f22124c8a0404d8126389c7bd936f1e960134753929b0fda3ef40f68e7122e6438c7c741ed818a4d620f3c3f902d503160498e2726de3d2c94d87f31046066436580ab1f223c1c2e9849925f101367bd936f1e96013406282a1061a3cb2062d36f1e96024c713813b05e20d4c1ac8467064e429c3f9888b0fe21fac3f68fbb0fea20cc06b8405005a01f469e8d39061a3cb43bc859910263b4c0c3856f03da0bbc85786611f1e4d541948e71018a01bc0228007245e0282062c56f1f760f5c062882d10a6206c423870b04c20034008815d10ae085c27a81e68e170e2438587070b290316062811102b9204e0d492988b33035c202802d1a7a34e40118241003220c41308383079a1c241c48847009201bc0958599020a15bc0d48ed28ef30c3479682f101ae10140168d3d1a72) (ReplayFast.packedGroup 6 0x4f829f2c1c10b4142ee18690ba916f22dc92184cea2d30d540e79168a7c7008c13a5095861a42529f0c17b21e54f7e1a18feaa2870bec8a145918ade16429eec22d110e165a93bc8330fd649da9edc1bf21994f660d790cc8b2305f42c853d7823203443c953cf8932173411442b784964f3a13fc2b704fd4f560688172a7a706bc2bc85a4a7a3063411653cf87f20c3417345ad83aa15c42d652d3a79e0d6286bc31307f206b496990d7011d4f3e834883ca59f03340d492cea76b02049da53a38afe4e8a9e6c6050df14f2e91684eca793408c46753c7834e48e29e2c49906b14f0e0ca85c7264a221c87951ff832208a275cc57923fd39f62e98495045121b6029803d210d09ce43682730316066475c427390da39f4741426b84e609aa8b1c01722c54f061bd837f04f94efe0e693a303954ef62b781870b253c4e0fd911f01413bde396872f1d1b017c2684e899d1a06740cc8e889d1b3bdc0cb8e8c9dfb3bf40ce8f12a777140428e53b98e5a13429dbc193028d4ed62b88856a7670e041be8170a76315e440953af849646429d6c71b0a454eae06681a900860e5408653a98b0646928c8c2ed23220ba294ec66b25394e9e011816aa60319ac349511d89d61a4a84ac043072a4c020f7c1ef223a42529d2c01b004e09d29d1c0cd02e54e8638e839ea73f1b74376860ea73b1cbc09283c8a66f1e1c0dd90f4a2cb13d48b2532382320532928c39504ed14c60908530912b1ecc44a5183860a4cda82bc17720ad41e60be918284cf010c133480f82fa203a838c08120f121de0409070882b061c43b440b882a102a8e2c57123892d9e0bf8b66a1070c0c928488d80fa22321e9c031210508261e98208a54300b4991411b89b2046a90cc02f243137fe1828dfe9e370bf478d482980764a821bcc37910511f861bc87e089ff12f427f531986224c629a3c315268d4d0e01e93428f3b11ac3ce53318c764cc21c5c70107154c861869320a50310fc94048758c7621d2994c66b2651471e33991c6867f0f8419f539b823a4142811c72f20453fd63878ff4821f043c13b53998af24bea9cbc57926dd4e4e08c820aa70f1304907537d8af206942d1537589320d529b9c47906894dc62b485aca6df13047ec529d87f24a740b5536b839e4d92298c11d0a624dca9b4c71d0c112ee601e8bb88c9f176c3278faaa6cb03340f3534980864d2287fd0ff0fe142ce0d590b2a1070de41ba9082a6bf0de41ba803504c14d762bc81b10b494d2e0f8934aa6ab0c241fb833505cd4d2e2bf81a302d94d1e33583f705d54d060038821100e038a99fc5cb0a5613bc2d65319807a0b1412593058c0609e297cc3ef0e794b9e01382e8a58303b401452ad808e477a955c5690b25439626190e4a45705dc91552a982664a660bb91e0a5131c4439c527780de002413150018afe4002922c66b05d148f627b9236a31305a48c4509783ba13dc2e38569212d48c627b8094a41b00fc04750c38ad24832473c2f501151e6e238874907e6239c3cd4209a18608249185239819a05aa88ec4c100c64472917c199032e36aa357c6af09d9482e19b92888edb1d1c3b64eb58e120e226efcddf1d6947be38f80ff24151c8e1ec8722a25b217c807511585020aaa865c70707113fce32e8ff2a1871c041c350a98e320e7a835c7d907d23f3a829c0f703892ee615e8278976f1c3439c4bb590960e225d8c4870f551e763da87450f3923360be934e912b1d142358847203e1f9446f887111ba1e7424e85c70ed91a7e27c869e90ef15bc9a090530111205638f90028e0b1c4c40a415d8e0a0572073c0c101cd20561f1873e8edf0f8c389839e8e0b136c04a44df8fd601ba163c4c109864bd2120c3e90fa641aa0dbc04d1b6a06dc43b423f86aa3f7404541b781224dbc7a591cb1e0e06dc7c88499047e3e0c0ee85cd0ede389c1208ed302f208a4973881e848308fc8e58f071f061dbc71381b71f22173412082c7048208fc8e58f071f0607743b78e27036e3e442e690cb26de3d2c24c83f909be34e404c82f50ffe3cb44119321045213ac0c588131d4d137e193832d05d619c47c742c7a6de3d2c8e58f07036e3e4424c8f6109660be45b94241847e472c7838f8303ba1dbc71381b71f2217349b78f4b09320bc49588327065a3e3c1208f610966431c0c88401154249dc57642418d723e24178936f1e96472c78381b71f2212641fc830d215e3cb40118241003200d41518359107a21043f7882f1046022c130822b02ea062c1c1812b020a3a9a11fd36f1e96472c78381b71f2212640268db50e0a0b1c7c786d309f20cb404c8d390ff61fbc11f80af1c4d08fe8e58f07009a36d49b7823f1e950b1e1638ed326de3d2c8e58f07036e3e4424c86710ede389c0bc84df05e20bd47969009064e17549a7476f809a1dae0578db489bf0b1c769870523963c1c0bc84df0ed63dc4028919f01291dae8e58f07058e3b4c0bc80830e0a4dbc7a581b71f2212640268db50982016486084cd0ae616cc2ea8ad514962bb422681ca89bf4dbc7a591cb1e0e06dc7c8849909be1fcc4119114858f1c149b78f4b23963c1c0db8f91093201346da857f015e389c163867123aa1304010801b004e3dc42798051012a20043ff884310461dac1aa8359064e0a6c861807b07f204ac7b0819104491dae17882f9102a)) (q (ReplayFast.packedGroup 6 0x299c2058a91150a10245434a918836103c548518d80860e5413e4de39c2e375c0c18de2829f0f0c1d8814e81e3047c0b180f12319542e3b090888e931d241f95509830e0212a1fc5d3287d541e284812101a948c60239230aa0b1c4439e550380be133a885d10b0141540628e810ca9ff0dfc1bd804304f5539e1508fe2834b0694a7346658cca49caa7ec04910dd344e193832d1a2553ee1518352a9f31a3465d54f78cd651a2a15c327285553ce1bf837d20fd344e1bf837d215e35a265fd4e7197932be1be8193031605e46898caf1d7232fa951c2f11975335618a8cbb86fe0df49514cab86fa53cc0ce81851956335475c8cba84330c3c10ac3b9076e0dfc1be82e705da19c41a24211842a08641088aa0842b286410a89aea9eb317c1508cf2a54b491c89550d386fe0df49524d5f89c61652663c37d0702331c8698d5ea76700e48bb433786fe0df419b51b1876e0eec1be838102d646c49d95241a4821fb2a52c327215d0af615e94a4a9e705d40cc817f19aa539c65d517786fe0e042609176a9e306bca734aa5954a104c54854ef8362539aa76c3ad077605423b6c7070ed953ae0a88104a9d30c8c04754e78af24ecaa72c37d06f65394a738bef080e2f52a73c37d06f6103420f8bc6a9cb0df41bd8bcd17b6104c60254e3820e0f8408654e1a3123faa8dac601236947ce0bc91f2a9bf0c146d453f1903e089a8f9cfbb276a003c8f943fd819a0ff49f854b5832a52d2a6ec75d2111536e28793aaa9b30c14a3354d78bc218b2a6ac22726e2534e43c881ea9a3063c710536386124d8a1c9c3930c0a09daa67c3f1277d53369f48da8a99705e476654c983f60282a63c57f03f616eaa62c3f102e5530e8118792a98315fc0fd816ca97f07ec9d154bd819a4fc289bc56f02fa44da33dc7610cf552ee184932ca9730fe40e654b7833652d63b48596a6c715e40d89362a967145c4d854b189aa364aa3cc03328f116b62d6922aa95f066485f91799fb645e2708c0351c2116b62d68817902e225a584c5ef161152b6496825d1269526e377878a970b17bca4d4b0796c62c1c12e8b84a957047429d54a9860a0c0c79054a798d2376401b8e0298d300d40198e9298cf31a463383c8a94b00f4a3a4e199c3205ec6fc4b09971a2c2431f8b8ea94705fc7634edd83263b72a50c1791dbd46ee08c91baa93f35a46b583c89cff39fc0c2819d1d05337666d8cdd0791117680c845ca93b1e1ca25549b8606198c46047758efe512a049c77501254f5e0d893d6a9330f9c0a6537f8a32033c08341ef836a07ba993d1b102e13d9e229810a85670aec15983c89e230cd49bf48db83a6236c9934efb9df606440ce8f109df73bec0c98f66a92f10dc0b9549587860ec40a6549381a605c2147c28f05260f229b1c3f926c552461fc8172a91f073c0ad548d830e23a2a45d16123215226386878ca90f1d942e2548589d61692a41c24f05dd3b760bc8edc9d7b3c440c38ebca49b094c08c924ca90315fc409547f8f0e1a4a953c4f90ae20784953547da3561cf4387827aa8f7120410554798316022aa3bc1a91ffd51d61bd837f04e904ee0d8813aa8e7064c0c58d829b5706440c98daaa8db0c24a36536187f24cb417384eb26c151c67e7873d0e221692a16c37b28590cde19b90aea8df15e4465424d80860e549289349004609347fe810ca8db204c275932ca8d740a404242098f620822a34c37d06fe0bbaa33c763281951963b0940ca8c7184432f546191161652a2fc6ef0f1151762fe9456a8b7007426654598f321a7a21fc43f05d9515e30f91c698b7316c62b83c88cf7198c33d545580460064086445b86f60df422d54538cc651463b181972109513e1c891e283df15e40f581eea4a30c6492841ef836a010c2bc9171019a07ba0f8c1f103460fe487553a9a75205ca8c1c19d230551360c99136a79f05e40ea93cea26f1d8489b46998e4a1c9c34c544b8af206c42d152cf872a4b3a894c2ef21d244a28cdc17f276a466aa24d3310f3a1a6aa23c4f50b594fbe2e593eea40f14f4903544582f2089aa21c1932557171c9554f138afe3c4a977c1c125dd51060da85a6a86f06643b0908496cf15c45b341f983f23faa989c179262650daa1fc499045950f6262824d005150ee2e68499045550e614a8630a86f05e48f954358e2a18427efcfdf263d50ce0fd81c4a86306ec2d3542f8cea0ba2a16c3dd079150ae1be837f215d4ed627a93b4a85304dc0c180e2a84f4c841fc81a309d605ba42cc66310b1509629481cf26e1508e3b481890b25508614482caa83f11e4258541d8cc6430a9eec76927b9506e33184f110ad139633184f109c94f4609a93d08f5711f43d545af83aa15c42d75419a38e1be27f8d023021a041c1f08ff0a82f1dfc87a5415849a1792a09c17b04591f1e24c87990f8d50461f8842ea81f0d34115540d8cc619fa8fec1a723f9502e44e88a510e95026125830d071a09f2a03c72b0e5a4e0e1a09382a67f15a499f540588a609eaa01c41f041150060688028a7ff0dec1bf827aa7fb000c99353fb86f60dfc37186f50c1209ea9fcc03b027a032c08353f7877a081a160c2c1056a0f229fac1a926c94fce28d86f8a7e306a40b853ef8a5616b29f6c34f06962c4a895c2fb22554fa612593e8a7d700a4065913aa7d30c349a453e783aa) (ReplayFast.packedGroup 6 0x8e611c9052ab430f6414082aea3af190c3238b4489470dcc2519127847a12ca848c7bd0f662b2a251c0af06f60d841e084a323ad2a5654a95a915710e761b0847b014e0f841ce84eb02de08e407b814c983b008c177439dab5a029c60e80f70739308e31a862f16953076ad680a706c211ec91c839da1220e723a6c17506c211ecad680a723de0f8411e959924721d346ef85a724c256ba3a6c0a706c211ec0ba9599247208f48f7874d0b4e062260ccc190b16163460e4c199832163c6114791873603b407d837b258250f427384e9058e56820c4c79103123c040bd8ecc8f233d6c762817d1de91d36acc83e121524f6c0ba83e12152474438c80a70f221d348934189832a062475b5599847a5662ad9cb3d0b1e2d1aad8c419274156be84890a8ab5b0dcc1f08479066556ae23d820681ab0f8407680d4ab53105c5374acd8f6e2b32a51cab715721ec455d53a18f7a3d9277cd0dd274139fe0c881851d6d378e12782e68493092413c485190a2378c73f81992945378e4288de29d77066474c4aad94da2a4c20b8aac9c333aec70c8de89d773be476481911d753be60c281791df1569e7688f5f030a3892ad2d5a5229e3d82ad2c7650ec63deaad1c5d322095686286875b0df1567e395847d285956763248b40ab3705ac101559987c20532428d59910a2374c0c48dda90a306044285599832e39fa1d0c7b1169103561d086e101a9565e0cb8ea096972d2c31c86470c862d4a5a5cb4b0c7a19045a64b4b969619246165327958a18ec530416ba64e05aaacacac1152e105c5384bb985222ee21b0c37307c20cca053c47707c2029c199c23d095d029e23b83e106c20e7c36d942d0dba093c1999287073a0dec053900102a2457c96084e922d5564e2c7858d12e5029ea16824f066603dc05382351ffe13ac8b5c36b05d1029e07b83e106f605448af80a72582082c2738ffe97730a5c960436188ee08f41f0824b095e0c1c5dc81512b260d848b5559389d201c49605591860a1da442745998b320bec17e8e12ab0729bc53b858914d92ee61f083a102921c745dc426b84d64e82960c0fb25810a2e1459582a85300bc28b9428a7e3074c47493f0ab1f3eec40f9380ab1b01642668533236a22daac5c5cf0ec24ef29a0c1dd23d64d049c054dda9ba47eaac4c1cf2461561e7df91dea20b496c0c99104ab0b077491a5583850e00a2ac0c41101b23ad2abfc7530f4955f61448344aaf719ac1755191806201ba3acc759232155e62f78f78aae755cc782557797aa101c60255758dba1bb430855739e0e55c62f78eea8a77046c6d944c9a04600a426481270a7555be323956d84ba3caa191c1bd064555ae18b925ea46f069c86651b789ee064c91b485fa1663ae40d5879328f511c642f84709f7346dc7dc8e1aa923073ca4855698ba2559e28b8a20aacb1d4c974556383ba4e02ab0c7172005557e060818101c5557609a9298a75f19ac9d7520d897e09143ef434386860282282c5050a0605c2191c32324190b4e32982d2aab70dec1ef83c8aab311bc807426d84da1dba5e1c429082e2f0a5e5c4090846106c5e5555787620f0c0a84e0b9ec24b5478d8e0aaa5f016403d551385420aa47954e9b8326062c74d529d8f7254ba3b6c4130ed9489618a929c91b313e446c4caf87d2544a655c0cd24491d260c88cae88e311c43a44393832232aa161c2c3072547e62bd91f8a4070484901539583824e52465c57311954cae18f932aa45b13ac91655558b5217343cc8965180e1e942bb95538ea613b295bc71523f5137e150802d041a20c43f8800909bd49be2e892b6a46f48dc84b87ed24dd554606681a70afe073c0b6554f9f7e496aaa6c4f700fe3ef442b800b23bd22de02c88b6aa97198c27a869ca83712eca0d5549830e13e40e988770fda4964000800320f146d60fe83ff2745440e0c791028bf717ec8da426385ee098a95ec6632579551e196908caa170c0c331950aa46b13e491a52ff893204e497f512fa25e1ffa3c9c06101a213340928792aa8b132c9689196a24b0c34892554389a63892aa0c035010d54fe226953d886e0bb2971d2e31c4954ee74b85171e894b969728ec0a80b501413c52e98d563cd624387a6982f4ba47014c15982a15142ae8c169e3f1c5478786109e373c6c78f4c1b85ea0bf479a4c15982a152c60d55398a7628b2a9bd529036d54d671085171bb154ce23f82ecaa6312141a2552f8f621edc60246f787761bdc29b552d86ba0f94a0f552b9c3e01446e8552986060bf478e5527836e383417b8e02aa4b06dc2f78e02a71b4e3404b542186be50829c0c5cb270147a60c791e8a2f34a6c0cc9178a44715e40d585a08d5b1ab414a94d68b074edc0c99223111e00043fb925887fb160c1fe5523892234e2a90c4950459547e9df90eaaa3b15fc97d51cf807e473aa8dcfbd1fa554663319142aa2f07ec2de544d85fa1de43fa87f31166222c8ba84e328994f9e3f988230b964f9aa8ac02d01154fae0d690e6a13b074c91d484f81121fd43f988b311164274340481984964faa0cfc389033e206442755138fba195c39d438b81b20e2aa01c7bf280554461c39267055d543e32887390e821b7c1d8862c9fcf195c7f3540b8e4e175ca05550daa1a0be417a8f20aa1b3cfc17f8f1c9523145c7ad4a67936a28342088a008817)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c35392c7166a2c8459684070dd11ade35c8d3289432d2c6994393815e03fe35c837f06fa1afc25080ff259a423c35490ae81ff128435e86bf29e61ae41dc83ad016a03fc14d82cb11ae0eb41dc82cb05360dfc1be90af0d6e0c34193935307261d2466548d786fe0df41c08c8718c631ac24c8359107642bc4678fbd064e3f0463c40ffa9e61ad435e84a1016a235c1bf837b14d200f413a827b0bce29c41bf837d070242bc467830d064e03fc66f8d511eca4a947e040ff81fe34446658fc1248e4dd2538c37f06fa32a4857830d064e03fc6464a698d721ad435e83ad0dc61cec37a860b14d23cac5a586a30d5251a2534c6b90d6a1af425083ad0d7e0edc05a84b506fe0df45348a5f0fea210c5388d6719ae52949ba4a7186fe0df4a52908c94d31b8c37a860b190e3204a928c6b0546126459a4a5faa82339a46bcc83194635b429280b519b522be01e93fa8a4b344c24c92b1039e074c0ee8cc689431af435a86bf29e61ae445784a11906358c2928ca31a263f82250c3ad07720b441db83bb0942235c62d8c3318c250ac84680ff187a310418686b691af0dfc1be8a5f1942235c6314a5f86fe0df45348c8102861fd43f688b31f7a297c33e4a69808e0dfc1be82a9294a4e341a984dd24a620f2250cc91188a0dfc1be8047094232040a187f50fda22cc7de8a6914bf1374a5290168943011c1bf837d0552297c26e84a094d33eec7de867f0eba297c6b391750ec6354c68b94ef198a386c6ae85730b4606ec0e08cd720ae32da52fc5e706f617bc52f827727fe53fc0158cb318e6351ca28830d1a15297e1bf837d18da235ea528fe0915f1afc67c46e9969a2d045a887b70f351adea7982148c7f18f44c8458998122f5c2038bf28a4b1ad462e4521aa260ee41db83ad0776316c1518c3c89bf1d8c2498b38895301049ff44a1a94a4e3207fc763092622bc34140ed88e6044442940a79f5e08f405383e10a4203b207dcea71c4e062c78340ed814e137c25084a901fe1c74223843307c20dec07d80ed003e015c029915f0dce183c35b834505cd03ee262852481db03fc1f0901901da03ec01485df09be1c74292c60f0d82184226fc3e1014e137c290c3950299143626185a30a49137e1f084a301fe1c74053850d0bbe0dcc26f84b48a1b0f840538433088e128c17344dfa68e1842251c47906c612d21cdc39b1c410d8623e87a8867f11f43e984b4856b0e746fa94d11bb1092613984a31bce376c0bb8df684731d547ea413f9bca38840c18dd881ff08e499980a7088e08e419f80ff0e3e0ad41f0837b0492053424f813f0dd21482124c03d0491094612890371d1509460be818f1d0108e611c80a7088e1124acc80fb011d08e626f80a70892112c11c83e12b32029c1ca836109be094422384490896380c286825b0b11137eacc80fb014e094415a84470892023c71044a3894640b46ea44a3831e05f46e9425187c208f4128814c873b0e74750818b1e010e760c981991d1509461ce83e106c209440db44719dba3af21b0c23d11ad09461b980a714d208f431f82b5088e1124219844b07c229c4286847104a21b2c52f4251814e0e641ca80ed01f6020c224843307c204ac1bd8d551e563d441b0957909be48e43a68dc308f60942238c3e1014e112c2198449088e0e7431f8a69072a08f4538850d01060ad42518b4b08e2297e25a847b24720e6a238c63501f603b4534823d056a029c22384490866112c25086bd285a12dc14b8471297a297c5dc4a7194ea155c5364a69873a029cacc839506e654da134c03304d1297e286839b120518fe38983e10fba1cf211ccc1904711436ac1863f0a1a2e2231fc58f0b1a2dfa2c4ca5f0c7e16342c48a5894bf2cfc5a3858b14c51e4660d8e3505ee381a3a6d4bd07fa469231fd5b314b514362c58b8289471cb46808c7d1aae33bc17a8b0888e3139c0144251898a0deca16915f04a200a215ac0a70892112c2d3833f0892112c21985a309d64492124c2b504910e76053823d06e60f8436384b508f24d1a1cdd4cb1e010d867198ed102fa061c6fc433389d21a4a134c1992536202c074423995822aac2c48ab2814f0dcc1f080a7077a0cca06ac0d5264e2afa06ac0d514ba18dc52f40d58c7e191455e40a7814e56b406a83e12152437411e87db25d50356053959f2b5a0d841ce84a3047203541b98faf2b3209a40a083250d8e12ca134d1ef078209a43c88059073609a48f783c106f611c4177912909d61432238c47b25ea52ac28385bc82a3019c0a84239873a128c11c874d2b5a567c1b980a714e211c453491ef155a169c54a8a770b1229e42a98a8114e929e633c957b1ea529de2a98a81159129a605395ad0e9a0e74251823906e6567c2388a7b23de2ab453482fb05f20d242d38a9514ee1624531823d00f212cc3658ffa94ef55ec71a4a69a3de029c3a6839d094608e41b9959f2b5a11c45568a971506154c53748d780f20542238d1ef15022b0c53b8a6d14f229a453a87470f6211c446b8fb514dd2b0eabd90dd1c152a5e3ee912694e30e7425182390e9a56b4acf8373014e414c5388a81a1ba1dba538cf3f07c23be454b8a8115862b045388abf06921ec43cd8a5d0d2e01e416886531579414e1ce84a304721d34ad680a707c23be4aca4a8395322b2420b8a7494f729ec541841714c9) (ReplayFast.packedGroup 6 0x43f40218d15002a168caaa8f5d28660282290cced11ae168ca77859f038232f428792a91959116e9579541011205d43a4845b061a32fc67644dfa89a12641bf837d1166210c95e94d924224dd41ac875d064e02a4a3482e7189e310427585a30b3e53bc18681c102ea143c61c8c3d186e022401a825d018243fa19bc5c726e10c760558038829303fc1db86f10f4e09946438149064e03fc642866319f200e404f80ab18d64dd418e883d107641a443d917522ca31ec2b98c7e8293099464380ff190a1b4c1db86f10f4e33e401c86e3075a0dfc1dd837d015251a41738c3309d213ac05584b518d6126418e809b210e0cdc63c95030ca2194c80282a118da0c340218c6f0f16052463287630266286a19bc4d518650c761dc83b7075a0eec1be838102e616f46338c7f03aa1e642e68af884cb028c01c4219a58e34ca104c7b112dd00e667c803901fe086410484df211e0ee41db834509a653dc6a7403981fe099410c820909be423c2908337007202bc33b86350dea1b8c3048d1d14e2185c18e40398cee18d41dc83b7068a0dfc1be86b700720bbc3308524807300e49fd46b78cee18d437a86e30c1633cc15185ef1629149631a8c85210622bc67945218432137c847820909a6325a26fc219041203fc6488c450552011c5408d408953429c1eccfb724210cde1968d408433324407f83b90dea18cc37586c30d96192c30a8265076e0eb41dd8219276629c418e8d6d1906149405a8cdc863b03fc6a0832d09f2198c34e88b90fde297c6394219988a03fc37586cb0d86099418e8d40841303fc1dc83b7075a0eec10483370d9635946508c5b065a13e48b98047271a1fec29087ef214e0864640431d808e0cb454083d906aa0a8418e43378412099407f86e3075a0cdc6538ca1186a1b0c65186630952318c01680870fea22cc33e85e70e7a197a254cc35194632a437886e3076e0eb410a82190626322c258878b191a0a8426f4337876e1bc407f87a7041209941dc83450dc60eb41bf83bb06fa0cdc196821529ee0bbc62f949f1ade198439188d1190a08644f74337866e08241dc83b701fe0d142548c5f18ae31843618c5d0dd21adc61980b129d91ade3318a950df912a613283b9076e03fc1a286b70d860f641aa83530542350418ed1730ff620043f79069117a429c18e8cf518da12640588cc8863b0c7433188d91192321c88c84a891931ed4a06431d9ada320c24980411ec20c74a3a46b781fe53dc3694337876e1bc407f87a7041209941dc8345075a0eec35b8d651942316c6b3832d22e620044218355091a0cda35bc3b70de203fc3d3826507720d1437183ad06fe0df41bd86c31922085417786610d6e0cb46898c5f1ade1c8c4688c85119227be18994f509621e2c68c87631671234662f802d2112021c3b187f51a32210c18694f506b11c8e1a684931a320c4c642802d21121ed43e08b488d6f0df41bf83b9076e03fc1a282ef0cc2085436182650d6e317c6308c5d0dd20c4c1868c330dfb30f401a90892a821fd442188bd06aa1ed446c46e998ba318437886e3076e0eb462084b10f162a0a35bc6c3076e1bc407f87a707b20d541a9848d054213748b987fb0fde41a419b8d6d19ea48443748a7a89bb03fc6a043d9808e0edc37887a707720eb41dd883d107641a47de917325b6025ca4f8d6f039e137427b91751ac242f46ac4337866e01b44fc89ef0f7627ca19bcb1b16221eec589420984ca082469986c30d961bd437194630dc60eb439e420980ce099407f803d14e251d434686b727f609541dc83b7068a1bc437183ad06fa0dec365865709621e2c104833716222e545ce8bab175a0f3c38388d0866f0df41bd833707aa0f645cd8ba717822efc20387010e450f661ea837d06f60f645de8ba517320a0c20687072a210f661be837b0f7e500c7b2840d17250cde5878b1728062c62104c209069a0cdc68c832d191908261db86f10f4e0df41bd820918222f4c6098be1181a2cec1ec86fd11a3104c391c2832a21082610487231816303c34b929d1add1c8e140837d06f61c8c5e78bdd079e1c1c20995108e471bf4ad087b110722344391420986fa0dec58f8b29166e2ce420982088d6f099401e830d28e9099607f829b04ca0eb41dc82d114ea423c35b8a7719fd1ade6818d6519421adc6a6426581fe29d437886e307720edc1d683bb0cba1b2c36187a714f20994a4f8d071ade2a54258878b1a32124c3b18c13253a303a54ac30d04292a0e24987631759099667c80ff14ea196432e86cb0d8629e41bd8265099e4a3402283b70de21e9c14d83ad15020c342588ca919461bc4371878b191a124c3b194e518261edc6074a81865a13e49c6426581fe29d453c82c507720edc1a283bb00ca0dfc1be8381042a09941774a7b990e429c6304a7987720eb4164908f053633e453bcd4119221adc68e4a758ca61baa538c03d27fd22462eb88a5112217da534c0512a35235e67182a118811ba62f384a88d6f0144279832d27190e4e2db8a2c866f0df41bd8b2706fa0dec206841f163903fe07f90d3072603fc35c86f50dc60ee41d6837f06fa0cdc6b186bf0d7a0b4439d86e90c1642bc3548b4a866f0cdc35b46e986f6435235bc3ad07720e4c35c82d101fe1a5437a86e3076e0df41bd86bd0e761adc05180b1096a33e410c85210c16)) (q (ReplayFast.packedGroup 6 0x1cb414a83c8971f063c0ca8dd6971b488488d4b83a7623d82336c5190a3619b25bfcf7b2af23c9a5bad173065a13e490e46d584e240222fcc491032243822fac5f50daa17e25aec87f0cb52d36840917d002a3fc2255c395061a12aa58dc675267105fe0bf8b1b169a36325a8cfbd0cc6215c0058fd2969b062c0bf80b51d6d2cb676584d31da12c9e77184d31db12c8618690b896372c740c5817f1d6e05d40cb8b2100662c6c5938b2d16512d068aa93ca967f1cbc39684ca965b3b4c762830d167e168c97d875d0cc2422417e8b2c967f011c275857320123b3c19384f7012e1fec3f7931f165b02e47604b278cd6196c9948b2906fa11fc97d91a719864caa58dcb1d032e05fc0c58eb701ae2c9c3358b2925f615d47628787062a2c6ca184b2989aa3b2a593c17f03163adc59080471da63afc26c87cf1da21fb435c8fbd1daa02e47e98ec09643062c0bf8b211d6d17ee18a866b1fb217eca3f4b218156393258fd31f1f7e3f4a58ec17f03323b3258dd3ad22392c666148c2b0f7e301a58ac3b3075e082a588c68709d92c267b381068bf715d42fd4af9837a439a565d53d011d2b0e1ee83e504f52b06274802708ee11e41774abf887a0bb255bcaa7063e0cca556c31f23192aae38b851c954f1dcc3c190e4952f093c19c9244952b1d3c85b4a838b664c5a432c6531f550fd623783f503ca20744324a7b88f6082a53cc281069a0aaa53bc441260129d6331908294e30bf490888ad116a3ef43fb8fd300024c7a52fd5471e7d27e60d58579216632ac10549ef85ee0a8490b48d7834e473a43fc28910fe0b42285c2fd0a163c1a065d3e901960b0233ac67507f64492468c4d31dd91b06067804303820e5428c810c8a170bc465d866b0d820be417a8eeb2012180c99486070bfe0c9c78283f11dea334c99083fb1d6e4ce487288c91e0613b48aa850b0a0e3c044688e5522a23fa446b8d9309ae3a3477f48d780a6427a468c187238207843fd881121ed23262bd84ec8d831b0417a8eea8efb15bc2e791948d830bc417c88c91dea19ac04183472012092c84a9329267609cc0e388d104ee09f401e86c10efa10e4941900b1e16234e4698aa3154e1edc55048d391a62b2c3dd8ab691a71ee43e18aba8d830a2423183e509461b0416848d185e20be477a933b265219ac9408692919319aca3f8ef4915f13dc19687990d4121fe1d7834480c7018c31484ce90db0c5c92248198c425512407c11702991f3e18190a68e930b149f447238ed2465237ec043103108d611a93228deb0fa439d46e988fa4512371c485230d1ade383841f070d182e38892f88b1302340e645258f9e112c25843a38e260f8c1d14127824e4b82157c70904ba4bf41574521888a48fa26fc10702160e540e544dd817233e222dc0c1101d0d7e33184f910fd0b3e05b8cf8857b0df41c0857f26190866060942882930ee41d682d127f500e60a48cf900720bc465d821900720af417b8ce6857b0af40a4803905e2320c0518214857b086401c82fd05ea4a8c678421980720bc465d803904320bf40db421984320af401c82f106fe0dec1af8659059e09f21afc03905e20dfc1bd8275059f010463942bd829200e417883b9075a0b4415e421984aa086401c82f1007a51d416282cf1ac60bf41af8c80843300e41788cbb043218d40a4803905e21bd437183b9075a116c682830319c20af4168803d0c124f0222dc2190c6a052401c82f107720eb41bf837d05fa0bd422d8cf0843318d40a4803905e20ee41d6837f06fa0864167835f18da116e10a82ed057a13a443682d086bf00e40a482f107720eb405782d1057a339a167d2a30071086601c82f1197606dc0a4803905ee33e20a4c0390d9e1b240598149059e1b8c37a82550c160eb4368873b0d7e1bac178837f06fa0862167cc810606358a0a4c6c90d9e00e4178837102920af479541498d9e0eb437186d10e761afc37586c900720bc437a837102920af637a86e306f6182413b421985ce0d7c5a540ff805a422201cc039015a137401c80ff0dea1bc437183b7075a0b3c36786c90da21bac3d3873b08b60af430581b71a8e08645c68b91171e1a5c3dc8b5d06c62dd222dc0390d9234ec01c86e30da21b24378845b06121e2a22dc0390d9e116c16786c90dc61bd430586d101fe1bac8478367075a1cec1dc84df18460c2468b44df80721b2436786e30dea116c305836706d603fc37583ad0da21cec5a5837d06f6359c3b182190b11128646990a688b70c1c01c42cf80721b240db845b09ba198c16780390da20dfc1be8c4518e632446a3802d214e13e402387ed21123ef43b180971a160c9c18c82e6859f0ee401c86cf075a0b3c07f86eb0dc61b4439d86c90dea182c250445b816600e218ec32705dd05263058b4a80730c7407f81490d861baca818038863b0edc0a486c300720ee41d683bb01520c741d683b902921b0c01c80a905a21b1c371873b01fe1baca7c8b4a84cb12648024149836e09940a4431d9a9a135462d426581fe1b2c37580392a0600e40548c4504ca13546a6426589ae34720a4c3ad076e0c7425a814901fe099467c80391a8e333c1dc83b7075a0dfc1dd837d06f61264a26845b0fea1fc4459884310124dd41ac8327053602a4a3482e70cc213ac468867f0cfa137ca6c875d0bce00b40ac8521061a) (ReplayFast.packedGroup 6 0x1ae47fb8a2c8223554c93d40eda2ae028206dc37308fa1f545c98115080a10d4226844f01da09440f280db20e611f43ea87a70ea60dcc5c98115080a10d4226844f01da09440f284ed01b705bc1b9847d0faa08e4012801b020a168c8a387ab0f4e1b743a1850d022223fc48a890b131225cc06d81572b263a0a088c5a90b46006c012810502de083c13781110502155447742818b1640d40ab88f701b63a0a088c91311fa055c088426f91da155448341e5822a0c4c23e83730faa12d41f282510472079437483610f561d4c35590732216008400d807b017507961b9847d0faa08e412884b507660fa40f285b1145907960f284e9263507962dd84ed09860792128c115089a10d43ea847d06e608dc25a83b304de1a94128959b14f600942da84ec84a309bc355823708fa0dcc3ea84b5076608e408a844f089a10d45c982810f5216d42db8f1304a10a16822817f050a37d2128d0730b46009400d810504a224244768549121509461288ea11e0205dc76643178e120974a88428582ee3792140c6ab0eaa1e8c142426f846e11f41b987d5096a0fa411c8115089e11345c987ab0f4e09bc2da85b70dba009400d81050a1a150a076c28101d90a161038171004642ba0cfca0d0a8e282a076c47d06e61f540768237096a0fa411c8115086a284c0cf87a90b6e2fb42a48be6833f045423e83730faa03b411b84b507d210d44ad826e81db0454227844d086a10141b9847d0faa2e4c1408317033e2f244ad8aeb15322fdc1ba83d101b2432c42380ed04df1d54aa940eda5d21e9c5d286a717ea1c9c076419f862e0dcc23e87d5022a10d45c9837707161bec36e87110e1e4ba43d386950756067c5e385551789067e08a844d086a10140cf83db0712211c451826f050a2e842aa8b9e87130f441c4904d01b22a4a1edc7d50c6a3fda0cfc3d106ea1c9c5f18ba3209a0a140cf43ab8e222b9c2aa8ae487171f541f4873c86ef0fa43ea847d0e7a1b7438887a70d4e2fac2aa8be4862f1f5408a843506e611f411c828114260fa450685510e7a1c44504428186e611f43ea8239022a10d42b1855d141903b614280ec847308f47e6419f81da211a088c11107e904561b9847d0faa12c408a87550ea61bbc82c92eb046e2e541d9819f0f5616ec0f2c4ed098214e20cfc755228d04561b9847d0faa2e4c81d905925d608f411b8b9509620f2c1078241091a1ea497487a70b5243ac353811514220a042f3868d205e43d40f28317184a2f645628a3715fa30bc2c682390e0e055c06c819e862f0c5c1bb841908262a321bbcf651ec21d843de8ec715e6055c55a4317958e2bfc5df8b99147108e62088413158d07965a18b2316a61a0c322411586e611f43ea8b9320764164975823d046e2e5497487a70f5212c41e5824103ca045481782391426157c5f6423986ee158c50689ad0756285208ac6950472045456d8aeb15d2290c4e1887504ba229480f838a822b0a0c3938695022a2fc45e48a13174a21d41ba8111062d045608a8377978e15844fd411585061c9c34a8375022a04442b08be9174221d418bc47310a9045614187270d2a283c4f688f910ea11cc83988ab0b62217408a8a0a847327545958561165d07961b9847d0faa2e4c81d905925d608f411b8b9525d21e9c35386950f5243ac2d484b10796083c120872b0f2a00e4246846d07b60ddc34681e521ca41cc8e3823883cb1ea45ca92e90f4e1a3c87a820f0d2a11b435290eb05de0064346868f05061a9c34a85a90046009c0829073062e21442d880d50f8a186c0f2437786e61f5423e905925d64ba43d38237172a0dda215c60515850eae3de842b1ec907960f28a0286ef02c486341e588de0ddc3938111075620740f2815715121524545461b88de0ddc3938881022221741d5882d11562074431861b03ca1b5c0ab83f308262ae456485471561220623783770e4e220408a885d075620b4455881d10c6186c0f286d702ae0fcc20989ba910328a451589b30e3640d450f47c585061c9c43a88ab266a044408a89ff10ea229480f825d0e120e1c2088a670aba26e21edc46f06ee1c9c1ed87c51102298458b89df050a04447e495809103179c31b89a50822055c32f8ec887b729544e98b2507b62c3a3e2c2f10d063d9479f8359108226dc4408a61168a277c3e281570b1a2e424dbc64514b6276458983db850a0f6a341c4110826298c8178a5c8c8b0bc47b28f3f0f7a0d6441e90690d063d84347868d169d11b62368ad1159e15844de446d8c8a26dc4e089cf15b22bec52780d908da40bc2088b011396432a4e0c7011382292c57889c915ae104481780d908da2bdc1c489cba25a211a4e0c9c1149a40bc5288a23274127062088f650f7a15844e5902f13a126de5708add15be290481795b115c5191643a88a5203e19144e08ae10ac22b72322c70904ba0e1c20892d685031e9c35387a921d616a49748a1105022bf44e6856115e50a061408b4313ba2d4a140ca05050230b451a8bbb17322af2140c46f06ee19145de8ac5146e0a0420881572b0204446608fc88c8b19145cb89b70822055c35c8ec8972f2e5c2b08ab4972f0f6c1408561176528165cb8bd9151a28145ccc28107b528465088bf50ac22faa5cac757203a3ec43d38671215615fc8764b9387ba111c2584b9181b21c1c215819e852b))) (q (q (ReplayFast.packedGroup 6 0x23e448b43898d4e15541858f491a6634dc36b8389154e3d7c249868f0d1623e448b892f126e244ca96903b1f1624ac34b893c91f315546998d37154e3d7c26284e90ee20c2c7a4802700360bcc795827d26521d4476d486389d2009ca0f886d09611e8e010823701410e2647c86b50aaa0c2c7a48d331a6e1b5c26183891282257443184930f463d7a4a0c30b0aaa3e2c1c48f490dae508416680a91fe639bc1968943128a1ec44a0495d8aaa2574a96865a92bb34cc69b84c30f45218e36b896f12da1ec43a0896a871315547c5830b1e921b5c4ae83891e0a0dbc24c893f065a39bc32d80a905990e26185895d0aaa3e2c7a4838909d2009c431495da5d250843ab932887130e2419680ab1cdd0e2636b8741071123e62aa830b1e9234cc69b86d7124e23e441d891b0e76124c38788751ebd23e618586d7158212c447c88fd0d5624a43d9891e91fb13a4013831505d123e656086d711fa24a43d386dd0e7623e247ec6d70f621d04492486d88ee0bba353c6a7098221b42aa8d331a6e1b5c47e864d10e91a9e26284c10c5e0ef41d886150aaa0c2c7a486d71ebe12c4353486d8c2a15541858f491a6634dc36b8aa7135a3d7c353c49312fd1556185863510da15544ae868f0d1626dc32186a6936f1314013801b0982265c4c889390c5640fc354892504f2250412d83491e3926b626284c10e5a18bc55389a587623fe24bfc4c5098225a481f891a8d4f1a2c01c86d7098a13044c7872d0c5618bc3538aa707620ef44ca84b10f72259a4aec55512ba25fc3238649132125fe2748027098218d4262886d0aaa25744bf862b0d521a34174497f8c92265a4aec55510da18d436b88fd132e26643de898491fb131426088fd0c5524b626284c1131e40fc49048fd898a130481f86a7124a249c3d889288aab18d426284c10aaa18bc1d887408aab18d44618729007221b4013801b129e24b4347868b20361c345538279126e248c2aa825911fa25a2496c63510da1b5c4cc892d13361ed47fb8968925b21b44cc84e9125a25a40b781150d2524b636b87c113092456395874b21c91ade1e686b6922754b481d9390921318e44c9487589d22a9c18a869290db21b443a863f8c7218fa43acff310da21d247ec41b1e4121b6346886d0c6a0d9432088fc920f037474948fd8dae1cc449248f9924a1ef448f48f7aa1a384c70682f31c0521b635a8ff50d1a00e430a830b09d2009c26184c110a223bc436888111ee23b417a82ed07f623e499c8f250c2e3cba47cc4c11a42185c6a148f7861618d405780a316ba0b321c4c389127d21b64778635004e0be447680af10da028c43f48ef89823d3430b8f428e3b131426188ef12ba25b420d87b912a61c744d048ef898a130c21484230f62251c4ab896f0e3b1c7480a483b9076249a476c4c11c3e185c714488189823d6430b8f6286cb1314013801b252a1c3c307430b804e0d9418548758c721904490481d903a2662428c9390c7a24da41dc91b0f7e249240ec9970f7e25a2385c94b0f762552374c1dd23b11b5e42886d709821ba47ba425187ca0942374c6e91e161c2c2e888751efd1c2e3858933107602dc40e8f4f0d860bf47c8487590761c2c273801b004202dc40e86c310ea3fcc03d860b208e167a43ac01b004221d4163807b058a1574a9b893890eb15742a2897e903b134c7c6474380a20cb4331869e8e1720743858743110239d23a1c4c11eea02a436b470b8e1638ac6a586e91e16351c0c98179031621d47bf8ed71d5643943a1851b26b922062608f7500a213cc3858e2b0dd23c2c40e84e7004a0c34798803523ba4764a488ed690eb1c2c71586e91e1613a40ba817925e23b5a431c47d0f4e1d5c177483b8e1638aa40ec851103a3d3c05b86d6903b1c2c71586e9068e12cc4288f6505e23c2c248819110c639d440e883d10761fbc7de87790116427491d8f7f00663b5c0e790b31d552076260835906aa0cb47c986b91f1a191c40e48638dd23c2c0c88491004202a46dc92a10fea1fcc421882306b20d5403690ee90a313047ba481d8c8219244b389690c9a25aa3ecc71904f51f3622282ec8f972afc13a470b815e1c2a3e2c7c5125e103c4a347c58812101c49647aba67209e23d1cb1b156d1c2e260870a8e8713142618d471a96024a385c6d71ee91ba62608f75016a1b5e26a8db88ac325cc4bb84c3098215842a388fd25ea25c2352c7150c11057600680091f763ef40ae405580b2015429c46838766416a322caa5080e107c54d461b832e38422dbc6e1293516c629690748207167c08185a282bb074c0ae458d8a6e547429c4563a2f23dfa1e8cb1d20963a821b0c3d106c206440ca818d1bb515563ec86f48a9315f499c452182162c243b7450d983a05c2281c34101d9134617e8a81065a00047ef4473ab0e41f2236c07920ed10663a5870d0f961e2a208c59d231d08c623d8231095d0dbe1f2836f20c50fd626e8cce87b7092c186870a87a33a241b08dd5033637da1d5c70f0c110e2e80385550ac22e021c4c9430f7e25021bbc7cd20190d861b08e9b171e385a1b0ce891be50d7602a9400850315fca8b426f8a061472128c47906ba12d20f2c70704b20e1c93381e482cb0594240852083cb0d2488a416f8e1e32ba08ac37308fa1f5411c80db0dd216c43aa81150f4d055e8f184d0822b) (ReplayFast.packedGroup 6 0x13a4013801b06164494219903d04e90e2624f84a5094e082401086d7098a006c2618025127224cc48187b70f7a24f449d872b24ea1d2c292809326961e2409f871702190d8e1b2820900421b5c1c487a306c611e4a96941f07ba4e94185893912661edc1e886ab12790e261b284e9004e08dc1c443d18f6e1ef449e837712750e261b2820900421b5c00d89a5071254b4a0f937307ba1aac836830b127224f43db893287130d941b4c4e925cd082600d820886cb05bc010836b06ca26941b486b901564dcc05884e9004e006c19282ef08ee41bc21584b086d31b5c199c11506650d962738025088e113421a844f02e2127c0b786d709ce006c26180250d7202c42d1833306ca1e9c09f86dd2a010d96487890d0f7a242a185d5372a4d091e1b584e9004e08de1b182e882df05bc11b8021098a13041b489a50c5e4bac36b80270036045436993910162244c23c941f064a2e4c1f4827b06661c54976423782de008427384c5004a130412381b706e612cc4d29059046e02c4317816d06ca16641858e0c86cb245c48189370c82569a185c3051e7d091e0b784e9004e54b4174416f89d2009ca9f816e8473249c4c9956f12a505be1b9816f0472008436986d709d2009c17482ed09461aac21c83e9066508e636b844f01b605bc01284e7086a05c42278369088e1b5c00d8247020a0434305823908fa0cca123c313050905be36b84e700360094253823b046e08f40b6816f088e113c08285a301b602c409f40db89ce242c48780db0f6624420b7c0210dae091c0b7890b0da613a401382e905da1aac21c89110f66243a0b7c01b011e0094273816d02de04fe1e8813e848f006c2748027004a091c082416f89ce13a401385a308720bb206ed3951ef1029627480272a7d008635a86c3004203741c485551f1602941b28e6f065a05bc11e80b5081223d20b7c30b014a05bc0104365814a008418587a302df23f425940a582de1b0c01080dd07121554185841106ca4ca42599513014a36ca208c16f00420c2c20880ab0965104616b80210aaa1b0c06e83890536006c219906d2a2602a46d9416f804211e42aa86c31a6634dc18586d7068a2694553836510ea0fec0b792e906650d962748027062a0bb2199c33306ca26343d8898886cb1edc3de89a0866726744cf87b3130d091e21982ec841308ec0474021848e0c54123802107120a6c2aa86d70072082469b8aa7066625b41b28918841324bc01c829b09d2009c38e82ed0412259c43a825b19d5091e21f801b06160084497838905361aa438e88f7011e03743598349127e15844b487270072155433b86d709d2009c176820912ce1a4c12d85d70bea4a0ca4587510d4e3394797889b12de235c123841112d61e5c7498f2712c21bfc28987e68413131426186570d1618044b5896d202a082238ec02700364c12354c0210712037421f892f0536155436b84e9004e006c7af82f31e564a5413c82ed12d61a2c1f8871c887f10fc34783110ede008436b85f3923225b22b0c4c509821aa47d6443f8042251c1c4829b004e006c21f868d04f510fe01083890aaa1a344b3825d05631b0c79542ad85620e9c1564259a95a096412d894c81bb0c2c06e40218616008406ec5550d863d22010c6c30dae008406e814191e20f7a06ec6d70aaa124c7af8389069e008446181410f82230c7f7894b11864a2406e440980da36ca06ec555003600940858ea512e6037447f41419276254c346831f2ada264a010c55506161b5c0108d371a663d2455384931ebd00861c4830b0dae250c010837b0e32050421f90e50e961d442b0834f1e7e10244ad87b912bd15862b0868f127115863dc85f3127910fe67e84931a1d0506274802708aa10fa010c9430712008447c829b0e5a4722010c389053624ac4a1830b0dae13a4262891d128a343c4a08f3f0ee2126477a80210282147c41d8a910ac1008600d802100f525161c4829b1256250c18586d709d213142498cfd1e3a1dc47a284c30b9e2514555801b09860094260810b25ea261c2b0854112f925167a2851f128a3a5a4a1c38905360c2c36b84e9098a006c26180250e521c347e791ab208e0eb44958aa70ee21474085894309263d1474b8f1d128b145c1c2894892870a6c00d802100f6250679f8da905423c82495c0270036180c13d491d99f2124c68548f999aa2a9a41dce9919662a9a40ec54b12c51c064cf87b513390e2636183888d4f1ca427484c50ea21dc4a4445f38f7e1ee434789a08a9f122480643cb87963cfc24c8ef48797124c24a8ef2871315541858f491a6634dc36b892b07122a9c347868b1ebe23e4249892e871324ac1e5833307123fd41b243898dae0e2448e892712da0fb41efc99d0f8626221e5c92b07120f2c1d986a70aaa0c2c7a486770dae1304346883b07da0f7c1f5881d128226744b6899312a6240438084930bae17cc45087e5209a25e42a79051130125061c4892b0d1a20ec1f686d7123b23c448cc96b0f7a2592478c7bf0f82261a41dc38907961a9c2aa830b1e9219dc36b89231076246c493892111860fbc24985d70e06246447885f32512228448e87e5209924ae1c486d707d20f94492892b124e1ec4494811507120f941f489250dae24ac49387b112520f7448c8555004e006c199891704ea10a49cf8f5f25d223f2495c68f0d16)) (q (ReplayFast.packedGroup 6 0x96a040c25b0dae02040a086d704b6020411b824704b21cac2ce823d00421314261803901260ab43e18951058e097412f823912720d9c19281b907950b1e12c8f21092a101c775895b24c63ec2156c973130e156c2a088ff058e25f2155c4931e91096612c898d0f72261a12cc7c30f76267a11cc91f0f862492040c25b00421b5c040870d0472096420c9065123e1eec49442598e52091c26284c301260eb47e7423981021c3411b8247047a179c12d80210dae08e43788ce70f16116412c42398e1a1ca426284c30126439420c87510e160974790840712b21eec4af4081847a179c12d86d70102254c1e68709055a249c11c825d0c8e19444cc82830bae17dc45087e510720e1c24982aa855b091c273859f0e224192040c23d04b6091c11b80210dae139c3e08313036e19e43b1859f1296020431a928881031c0c25c84c104ba3c9479086b7037607040d881c3109a3bac7498ebf294e380c44f883709320204060808b0bee0ab43f685d91e450c4e12d86d70f823fcc48f423d84b6091c01086d70626131411e9435063b260c3e18990847b1314261872906c6260c3dd823d13290c4e12d86d70626264c3e089828627091c01084e7098a184438d859e84b7029401084c504b60c4c30883630e360d92189c247046e02944b3831d12da16744b2896106b6246c805831286b702944b3831d12da00840db803904b6091c11b84c509860d6c22c837301260964675435b814a08dc123831d12da16744b089650626096c052831d12da08dc4b2836d128e0974790802109d2009c386878b0ea2255c3e282ef06b63ea21b6c0a500421b5c38c876f0f1625ac3a587b712dd0c7605286d71232029401081b70dae1d8c12d8247046e0c747f9891a863b0c74790876f04ba251a18ec1b70cf224bc2748027037607040e1844108123bac7498e0328f21fd4421836d1e3a0c741aa437388ae114c4b68679125d096e05286d706e625b448c837304b6091c27380270036167c38891ab20ca09ea1b9c247046e02942ce89650aa22582189c55312d5096e05280210dae131412d83130e2a1e2c4b286090e9625bc3db865712d50c4e052896d00421b5c189865712310c4e4b681b70ec613147af86090e1e1cc44b5425b846e029401086d7098a096c22c83130c123ff4387836592c2155c4b5431392da0dcc48c425b846e0294274825b062610f4892431392da1b5c2748027003609d47fa896b0f6225bc1b286d484b713a42229124848f08dc12384e9014a096c189896c84b7029401086d70756096c0a9896716fe1d840db425b8dae00841d583d12b4a0294208836312ce197448d825d04b60f7a208c0a512321b5a204c67904ba0f7e4978453128d0eae36b80a512321b5c01095a5098a0dcc1d586d700425694013801b1fe650121b9c0270036195c32e94048667114c55f4247846e1b5c01082472b4a0ccc229844107be0c341b943df91e21b5a1e8cf2d0ec23c9a1b9c02106c61b5c3e081b70ec23c9c1b989831296097448f437389d20d9c1f6865d05965084a41433389d2009c1e8837306660fb432e942105d10cce01083630dae06dc3b08f2707be0ccc33c825912410f7e793802106c6245c8d5825887a31b5c01095a509d2009c00d87cb0dae0084ad284e9004e006c1b98ff5157e09f21b9c6d70f7e1d74274802706e61c02123c4e9048e08dc189c0210f1e116401387cc848f091c189437385d20d96274802725d21d5c176431387be1b5a123c237048e0c4c1b4836508a61dba1b2c36906e60fb439e871112f20d941c4c71112f2130c260838886e7254c01083631326130c260892704ba0dcc305897907134bd429f898086e7130c1b987110a390dce480801b004a25e4290890686c713141b14369804213141b4836b8e1e195c3044369804e006c8d58ff304f50d962ac89008627009c00d831306ca09f413c865d11850d96013801b1fea4a52189c23700421314199831306c71c3c308433389d2009c55f876e8627091c4c9893b09d2009c4a987091f4e097c426889f05d215844cc85d7121217da123c237004213a4013878f0e1a1e243a8845905d908de05280210dae241411b8247121a242c3e087bb121e2444386874b0f11091e0528905048e1b5a11bc0a5120a1b5c11b890d048f1f0c4854237814a241411b80210dae1314261872912161eec488823d8072024c20c42378dae139c00d84c3004a243c2d287bf121a182c8d58711020a148a104c7170a4505be013801b0e2a1f6206dcef31d8205dc74b40a589d2009c00d80a501b60dcc2598acb014a036c1b983130965036e06d80a50dae139c00d8025048e12cc10484a307ce0f740b78d3d086a113c0b88105050a243c48687b1022a24420b7c0a50412128c1ee83e707ca0ed42b0802102de036c12384b300721b5c013801b07a24dec49c823712761ec449e92e92aea197a11bc4c50036130c01284510126240c08282b48413029406d824709661b5c1b4844f0665036e05284e9004e0fa4251916b014a0fa425184e9004e21b425a40a58162082405283e906d6218c36b8025089a139c21a8171089e111c2d1801b004a08f406d8105027d08262748027046e00840b780a50412009c1f484e9283e0ba2104c209094e0f4411e88f30abe24ca052c021007205bc1b2820906c60294253838907a3) (q (ReplayFast.packedGroup 6 0x497c2bc8406883b12540bd8aa08823109c79f44078036033401f816d1956082c8b6918487f70fec601854517fd0fee2ae854b17f903a63318b7481cb03a400180e487a301442799079000647721b6c52925690dae58a91bb04150d9e00d92290cca407219fc7af1f9d0cce00d8291052e00a2189c01b228a554c3d4425d82f20972136c01b09da43ec851922c84bb467c84e405780ae0a6211dc3f903464e9c17740dd8b6a451206cc3cd067d008611d83d08037006c27484c50982036431a86c70d7a1b440db862b04ba037414d83130042054c428826d11de0bf447680af014621fc86f426d80361b1c06c863504ba131426086bd0c56037414d83131ffa26144cb855312e9097606c8635098a130400d86bd0c561b1c12e826d0c8e19044c7426d80361b1c12e81b70da21af406c8333080e0d9c31c88ef06d6248420282fb04da24d21b3c01b0fae13a4273836700721ca419984070e2643943ad84110d8e097406c8635098a130435e862b036e248c4c78679126e10ec136436b80361f5c27484e706ce00e4394871321ca1d6c35e836d01b10cce06c801b0fba1b1c12e83fb0822107c1e6836b0c720ccc490441180361b1c12e87d701b218d426284c10d7a18ac4848998880f006c363825d01b218d426284c10d7a18ac4a68639129d0fee31a897f0c72259a1b6c3fb11010dae383801b0fba0d9c06c8635098a130435e862b0d8e097420381b7130a25fc4c788950bde1ada199c36701b218d4199860d0821037606c80dd0c9219044cb40dd924a18f449140d980361b2c06c84c10a75036620e836b041e00e400d84e909ce130436586c70d7a1b4405480af1a6e3dbc7c081b71f163d247378e2500fe01440ee836d065a0bf495887fb01b211cc24885691d4a03747af436b80361b2c00d84c11ede0dac3ca879f1f161b1c36880a9036e3d243a18e6e883b006c20e84c10d9602d429d441d9e0a1b2c00d441783261ba2208c4110aa215144b8441192fa14fc4b943df8a560f7a204cf6b09aa36ba203c9950c72266a1efc051212d0f46226858887570ecc88343a3831a05ec7424389889e4baa1c3c1ad29d10dce830932286db48ec47581dd1e2d0c5e1e7831686d7139c19985b886d301e49c543678fa2006a1b2c2fb1e0d0d8e1da83c1095d0d6e7b08f1b25ba2dba19fc41f21950cce27384c3098214d418ec539024a16f218dc47f26510c4e31f892d0c86265a163c74708ca10341f942af851254c2156c3cf055d0aae275926883730c140dc415d82f20572138c4c31191097e1ea8a7884b711f4292425988462f0a123c4ef27dd08f62b993e481bf00cc06f423587ce08d211cc3e9067d08de20b90108413141c54141ef8b8e53520f2c033233506e6019945082df00cca1b4141834a07ba06fc30528a5036625d84e4814b065473e408182e20922013c3cf03c900960f08eb680431964346827102a5006e36b8021004e05d40a0808102de006c0128247036e02944d087611d42147c0dc40a582821b5c01280df004e05d400d824702de02943da8953083a082448080d91d32117c1fc823c84130504012838925f1037e01381750282009400d824702de029401086d712da251c0db87611d42036406f88fb0c162582012c209003705bc0a0802702ea006c0128236810305bc0a0802702ea006c0128081046f043430581048103029411c8237128e25b40a0802702ea008436b84c50986091cad2845f202a1c444b0858f010108e60a0802702ea0084273870d0e9624543c483ad28e108de0a0802702ea0084273801b004a05bc11b860b0b4a043411c802702ea006c0b78025028208dc305810d09ce16944a9897901be3a842c58988846f08dc0138175028205bc00d8025020a091c0108239847206da123c4e709861694388852284731b5c3b08027084a05bc0ba80a50042453c1238463056a3c0418d8499202508de013817502de006c0128105014a24044a9821d01b2107474c8e8b08be40749a590f5047905be8d58141814a050436b816f0be5050636b814102df1b5c0b7823906f61c6448a825906f61c6448a80a5046e1b5a11cc02702ea029436b801b004a1304104810d020a1c5c9cd881d04b21cac3a5803921c908de4b787b712c908262618209046e08e2123c02702ea139c012823d02e24d2c80e423980421e3c0138175003608e4010878f004e05d42738025252d08f60ba801b04734acc09f4237804e05d427385a0837325ec06f895482df009c05286d712d605d4273801b004a09644c3872b0e9600e487287170e321684086897712a2162c040c0df1d41009e36b84e9098a009c2618237048e096c040823d037205042ce82590e561d2c01c9283012643940b782bf055906e601086d7047a08e426286090e2a06e211cc239047a020412d82370dae009c00d827b04fa097c0a087c3098a130481f8459063a26141b3863705563d7a12fc2390102009c00d827d04f608f412d8247046e1b5c274825f0b3a116412c874b25d20d9c156c3cb24c6452a12fc4c50982020400d8239004e09ec81f823d132e26442eb89510e12095412d899d0d6e213444f863f0bed08e611e823884bb13141b5423d86d202061238237010208f43b781c1074508f6040823984b608dc01086d7047a08e438c903104b108f62748027066508e636b81b98282) (ReplayFast.packedGroup 6 0x504760493385f20bf47b0492f8a02167a496c2a3249124ae17e804f010d24a68688f6105fa3852137d1bf04de041a426c84d2381013e3fa804f0fd9249e2a48588924b0be489e8088847f3f74106419785f200cc0cb823e86770cec590416f83321d8485f816f0fe6138ca304923837615e41fc8881264219cc91649218b9e05bc27192be8f8b149c7bc431b8636433a001c187082a000c3e2491f807a240a212c32d05f21fec400906910864af42128354923b12ec43f48e7806a239a48dc91b2b2e3d6a48dc19d1d751cbe39791a886a33f741a84919a482022248bc1ab11fd0036181800d0829013e42188bd1f7a013a48ac2fd249d244e044890d122305e473f8ec4921f39a47ac89071d9524366fa8e7f1de9242e17b82fd1c052426066943d0aa9241e98387ed1bfd00960128094920b172c480c4f70ae205ec4804903858a54ba480c7cd27c123fe7ff8cab27f2082a47ec0011fa521fe43f88ea8a0f141c28481708b5716ac43a47d189ee00b43e845ab91b216ac91a4263854617bc13148fba5ee50947f548f58bf600cc8d08820821b408c47a810c887b067499e843c91f307749e148f7831a26aa47acfed020923ce016931491e32c549914831a0924dc2006c00d106123be7c085ef1e5123b60e993e091930b7c16b94e10981215617e82a324d9156e28d85190ab511d617d8f5c809f0bf4331832d09f229c42688fd311b223ac91a86190d3a0a0c998804f08ea2152463d36d0991227e019955c90ff200c1af47a58aa216520c1c18310fe37720c1c17f1c6e060c6f64755aafe1e943aa84c09017202c35347ad8f5a2ec4abd48959c36213682492a687170e2c42648818346524a43fcead030e3a1a397c65b0e230c6cabe41f99dee07e236ad22f0e211556a77855484db15cc136466782f24fc2281c6d51df910ee397843a88e713ac2394429a9e6140a013c429004d096e1ee825a8bff17fc333487580fe2d4226fc04309bd17e617c85f88caf195c89a486d8f5e5692281d4070a05162e66a858a86bf01fc1af48638dc214e242dc6df0dda1e3231ed3ed0c7a2cca428c499269d20562cf81031029213698189e6907720ec7368f0303a63b3a41dc0251caa075472648398a664c222a4c57b0a9120de21c9328906b2d543d987bd16ad2076461905f04ed203e00b93e28e431d04390464587565262206c645150a2a3c2068a8687432d541d08b44891312241894423a94642445668ac8883f2c6494e8c270f6a300a209c72f2771103e207957717dd103e207841f08262f6a207cbc7081a2f3212cc80f16ca09645e8840f17bd106e40e842317aa106c60244238852108c5e6481d96c62e2420f8b72901f12345e58b648fb31f6459947e5807e069c04747dd89b23caa3eccb470f6a2d22052c765014a12540e794c5085d1f5e98780888fa3011c20b43378fe6222c41187ed10f2064c0ee84f7066e4eda3e6c821103e20447de92ba8f9707740ca90f3247a207a3e2c00723b11efe01d87128f73077487947a98ba204d422d47a3892247fa3cbc3b1095d1dc69039370866f481c19b438fa27e022a165c38f05951d6e17f82f51e7d1d6628a851110b51d5e14582ca87030e0c8f6437b87020dec1dd83ad29d500960ee80248e9f12642e982288e8700cc0c5919923bd1c760c9926e88630e0c2184713819a00a2388cd7f033a360a385c30505fa3cfa383c1871b19093618c824c8e030ccc31946ff9ef206747af46fda0023b42378c1cf03a642cc76946d783221b5a374c19303163ab2371c19702fe056c7b046d783163a7236ac19303223da2359d2550a3646f22aac6c127560ff49f941298aea4ce2065c3950086092c338830d224a0f6c9a2934307ee0cec2aa915f0196045c09381288d5f15bca114669802e3d0231fc6690c7d199e33394148d5719ac18a932c868712241a146a9aa1207c476946a7870a065c072468da97205ca33cc1cf22e119be0ce948682cf059c014466d81a605ca332c007220519666cc85ef1b69195e2228a768c7f15f4260463d86922ea229fc05b0a7d18e684591ef21f918de0ca938e84070f1c1e082030b8118ae2bc84e48c2319ac18a947e8c1b15e4292460b8ae6428c276866f037e19b493046098ce213b2300c5190a3643e22fdc49127a117d62c78f4f092a3cfa147c3b1051d17ce18483f926ad0f5675f90d71e41097e1ea883504bd17663b490b48b6b16f49ce85b88b4b1244a09458f892245321aed1550a49006e00d835c8b17006c2fd458980362c422b0c01b1719156e00d8b408223006c088455780362a522aac01b0dc50a3e00d828e824f006c09345458036203a145c01b0515045e00d81168a83006c960426b803609aa264c01b099114fe00d86fc8a57006c35740ef803603ba293c01b241d149600d90c08a43006c8ea451d8036421a277c01b0e9d13b600d927289d3006c91044e780363f42133c01b04cd139600d8fd8898b006c83944c38036149a260c01b09d912e600d8fb28053006c01444b1830e3ada175c3f7067a0baa253c30d21b912962bf94972155127e242904f068911ce3ac82ec88cb222440480e488c704dc7454447a40a03b221fc02d1be910f60ce915a814f04f405342178cd60bba109c1e109ee061c8ec42118422086c10b8213136910ee38d9120886715bc463442b837e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c0e981771346127c4d449c389f2366475f8e93138305dc4dd42f38166270417981391396270c79f49cb8062011c15091ac93873a5c27c818d1d8226ee09c89bb24310bce6d482f3026a36844dbc9ab1b190bce6be8d7905e626da4e0c9ad1e3a3c844d58ebe937b365c6ca89ab1b110e961d287190e3e4f4a4ddc55112ad26de248832d09f2074c69c49ad827204d46bd48f7826a23da4d0c491065a26ac2af934e8ff31fe4457c9a11cde22bc4d0c0af016626842418db31e923d7c09c89ab27b23b424d5c49103a605ec4d649a1815e4f640598483135647440ba81bf134213646c68da91b02074c2488135135926ae24180b3134213e419684d91b1a36a44d58db4935b44bc91a49ab85f626960e995229207172c9f847f98ff239bc457c0af12e91fe605980af115e3cac7a487f91b6522be1668903115e268426982a309b2083c6d6956b270e13940a58d811b6215e409a81dd040a26f2481c8af1342098c48149a189b236824cfc4d31e8526762698f2493270774ac291e5270125d626c8d74920713646da48c79e5622be26c8d98898f4ad4463908e88af38841b28457098d1f2610780ba8c73172c3e4445788ae083c31c80ba8e0b38347138e23132638aa328c7950c97073c85e46398d9e115c4c046138e0a184c83644579ba222bc98c88af08ae423c01e8903058a02dc365864b0ca2083c8458639096625d222bc8af058a00f44ce832d1c4e198c22b8e232b0a20043ff8843117a224c89591651c3e091c7158e130eea379222bc6950d9615cc12584e909820aac093853920a21b848fd91490f16115c22c906c933b02dc7064953a56a423c02c86ea915f00f434a92e3256a423c25b84c9167e016484792b5041e1a542f0c52d0bc11f2624c87310f321f2244ccb3f0dd712dc01484c90a1217862b984b70dd61304a6b85e107620ef4146922d258612e4a4a45ad860e254a263c365098e083c05d86cf1301131e1b280b71ba216b436185ad1c1a226419684f9256a423c3658b3f0c2a187c4ce899f1c82131c71c9585243622ba263c4f919060cb4276852d245a198434e921f117e37ac42281b1098e3d824cfc66305ee1a7445f884526ea38aa4cec32d09f23824331869d133a22fc4228803225648d4a478e00913338342d68e031c4e387c17b832d113212644c3c6cb1c5516b62d68dd084c70a8c17b826300022a022d6c6952a86261c2d6803b25c6262695a908f26da26222d6c4f91c3e4ad4294938709ca388c2bc85cb0b59261eaa186951c3e423c02c936d0c2a261c3df8e0d1337389c4cd8de4933b38246f0899b8cc6487a4c3ce251c1a380ca538e2704c70a8c19682f704c5245e2bc89168b5b376471185ad1bc91fe60239173027200c415087f886cb07cc78080b11c4207ce4c381f306ca37d22abd1490aae43d21b2ce550d9602bc05986c31de61e04241832d1b263c2c77a917307960d9453947819dd6364c4f78f068617452487a871704ff400c2a7422fa9623bfa0f9c0b1130e37443618987016a266401c80b90d962cfc1858d73008e389c7158e0d0cc60cb4074869f0c2a1e543cc92d1099e132c7118015003e14b485e84ed045e07cc916914921ea09fc8f185dd2132155a185cd73008e3834701830b0f0126666b9899789aa387a4cac4d51c5906067a78f3f1b1635f46d285c90301153e2a785ba93270cb43319458932314e451649859c562614706498f89a63daa4c3c9871bea02bc4bc498d89b2364a4a9d0fb12a526269c384c8930f02c44c149858926384a4c1c0b51303389426c8d72909b1724426426395020d4c0048263107925fe0da897da2921464136497b9ef213646d749799b26224626c8f048a9f153c2dc463d8c7a22424bbd36d0f7d25d62fa8bfa92e3073c0e990b31d7d20be2bc897084c720bc13149738a2e52da180d2d5060125c60d785a2849b0704126496f9ee60144739446583a65112001c1d300050e1628b8385026a1192327d18d0c9e4d224b6c201067a3faa36ad00103e21b524b5cc531aee314440b8d848b573ef42d5489192d62d6a3c0c2a115011a4e811813a8c3b224430e410f84960c4433586110d261e04087496ba4022dca4b4c139026e3a42454c4830ce21494125830f273211ca310c621259245f22c5c3150c22162c54b88a892cf4ca432d84e508fe469a393c8471d691c968b4822482531844272867502511a8639287270d4125963bb856092c706146c649618a32257e28d856092bb05d40e185f504590b0e1258675061a0b0c0e846c18cea425436093cc92b706ec8a44959828236324abc1d323ce48524aac1791dad254e8b3936920d9202e8538133101525461e193f6823f056c09d8335023e082a4a7c6df1e1d204681185370b0205b2206c7ef10224ff492c440b88161a2420646ed8dda45ea4a6c305127110f6182843c92971644904929888cb063c23294b49293403c3b3875f23ed251e2bf84e4928b073c7e149438ad25532161c2c30df125069058e58927f12f48fb493da64213ac409493ba0e21fb222eccd5062a19ac35583f905da008c1278253068a4dcc1e083af090a4ea43c1845d0d2522d6a8c832d116a2114895487f8afe547a25dc4bb0ad221fa49cc88d09c610f249bc7690fea1fcc459888b1abe450a40bc04f122906060c081e101824a9c40b91f0926b) (ReplayFast.packedGroup 6 0x54cc18d9339223a1c1c32b80d50d8e2eda26ec4cb09ba13643e244dd899602d42938dae8997083c048800f032e02d423c8db5188e310c0cd82fd009e129e2c380890daa1c1a23cc02d09b209fe69a847883370d1c6d78c450f2e00cc4bf8d80832f02d426586c30122083c21380b5001e132c31a825509f209fc05c8da11e9600b433180bf20023b040c3950903361fb43f983f11f7a222c80b8197064e129c79f40bf805a011c67b8cfb0b0e13e474b953b033202fa13fc4dd01723d2c7a286cb12fe3d3c2b986951d2e037c79f81bb12b6168c3c2827e8bfb1b042fe90948b5713e42d5445da6761172203c1a7080d13de01a950a804b13dc01241a5834a248a3e3c5cd0f8d186e7f7861a900b0c449d747ab868e2dea328c581110102960ca80a48c0b13e443a44cb81720d7a074c67701d2134c69a8ea5006611e20c0c24b0cd6149c32d83110c7e09c469487110f5503a668f8d1b102e3a7a007c42708ae060405a898313322cfc3618c731ae6389c8b980e90ff6185483484cf0996546400f852d1c2619d418681f128ba003c37c86052319060605c8e0c801f376409b802f0cc631c463a85872a6a13e403f8de5027e15bc0078180897712ec8b984d90ff61fbc0a18650897720146e48dbf1b9a12ec6e14805865a13e403f84d31b7a36ec6e088d10ad229c426880050c762162371c70b214d192e2778788822f045c03245438a86480c085427984f2467413e419b830e24eca8440e3a2f23e02007c76903361654442888910ae202400780e28be752ec27585f288df0e94782442782fe192c23786c31dd600d436784268c9705fc4bc817f08de3bac05b8f052a8e3bca237c17f1be90f3e7bc95471e4d05fe05c83cf02fe02d4237832d09f2192c01a82f509421b0c3cb464b9b3200b4371446f9c0635cc4f786c31c4d05fe1e780b902fe02d47068da11e3a3d1423786c31e9511be016950b13490f3e1e780b51302231c17a832d09f2551c2508db287eb1fb45348f6e879f02e405a835f919636820f9c4d91ef1065e3b486af0ade1e9205fc137010a09a43f687f11f7a1fac404901700de038c1978331079e02fc7e341818cc6145c27c82190ade2014404880d06be41c443b8889097e12f423789490b2905fe0bf81970d9e06040f98eeb006a1b0c21341818d8607cc05c864b036a06040f984f907ea27bc0db43f587ea3d2c3e787ed1f7a41540e790b312fa4b920c0c02d0301192e36180b50c9625ae01a879691a3368c6e08c4d189624aa3cbcda11886311c4958db4832f05fc0f9879712d63c1426c819711a2230c01d869519a63bcc17a82a309a62a0477f8045256a1bac84748d1832e1a546c888d1133b00ec4c44197aae6065c01a842692d73c1426c88f7816e364a3cbc1f301721e5c3ee88cb05ea544c90b48cb89b23d223cbc7970c9602d4461cda11b660bd419684f90546492429384e51b6215e40f08d8c8eb71d6c6d947978c9600d405a8da10f2e316462a892b1b991e5e1318db48eb7134c6d6469f933e3d22325c0b51b31186e4619289021105fe0bf861b0d3e192c6c08e931d2e27bc3618ea68c9707cc634869f02fe192c09b86e313963bcc3ad8f4b0a4e19ac7a38fb909aa3b049cc8f428eb704dc4e584f906061f3c3fa87ed11663ef482a81cf0d963d3c06f940d1e7e1d740dd815b21ea4b92371c6c30301192e0f9869f0c3605fc6348da10c961b0c6da464ba63e1fd43f688bd1f7a13e446c85ab246a1e54325896a8d3f1b3c0bf461b8c3602d4745461b83e605fc05b80b50d86124e01984279de63c1c6688ccd1255065e7748a711ddd06066748ce51e3a24ac796417f884e1a7c0bf8f2b1d4a36cc09b89cb1e9105fe34f842703e605fc26c8d7b2a8e35f20bfc4d903e6109c34f86e3032e364c1668181037652740bf8da105460bd418a8a528303297c3ad861b0fea210c0c0832d29f5060629384e50af21b1c0c041979b2a36441968197266e52746cd817f258a36220cbcd97032e124c3638d9e8dc7136401984f90f2e29d46d3832d05460bd49248353039e20f437191a08f2f36546ce8c3f187624aa34fc69f084e136405c8d928d3f02e4782465189aa3e5a213c0b7084e02d478281f309f23bcc19682a30a16098c9248f070a4e13942bc883a88f334c44958f88884f02d47754411933a3caa1d2c4d31dfd0bce182808a81b70d9422b87f9041e02bc06d81af0af20bcc21591fd2146232a179c0b3041e052c17983a50272272c2088e96874b02cc107814b05e6435c107814b035e0e946c088f71b51104686b81af074a23dc79f42f38af226b417980471e3a0cb48b988010ffe22f441184d51e4a4bec36586611e6212642ea91650d3e08ac3288f2885e726b40d786951b2a35ec19690d71b2a083c6cb8491031a26bc4d4937308f21e5a06dc7f9015e13e410780db007e06fc059837b05e6109c09c89cb138626f420849c381663b024dec13902f6255c2ea89a58d963d3a213c0af01b600fc4de8427065a497c17884f91b1a26946d449bd81663682179d25f05e202cc1798f1d065a45cc400884326ea1b2c79842f3816606fc01f84271b2a36240e992350ffe208c6cb89bd27c204ac2e5937f04da366a06dc4f901660bcc4e189cd0272272c74b820f1d82036c4dd49cd841e052c6d08d81065a070c34a81351b1a)) (q (ReplayFast.packedGroup 6 0xadc99083f90fda0c9c27586731f7a025c04c8045057e03120ebd29b1b0102661938097013201140e784cf27aa05cc14a838d101d03a6a39851f0296020c0e694df134e1564536406180860c246d580610a760afc8b385e71b520c1404487f511661a043b48dae80c3092c0218713060e3c4459f806101d20afc62b82b281d3010c183947501d1047e26c86cf00ca00b4023817f09f2047c8ed8ed0823f075c367809100ca34cc087824b060e05fc0168047001e13e42bc8f11023e3d7c0c8921323b23e040e790bd0da204420ebc4d90d9e05fc09c8065005a011c087825509f234c469a8f790326174492d826b02821fb43f881db03ae3ef43f5901700de0cbc12f426b82721744882410f84d61b3c19886cf021e09ac032817f09f209d40e98ebf14ea3b4219ac1c112f909d6016804720aa47643fd81790fde1f3c75f410f821e003c04882750d9e0cd4087817f04d6019426c8f5f1f12064429392131f010cd61358065005a52a404384d90fea3d7c45986d129b23e3213ad4ef023d043e135810f066a0cc4032826b005a011c0bf800f09f209d41ce91d903a63b4219ac10f02fe09ac032800f09f20e7419a802d008e13e48ec81d31d7e3b3427b86cd1dad0e76041819307350cd636481391ef611e4769410f84d61b3c198810f066a09ac0bf8065001e13e41ce83fc821f1b3c087826a87fb00b4023842523b20c9c0e785f2866b09ac007809106121b3c087c10f06631b249ac410f82fe09ac09c8065005a011c27c94a908ba021c19783310fda1fc43f984d91f7a1fac4458f791a6234d47958f5f0dfe4ddc087806e86130c241fc8813035213ac8d882ed00320cd2087c5d1054a10f4ac8810f2969047e0d8813b023e034c136411f823e4d8a19ac309019a204ca3683fd03520fe42758581066a05ac91c82ed078e493223cc5d1027d117625083030fb9109680b954f202e12843fd83030fde41f474a43d987b20222210c191060a1d8c84242f3832240ac179431b8d9e36ca14bc5d10a3e052c6c081352acd0a4e05e949084d71b3c13580b71b6509ae3648065016e09aa13ac66314ea3c9caa48ebe84d7366453a8db482ff003c0bf86cf1e090696033822e82ff136400788f680cb02cc032414f89b237a208bc1170e25019636780648283479c82a413f82fa255a087c5150a2217ac7e5406583d60192074c043060e092c83687131e22513a032c0b7016635ca007c0b9041e0244087808302fe03a42c38065001e13e434a9193028200b480b87fb0fde0214079808301221a5448d845d027d050605a8141041e02440878083017205fc0748065001e1a548bc80f31b01050600780b51b6103ce02183112652196c125872f08fe1c443018613068a4fa413a83c307620a4c2a0826b019e03cc210410f80ca02c408784d90d863892087c0b1016a35ca074c0650d86083c0488365016a03a4087897b01220194107808302fe464c0a784d509b234dc7b786c702823e344268ed0829f0244032820f010605fc8c98c491b661b1c2698db91b5a21344ac410f80ca1b0c34a809100ca083c1b2808302fe003c05a80b912f619ac1888cbb2652196c12591d308fe0c6c1a285ff07860f141d8814f021e181c39f915525f654e2074c0b500ca003c6d884d90d863e02032c0b100c902fe74989ef1d2d01960db820f012205fc05a800f09f2019431a80b908f203a40a48047005a12ac2b485c3042610f40d284cb04aa0a5c05f41a58dc63cfc6848d0d009d03a623c80b900ca083c048817f016a003c27c842501d200b425584bb0d960694265c32d05fa12820d2c20f012205fc67e8f4f034a172444a8ec08977348c693892b1e8912ae6978d2b12563d1a074cc451b5e31242fe80e8884b11e405c8065016a13e43858425214e12843fa832d11663cfca6c89a4884b1c2c27c8c47188636a46d08797009e0cb40008089084a025a23cc0b900ca02d40078d73008e1b2c3824065841e02440bf80b500ca02e44c0814908f20d7a14bc93d1d8107ae26c8e248293132c6d04065841e024405a869506ca02e414b80650da6083c048817f016a1dfc255814880cb02d4107809106ca02e414b8657029207ac26e80651d724df45989262852f36bc23c8f4483d702d4107809106ca02e438581490cae05fc0f5847919fa3cfc483893483d731246d48da102820cb46c689630e6505260748479119503a63cb80331b01019605c86570122083c1b2817f016a003c07484dd0086052403284bb1e890196107809101d206840bf80430af23ae49be926303d61d443bb851904961c4c03283c5052e1be48e385e714e2046c6d046578122083c1b280b5001e36c423c80b91e8d15c674b80df1e9d03a6074869e89bb13742b88b2c89bb024434f891d121d003e058800e83370cb433188d90cfe18641aa927f11c21e720cbc66b09d2139c40240d58cc61a72007c0d50d86083c048800f032e0cb421380b509f2066c2659173005a12843fd859905fa1fbc35444cb868e36d43cb866309a200cc446829b299a36020cdc20f0122003c0cb80b5033645cc01687fb0fde4c7c0db40d5841e02440078197065a109c05a84f90996137406a9173005a136425087fb05f21fbc7af950903e23b4206ac34701221a546d98c49188a134c33593290496196c18884e91b5a4bec138951d23a6) (ReplayFast.packedGroup 6 0x3a42e8832d0d2a047c01d827f0006550c70f908f256a19ac25b84c92a3a1b1c12640038ba203a4062819300061044aa383f511cd000e0c9803b065a1a5402c936d0e261b1c0018ebf10a23cc2001c4f905ea551c0018ed08507077499f427f8d8603a20ebc1930ba20774ac2858303ae1ffc4119206849b38ac6f284991199075e27c81dd10625612074c04103ae1dac0eb8041049a03a405793db1b5d03a612681d70106010407480af1b5d09360eb80c5008222d4057803f1b5206f495941d7818a0104030800f03ae06dc12680430122115c19684f905fa29c426882950bce0a6c35080d50c2a18ec13f8f791a6234dc04c93e9009e244a13fc65f0d9646ac87e424d8122115c12f803b049a34ec7bd8f2d0de200d417a92350ff61fbc0a09385011509360488457065a13e44858a7109a20a5406a824d0c763cac01a827e849b024422b82b309a213e4196890b052a03541418615053629c42f3825f0076035c31a824d0cbe0ab401c86cb23560704048814112fa20ec10292b1148212644aa42b3897600d47934295917222fc45e87ef108a4a7c9258088849b18d4268829b14e2179c485832d01ae13e4192824d01aa1854141865f055a1b2c3b7858f09662d82126c32d09f222e445f88bd0fde211494f927112e209320ebc0c50082018434a81d702920a5471382b325c6423c02c936d0c2a1efc4cd42b3916a1d24709429580c2010406281d70292010c2e8869504ea092c14a830d27d2193c162908f26cd0a5619685991ec21de424887ed119a3ef47698fd3008a1c4a13ac2fd04e905260a48d7283af0314020806104be075c1318e271e5a551c7c44263921609d470182631c49075e0308041018a097c27c82951a76389c69f8f2d041a1fb40eb8fbd1f763e0c47588db1ee256347694295921609d414a88ad28ca261a14acc7318ee13e47de8fbb10f616ac47588db1c46387cac68de484eb0cb427c87790fea1fb445e8fbd0d420354475804f0c2a423c68d425f9ae625ac6cc416b819a06a41fc91b10e9a0f1c1e0816a818b03140208061043302bc6d040c580c2010406282191b4200ec7a28cfd001e1a54361825e8433018470680c500c21a54048821901e719ac18880f30496474c9a481968433018427c8f1d006a49643f6866b1f7a3eec46d8ec103ae139c7a341d78fe6208c3f68879032617440ee87710b0503160308041001e1a5404880c508ae075c0218da119fa3d2c7a280991d82086412fcf4909a6254c7a1421999fa33e42fe870b1e7e09744838f431e8e247c46780eb12f9075e67c80911b423d2c78e8f45007629d49388f490fea1fb445981411d8205e44748f4712fa1b2c0e08f4f29b23cfa0a0d3b121663ae406681ab07fe25f41b540c580c23834030817f00c217440a08f4b127a03120a0c061028205fe7a58ec10cc655220a0c5d100c2010467c8da119fa3d2c78e866314ea49c47a487ed0282250c0288f472b1a3d0a0a0cf1d006a064c27c841723b212ac09fc1cf0afe51dc062c94d1e7d026675c81ab28dd01060078041013213643618f048133003c02080611de645cc3fd880720d202646fa809106ca019c78387812a323bd457c93eb1d16086475b404181221364062814102fe010405f86c3115d02fe3618f7880830504062817f23a205d41908041017e45cc3ff88230272019c00784f90ba204fc31b943f04be052c0eb83870d8e3b5a12fc3230fca3b120bfc141017e45cc3ff88230272272c062809900ce003c27c80e91e4e174409f86371d7e3c840d6832302963a4c28f818f2965050605f91731002210c06284f9028205fc13a825f0906439c9f58ea102ea26ec766425f8272031405f91731002210c0a0817f04ea0cb427c824d27b2097c4d589c11d3109d61968af927b6093212fcec522563b4a126cf7b22563d6a0bfc141017e45cc3ff882302720314033800f09f2161c2e8813f0c6e05fc0a5851f03ae4facab38e8083af161c28f85d12ace3a620bfcaf9246e3b120a0c0bf0272272c062809909f23cb40748f270ba222d409f83d4817f13640308f490d86018426c8f49018a04e4033800f1e9602fc0a08f4509061b2c7a785f502af12cc2ea93db029628620a0c0611e9602fc09c8067001e13e42c385d1027e3b049f58f3f032a484c0a08f47039e49740a5851f2a76288205fc1390132018427c8f1d01d23d142e8813f1d82435c79f8195070a484c0a080bf2aa23d1a08fc061001e043e04880ba81d302442c380da818b02440338061001e02ea04cc06700c2024400780830175019624c826a80c3003c05b80e90296031431a8061023e01940bf8d81026a1b446dc85d50e6228bc9448bb723f60262074c0c50c6a018408f810f016e1a542698dad26da31240218c450d9203a4183804326aa070412683950c9e25f415d810d02ad03a693583710b59031605b811f063502666c08db1012f062c83e81dd0fe6208c9c0406180c202dc08f86c91b690186030806502fe02dc087811f0cc636bcaa4888d1b1a36a449e84d3012e36b2030c061016e047c6d986c51b6901863318061016e047c6d7811f016e01940bf95491b19018608783070cc60244007806502fe02dc08f80611b5e03a40eb8097056e1fb41938fbd1f8236b204bc00f00ca05fc05b810f023e092c1838f11188a13e434a80e903ae))) (q (q (ReplayFast.packedGroup 6 0x349ac8db48083000c7c7400d81220104030813f059e075c0bc80b719fa00340ed95290e1619c40658b2109da4b2a0edc17904ba02247a187ed211e23a47a386a309d90036030813f059e075c05b8cfd03a63d142e883d10ade003c2198f43087a04ac74b805925163cfc01d807b1e920a6c00680cb1e3900362f7800c83af04fc02080b71d8104fe041809101761afc030c04100063b547a68061016e36da030c179000604e401680850fe6208c23284d90baa3e2c3658f928083075c306813f008202dc7a2404180c2075c02081930b0e01840eb8c6924b21fcc445824d2a7648cc0ed424d816e04fa020c2550082482c74b413f8106024409f86bf0175086635c8ea4827f000c6db8f4d09b21b3c7c540a5a056022204ac969026a361a030c06103ae04fc05b8cfd012a02647a24095816e33f401d82cf019a17440c9893d1e7e1c2c21e877909b6159c2b487f50fda1fcc7a3886b1f7a208c0528f4f0f3e462c2de8125039e07f41138095058204ac022807a827f075c030803b059e024405b813f02823d1209fcf1d2a5217440c9813f1e9217bc427876103b71af47a7413f8ba249c43f688791f7a4a2c7a18283247604fc7a341d780c2000c05b8f4c80c3020c04880610175047e26c8f8a80c31afc03040f389aa3dca030c0030d9e013e7c584d91b6d01060c985d1026a41f428b82690fe6208c445822d044e25cc9198597079a1adc0ed9020801f074c206882108c900167ed8778800701040018091000a0d940418427023e00f400786951e024c6478284d313123bfa020c0410122000c002836501060862020c003012200141b28083084e018434a80f30006024400283650106109c020800f0d2a364c0eb8f01009e11bc02182ba809f142c0418f0719a633346688ccf009e022404c85fd1219001608f80af0009047e0018041001e364a002c0030122109c0028061001e1a54125824d0cd60c4432d953323a608540628345078a0ec408f803d25850866030800f043109360078003000a018410cce8b092637d2002c00500060104007819b815e364a03fc05912ed00160018091084e018434a80f3001e000c0eb80051d6e37d42b7850b030e02243f686051e0d0016007800303ae0244213824b008624f438980451bea161c27c807f0a163f4c3fd88010fde41a442188bd0112021c0ce8efb000a066c331907a83af003c00180611de505fe18a866b211e1b0c25b92452a66433a06ac57f01aa47f20a4c0cd236a0d141e1828e81b7174409a8a2081ab0b7c26040038082024400180d5010608640a4817f026a075c2c380db23a2120c05781af136e36a210cc0d5015e010400180d50292075c2c380830122036c241817f026a1fe46d4818d1356264c6c68db1035e1b2c2ab41d781aa000c020800f015e0a5c6d741819b5e06246d8417f815e36020a4c06101aa010410c40d581aa06042938091001e010406a814908ae05fc196818103ae062c4c9824d09f21b0c7c084d31eda4ad4811809126de233c2bc8f2910760bd4496424d8a4e36c20ebc18101aa000c0eb85271d45075e001817f01aa561440088830d863a9431c86c71d5506060bf80910292115c06a8003008201840078695056a36bc7508d2513263ddc36183cf007a06020bfc14901aa01847a2817f0a4e3d1a0bfc0910292115c03080031d2e062c09a8f4501aa172c33391eb1d8201442bc936f1e85052606a85d1029205fc09a818904ea116c71189471bc905fe0a480d5000637640eb8ea30cd613042bf8e8103a648d420687fa8293174406a800300c2383474b92bf01c3159c27240d5800602440bf80d50b0e115c0a48135036e062c019832d09f20bf448a8b1f052a1fc400386a1101203841ba8816829332c47538cb514e2013c49582fd09a2179c0158c6901120a6c0c8908b1d3103560bf8003001e024415a80d508ae3a846938d23102e3dea06ac17f065a000c020806109f21a540a4824d0a2e09d4713825f25c6098c8478059007a185425b80d5005222e445f80bd100e200c47e910284eb00cc94d87ed0fe23ef440486651fa5097e19684f9012209d413f952b1fa6097c3fd427fa11e185406a88b904bf43149198986849b3a9c13a8dd88293052412f417f80060104030800f0d2a368467e8f4b1c1a3a5c019818b010a1fcc41195631e8e05fc7a2824d0d963d2453a84d31e3a3d0c01e908f00b2178495a424d80c2000c74b8033031602143f98823026a15c47a78f3f0baa1194113948f1d8105fe03080031d2e062c0198f4b010a1fcc41195631e8e222c3f88809026a17440bf910312e6089c2bf80bd29223cfa0c4c517031e04d48f48001800204d49a040e9826a40a4a1f40c5a92a0d141df83af0299000e0078091018a03a4001832304fe235c12687f91eb63b340c489a0849b03a400188d7018a0c8c1968041001e161c2e88189015e36a46c68491269d000e07480610d2a024407982b300760314074800304fe024422b800f079e0b14156852704990b16159803b04fe003c34a82bba11e016444c92b4856703a4001827f0122115c02080610d2a36bc46180f31b310ab6048800308ae031400795850ff61ffc3f78893041a3c9c6738f250282091c75f424d81223db47bb8f291a5a23ac01a82f50ff61fbc045817902823b3a001c0e900c21a5404880f3018a) (ReplayFast.packedGroup 6 0x44244d14269821e01440df800d00c606f47ae8491003604e40338347027e22a416681532a2608744778f82843b2cd488489da837b014400d813900ce018c00685cb03ba4ab490987ff02ea208c26a822b092213647ac813f1ebd043e00d806704d1006e00d80af1b62006c0578db503ba172c00d80af00c6014400680911b5223e44808daf0856363200dc01b001a043c006834700c60c943d5821d037a3e0c031800d01220acc7bd860d040a0b020dec063043a3d840068347064a1eac0de8f7b0ba21f2c7c1421d801a0d1c03183250f560ab414a8f5d0922388c0c880890fea1fcc43588231eee17443b4821d087a4d342178567039e533a14ac5cb03ba0c140c082951eb50c1671088f91c250ab6156800d068e018c19287ab0122183410282c11c460b3e1828ece8583172c0ee8ad4855b00341a38063064a1eac95a928b037a0ab47ae8f770ba2065471188ef2b210ab629485cb03ba0ab447c91b71c250ab67ad8e21052b064404490290f45006e031805104ba006c6da8063001a0a541568f7b1f060ace1ef8929030238b2156c295001a018c7b0860d0d722c9c05e8f8280370144031801b04bb0c3c12590cd0a4a069c23940bd83a6241200dc00d021e01440218063001a024412e85870ba20a542cc82b3055a05d4125801b25b202f43bc87f50fe60cdc435888b1eba176424887690ace533c21742ad84ba0a541598587055a0142159c00d058202f2156c0cd059509d63bc83371eb9097613a817500c6014400682950b320ab412e8e210112092c3f687bf1f7a01148ef8f76855b05d430686b9001a018c2cc92e301121fb415688e9060906f603181bd001909d614a82b304e90b2e021852504de01c484f42b38c1a0b3c03182b30d7224449714295a7924ad20dec60d037908760ca8a6e837b024410283470d7a163c259883b15a5018e028806302bb06f49ad4063801a0d1c04880bb02ba0034031821d052a0b2c160d44d05820f4435e8f7485973dc41e88ed2858b19c4892837d01950a56006805102ba018c10e86b9290203340d4882900760d1c49e81530eae0a547b883df1f050a560c982fd01120cdc7c08f2911de0a8c52e421d80c60b1205ece2307be387a031c15d0b0e0144006809100b24a2c031821d052a06dc0c9803b0ba2161c1a382fd01121fcc445830703a6003c20a8591025602f4287807b09be0b2c0854307a89a0b0635e8ed6852b0244028815d0b0e08740068de51c4e074c14a86bd1c550a560be9137110e1d3a10ec063167e4ad406681a9236220a410e8307079207f4855415d801a0d1c04880bb02ba3dec02881c10c1a0a547b88d3b1da642743ff8893048e25f47c1415d801a0b04184815d04bb388417e8ecd04ba3daa0aec30905820144006908f25161cb47108d251d9a3de495787ed02ba21540658f2686230824260430985820144a4081a9019a20a404891b1060e09d64c78274860f00ec84792b50e5a18a429885370792160465542c180a2183414a82c10c120b3e2e5800d1d9e0b3c182c2fd04ba3db2167c5d50b961af471e42c58d724b8a160c6b900a20a5416082c500a2183414a8b2c858b05e497142c180a218340e0860905650aee524854d01490ace04882051076292a156c091107624647654295838200ec84792b50e5a189414a8297a1ea14b401c8092852b070408686f707320d72149c4f30f990a0e357888711d9087601d813d27f246fc9dd421985b64f1a0edc9c915da0874525405183b601440578d8109b208620edc1db00a200347538dd90c123a84a2686bd1d55076e028800d1d4e376475182fd03b6183415a8ea1066e02220edcdd9050a1f5c7404181866e1de2028c0510ba204d422d81db03021484769405183b601447bd41db80a204d428f81db015e052cab48daf09b209d635c8f7883b700340288181056a076c2e885170a3e14840e38aa883b704d471089150fe6208c98e86bd1efd060602881811ef606247c1418180a2003413a814b026a024428f81db03020a0c102883b138e145c7bb8ecd02ee484a141c13505063ddc2e8818f0a2e097c4d881ad1eb90a0e0178047026a062495692130ffa06343f58f5b00de4fac1508f2684eb02bc028800d03b704d415a81db1eee388c2e88517257e003c019929b05fa029412f85671d9e1fc47ae88090526440a0edc189012e3882028c05104ea18240488db51f0613549098f7102ea05dc26c8ed303b63e2213ac051029609d43048282851f4524ab090f48507003409a80910c1a081441d827f134606340bb8d8d1d9e3b14023802f255a120c3fe8ebf0fd61fa213fc1c3011a093423a89be84eb0144134c00d021f0d1c0874051815e18240288f83012e389a028c0af0c120142131c573220242f2028c13504ea003435c826309a6014497182691f0109d635e8b3f256a408c37b908f0c4a4a2c006834701221834142820510761494467857522aa054c4858fa50a6e26fc4d183b3064a1164229859b0e4109a617e874284c7387c04b8f6c84bf12449ee4255a56a1e4c8119227102109362e581dd1391076e310917d0f26141ca3d881083af000c714413f90322d32030c135027235c2006c00d015e01846d088cb00061ae47a6400d80c2003470640618166003400186bf1c510106a9a8a20801b00347a580b700c2003435d804080c3)) (q (ReplayFast.packedGroup 6 0x296000801b001a24cc031c0030dae029404481dd0fe63abc7ae88230bf5003e0018e1d1c7612440ee8218800300040ae816b00c6006c00680031efa174412e825f001e08d417e8f8e846b15bc2ac871c8307060c0be81931bd9060ea508e3682d700040d480cd003600341a380910306204c1fc84eb247208d487482ef02d600648df4235890a566c1e1834483070004a40809103064bcc00081a927264d920c1c00100c6006c0c1948100063fb495a808d1ef9060e0009481030506f65358a6500f20d345294183800206a4031801b012223fc2c08fa5256a01cc046c0031f0a0f7c7b9407380063df2000c01b00063aa4001800d0036018c0008073026a060c08b83470122147c0c080db011a279411a89f1093e06f44e34235880a0034001834b0692285c51089d7086e17541b78a090f36289a0c1c063000201cc057814a822f063c0bb8ede80e7006c0018ea90036000c0c181c7001a024409a807301a2036e28f8181136103461a38183038e02ec1b980c5068e147c04b818129321a0c08e85bf0fa63052039c0910036000c0c181c7040a05ec10e8a4a8003435c00d80031d520344031801b001a0d1c0018091000201cc05d40779f360bf471b4073822e04d41a3851f030226c42288449086e113451289fd1412279403989f126e64d0c06d879080e708dc51088670baa174446e876c8003006c03180d1000200341a380910176000c08b81350afe10141a380030122147c0c089b1142e126403989f107f228243cd8a27090e55f44eb834f13ca0b6426040738afe0d2c1a689e51442275c10d84c100ee01cc4e382dd02c64de2068c0010afe018c00d800d068e000c048812b0296525406280d11d5a3ac46ee85d10326513417e80a51d66073c1fc90e902e616ec901908f0d9618b2068c003001a006c0318001029602441a380c501a2147c03c823d0006060411a8bf8847b17447be4235975e0d3459e40d1846a526406884a4812f147c0c08a7d153a0d3403c8a588003435c001801b00c6003404b8117026a000c0c0823d000247aa11ec0031f0908762e585d11f31060628b8f7c822f1ba40c78e36812f000c7568eb11bba3abc17e818080c7018c9c480630386006c04b810d8ae6045a04bc09700c6070c057814b0006006c04a8091040a05ec4d1810d0407029c2ea89c8821b000c3bf85a7049a143c7578ee12432372a053ceb302ee3b9a04bd0d700c7006c00683470006024403181c1012e080c102817b04de08f434180bb014e075c7c782fd1f26175410e82ba814f00ec29b810d014e4dfa11ec091001a0d1c00d8063012e080c001817b040a070405d8e291f1e0ab476a81790abe292a101c1c10ae608f487a82030a321dfc13182930175098e2b9854f04c646cc82842938ae643d43bf854f211e0a5c30f86d284df025c03181c1003600341a38003012208140bd826f09320a4c05d8f9305660ab47c742b38256088c0ed42ad800605ec0e092ef1daa05e44d18a4b1fda172c95a82ce8527070471d8e430b964bbc0ed8fed01764ad436592e284df08145228219043b05e476a42199c76172c5764097a762018e00d800d0006018c24680970432087475842198006006c04b810f026a018c2468218812f018c00d800d068e1dd404b82698eea06c42bc830a812f1a0c0488a7b02b5018e00d80031f1e006c00180631d52003400d8135012e097417e907d00661fc4404825f03a622ec94c84e30a1e537212fc0031da9097600d81d6812f000c00d8255012e3e1212ac003021e04d46f689031c7508767438ddd03a605e495787f31046445a10cc1d720fa1fcc411820b844a06f60e98ed482f7074c0ee8ee0821f062c0bb8dec80c7006c00680030af206c4087806309321dd4721809706163e7a087c1b10af253bc0488cb902b60fe409d802301a2034c136820b090a43a428691290126521438f845e80c706c42bc801b001a0d1c048813500c6062c05d810f022f43d43bf828f0a9d043e00d8003012238ec2e581dd0456207c7de923b04aa38ba031c1b1135e4f5c0a683ef021d01460ca85d1026a145c12f401b801a0d1c031821d001a0144031817b00361af408b82190f1e163c35c81bd0baa21b460241bd89b23e320bdc063001a0d1c10e8117015e006c0318051001a1af42c782190f1e05ec0de8c04843306fc2ab41178036018c028800d0122045c0068347012202ec031800d068e086410ec6bd0965086610e801b00c6014400683470d7a163c12e87ab064a086212ec6bd007614840e58ddf0596092c12e801d0c36197484d947c84bb2a8c16592030a962a7a10ec6090035045e1a38609022e1eac19283470d7a163c25982198a42072c6ef8a6a837b21b46dc417b8baa17446e341178c120d1c05d834700b24a2c84d86bd0e82163c25985210396377c087caa30aba2a8200dc00d00c606f47ae8491021e006c09c806700a20244134821d022e1494594856703a605ec11282931ed9045e01f80cd034e023c292826f25e6555c9c98219022d087600d81bd1f0600340318f5d0922043c09c806700a20ab412e8525043a04fc7e2808d08e50876033834704390ab601f8067068e069c047813f061e087616681532a2623bc10e4269801a018c0de8f5d0922043c00d813900ce01441a38091037e10ac10282691652074c14ac17b148a) (q (ReplayFast.packedGroup 6 0x66a006c00300023c2435c80011e0a0034000898c803715e4260400d8d6a1ae4304800d016e006c000860d1d6e3bcc6698f071e0a3c0c4838ef5058a3bac93888550fda00247de80248037183405b800d0c12000477980010122142c75b8e8b1e0620ec82e400d9bea0006006800100361b0c001804e803702bc000801b001a000c05b805503063b547148f4d1efa074c20688210e9e01ca02ac0010a4e003402a801b0002015c19180b3000605ec76a8f4d1f0a24147b1405780021b0c000809100e2006c02a800d0076131c001817b1daa3dcc7c2923b2092091a02ac01b001a01dc02a800304be3aa400181810f5248646e240558002149c02a80570386006c0068077000602540a58091040a02cc1268dcb1dc23abc7ae88c51ead01de057805780ae0004048807080af000400d8055038e149c00680031d520034000801b00aa0714048817500ae02dc0bf4055801a006c0018055015e052c03b807b022e3aa203bc003001a000402a801b015e02540a580910d8e01dc102817b0406268a02ac00d0002000c02a8077047a006c000800d00aa01dc1248003011a052c03dc07b1d510236000800d0036015403b824900060244754813500f6034405b8f5508b63b0a03bc5730d8e0c2a02ac01b001a00040018091040a05ec03b86c70d861b2402a8787176e12cc2fa8a4515de029c3988e1880ab1b0c36385a72512000c02a8f93011a1d54211408d821e212203bc2490a3e291c0c08ea880eb08444d182b31489018e95a84c9211d006e00d800111ae018a038c6c90175006e006800100e2006c4a3800303ae3df47c287d11b6d01c6000894700e101ce3638f9280e3018c00d800d0002000c7be808d0d8601fa031c001001a006c4a380031efa3e140c48ea880af000c04881351f0a25bc8f5401b8af21394000400f868e02ea006c6b50003000c006801b0002015c007807500e63e3c2e8828304bd003e00780bd007e069c04780d5001e02f401f81a7011e01c400680770922015c00d80030122087405284070ace036c6e780631f39036e00188f90bb2372c44788270c6d02f600d80031d52006c0018f8f00ee003400d8057000601447be40a5800637140318f9880af003c0388057014a00fc0df837b12f9029600d80031d520034000801b00e2029403a8003017a231476a40bd800636da02bc0a500e2003c000801b001a0d1c0018091040a05ec03b849100ae06fc05e813900c60a5477040bd8006363c05e8dca80af01dc006801b0002029402b800302f602441028071001e02540a5827f049a0e8c4d140a580e2003c000801b001a000c0d780a521ea155c06d8095029601d424887db135e063475440db835e53c44be40a580e2003c000801b001a0d1c0018091085602540a58077092202940c68eaf00c6361a052c1af135e0eac8988811105e26d44d9906b012f151c4dc40778006006c0008f6280e302bc007c00d068e024400780ba80c704e42e581dd255a4794115400f801e000400d800d03ae24cc03a81910922018c2af819101121fcc411800311da3b52031c0890fe6208c001820a80af000c7b08ee5017a3e7202ac00304aa3772007c001003600341a38003001e015c2bf806300e200ec0668e291266140c03b8f9b1ad635a47b085d10ef212443fa87f310d6208c87981cf274616ec1f891b5080210bc216875d0706042c28080550f7e093c12582db04a63cf420d843b160e0eac15c91c280ef000c71489330afe02243fa87f310d6208c03a849100ee073c0fe81f7045224642e88f952146356445b807e80ef000c9d183f1085e1da47be407580063d8a038c071126601d47cd8eb11ec217443bc90290bf501d61b081cd01121fd43f9886b104601d403b85d11d5a01ee09a80da80ef12441b085fb21e63ab40e78769282221fa03acf691d3a174409a89b480e338fc71b8e1d00a23772031c0570122018c0d5807080c7000c00d8f8f0006000400d800d00ae38a449984e70afe018c2ea8ea90cc21b5c7b1849101121fcc41187f5116604d40198225039e16ec7c986cb1f16420c2fc867d210a3cbc14d85e70eba00f4125881504f5018e00186d7126602243f988231ec612449e88ea880af000400d800d0006018c02b89330a0601d4001821d01121fcc41190f303ba3e1203ac00304ea3da202bce3f00ae38da031c00f00020244031803b019a06ac85989f9122e041458a81232372099c03d40638036000c0b5800100360034001825d12661b5c0318089026a1fcc74e8eaf10461ee2007c00100360034001800f0ba2161c0958e291266140c3bc87f3104608b42488f6280af387447c8e3a801f04ac000801b001a0d1c0018091001e00ec066813d028a01d46ac8e371ab601dc7b48503092202243f98823045a089410e81cf02924e8c1ff83c9049e0a2c199805680eb06ac4fc8071a36225f2007c001003600341a3800301220314322800f039a0d8404b8eac801f00341a380010c8a024400d80c5292a000c03a807100f2003c2738661014a18f42ea81d712661b5c0de816704323d847d184910d962c0c7d094d70c822dda10cc0890fea22cc33f875d23f647bc12c8f6282cf0b940b340a58af2428c273851d064a0b742a2802907c2034c33485610e364ada007c00d068e0004322812b0036000c04888f1001e02940b5c5cb1f09) (ReplayFast.packedGroup 6 0x168c6d4850f02ea06ac2fc80891b020a6c09a87f1034e20246d886a701ca53241c08d9885b70b3c6d0912b26ea36a43ba8db881170bf43f7906901164af40ba9256859f02b410442cb811e02ea162c7791fb64aaa160c0a3011d0aee59d87b316710ae624c85d316661b0ca89408f815e0824046c4d9006f1b0c0fb40318062055c04782b905ee0aec150808d043a057486b803704510aee0578208806f00dc11e408f811e0ae60598180811f0ae40ab8031046a023c10e42b982ae00c405790d7046a439c57c817505720824114823d042604cc2b787610ba6126481342b9815e1b2c119c00103ed023e17d8195011d055e05881a0806302bc104808306ca02cc0b787f902ae00c411a415782721b2c0c08483043a124410780af02ae084a018c083006218d41b287f9029b13640b84031816602bc0418365029a05bc104818105420bdc01880af0d9604e410781bd0426175424c8359107e21043f5882300de25741158233008a1334159897d051d0ace0e794c3107508ce1498208829b08b40a68232855f1c5c32542ad8b4211442cf42978352042214ac4d903ed0a4e26a818c85170bfc4054001800225d2141c001128109fe0008b5e84f70004652427580023252137c0011931099e0008c9a84c7000464e41e9800207a212fc0011cc909760008c9284ab0004725424d80023912123c0011c8d08f60008e4c8477000472742378002398a11ac0011cb108ce0008e76845b00046e842298002392210ec0011ccd08660008e528427000473a420b800239ca104c0011ae908160008e608407000472b41fd800239ea0fbc0011cdd07c60008e5c83c3000472841dd8002396a0ebc0011911074e0008c9e837b000464841b38002323a0d3c2f9034d06be9f388e6834f172c47a41a3ab1e48aa01bc5d1026a00dc28b894a81a3496c3f9882301a1047e17e811e8343000472a419b800239b20c6c0011cd106260008e70830702a40c0c0011cbd05ee15185f882e3000473580a91b5d05be0008e6a82d704d498e4167879214fc0764145828a13020b1c20f06c905363fc836482931e642e68c06828b0aac09385b8827b1bbc2be8127063a16e2093c57d0ea61302091ce290c2e389208fc0891f6e4af208bd25b20521d3a087c1a3284e0adc1fc830d26420abc32884eb21f205c41cb880e80b3092c01e92b5024e016446795070afe14248bb8413211e09b43758163123e1b2c85e814d075e0442082c0011cf103ce0ce872281b7546425685d881ab147c4d840d18ba2443a05ec6152a95029e17c92a0814b0d543ce915c812b555c1b440918cc62232047d5190ed2124404688b1053621a421890d4811b546424892d280e74a2c05d40638d6a06da02bc08307360e74258405586020d6a023c7611809003617e816e800712443b4842e8003011c006800300021b0c08f4047801a000c0398db680030004058800d0002000c031875d011a02440398f8f1b6e3df402a8f4d02861fcc44580951d52011c7c2900100ae3b52023c1430fda3ef40168047001a000400185c30ad2084c91891af011e10f476a81cf064e13ac11d8f62812b050c3f9888b05fa00b40068003033206042ca84e321110246006800300e636dc079808d00e6000c00680631b6e00b47c7875d00aa3d3417e931f214a42243f686611f7a4e6427690551daa07847c24063811a06dc0068001000602547be80551e9a0bf404880b51b6e050c26c87ed0fe63e2c7de888b0d963e4c3b085cf2b1642c44a68ed520aa018c7b14091836e00340018f4d05fa3df40008ea9030205bc7c986cb1f1613640484095801a0004001937d016a3b546db802d00aa3d3498f87ed0fe23ef44048e1b1f0a43d48fd81bb036a143c7b18ea9026e557a048c0b51b6d023e7de800d0002000ca4692310cf23b52046c1d7001b1ad4006407b86ea502a006c00d01620002038c6e128bd015e0c3856f0f4a4ef2006c1b7001a01cc02a805700021af435c807b00e21af46d08db905fa129c3fa87f31166222c8ba958b0cc2139c6c6407b80ee19c427681f280ef18246d7407180ee1fcc445835f05fa13647c6892100e101de37181f1005a54240a18ec080e33e34752958b0df9018e0d1936a80af003435c800100ae3e2426c90e280af015c02a800100e6018c02384d9005a3e047bc8f49263e15a42e1917904261fb421e8ea51da23ef47af81a107f2562491c4063800236bc6d0806300e236cc17e894d1b5206cc35e8db90c361cc43b08b87184e0c348128659184101ce05a800080af015400080b5036e01cc26c80571e9101ce00086bd1b4236c46d98db905fa1724398860d0a4a363448391c503c236a46c081bb0c362bd41048233145901c66d88daf22f23602031cdb10b8636ba02bcdb31f02011c0a187ed1f7a468c3068ed0801b000405a800c80ab02e400040258dc245fa006c6b91301000600180011e1200040128001131a1ad40008025015e000478380b71de600347808df50a1601547759571041a1fd445991810d7a3c2a02ac001016e3bcc6fa8f07001a3c042858057007a092c6678cd3074a4ad4031853300aa3bd40ce89390aa224da02bccd325360224745819d058a3bd202ac3db0675013e28b8e8a801b000c000800d1e1100fe0df803f0c1602bc1bd400d80020034012c6b91e09003626c800d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x8642b5941b05fa1fd442180450cc622cc33e88bd005a42243b3801308ce11ac7f0861d0d350116194829f06a5004e119820b00560c14116802d05fa198c8448219061e002c1a381430fea02ec459867d0fe21fac45e88430fc20b14439886f114e237c052834d0026001c063806f07ae20b2009c20b04660c14116802b005a050c3f684bd00fa15aca0d87f10fee004c022826e821f00340e98267021e08ea162c20b0466198c182822d005622340a187ed00fa15aca0d82fd0fe21fac01690890ec21fdc24e83d7054e0b12187c00b041608cc3318305045a00ac44681430fda01f42b5941b05fa1fd4459867d0fe21fac45e8843005a42243b087f711c6229443880a5093a0d341eb82c580de0114003826e849b0adc84a824c84df15ac28884ff0a5213340c6421984160c140058347045a00ac11982fd0cc6050c3fa80bb116619f401690890ebe1d9c3f3889b09b217da0f0c34d01e5077e0ee800d03c107667ae800d043103ce24b882b01b304bc23040a58cc602941aa835309e2512205dc26f0023003405d400b8466082c0058305045a0bf4331802b02861fd4459867d0bce01f43f690c3097a12fc00884f5117a1a644198843005a42243af8767111a06cc10e87e722f2211c1149095046a056415080d904c1002e1058233060a08b40158181061e1fcc445800b0ad200b42e180f3043a16a405c81a122f2064c06893b70452536c41d400b80fa198c18787ed218612f400584bf0fe6222c3f887eb036609740168235060602e40d08193027203449db82c500de077c0ec85150ebe0a748b7430fa4b60c2605c81a084670c24119430b83020bd411a43098d860622183c4d500550c161058301811e00c40c442ff89b200aa17dc763023d0bae899844320fd05a62408169040d0b960fd866c85b73014277864b01ca1c5c5fd42cf849642ec201907e85774cbca8192f725221a8c1888fea84131ec451841afa3f22592002c76505f200120bfc4b303962a82002c5d3032600142c9408d8cd609c2030d05123f501062c385d100c20102043c4e70d5a532203bc4d900ee02dc043407789b2003403b81a1031a023c2c3800d256a1b1c296853304261744335817f0b1a12cc10e81cb083a08f2006c00d011a02d4043408d81560234006c0b90156060400680ab02f707dc0b1c4d9035d003605580b1045a06240b1817b200202ac1148517001a06ee365821282f702ac11e8163015602c411691cb0346050c3f9888b2b16084c0bd8067000106be05a820882c7058c0d1c0b500550616269818c82c713640b180ab02f71b2c0fb41718ae6428c8a485012459058e0b8817b02c600e40d1817b0ae614940a280ab12fe0a3c0dd81850425068e29391ca830b08a406f821c82c702ac0b1417b8ae61494055820a82e302ac0b741558b6e24ba094c3e52ab60962072c70d0f11024615d87c10f762d62044c1d5034500ae104802b011236ba015c2090156364c0158db70d7e368435e8db900c601dc6d88209012215e46c680a31ae64abc81493ce812300ac6db86b90412130435195030eb501de0158db700ee0824044c0ad1b42021c6da80a31ae602ac6c9802b1b6e513435e8db8810f00ac35a8db68057082404380911b6a0b3c6d08089005605c40ce80e51b26124449283270cb636640bd86c31b6502460158171012202260158171041202ac6c985d1005605c410480a31ae602ac6c9819301121b2c6d986c71b6a0b3c6d082fd07b2179c33190831b3236a40948327061a425415b81c714dd04a604486c71b6a08240558d93014635cc0158171059e368417e87790fda01f46d486630d9636cc8418d990fea0554a0e8db1117a064c1ec93530c761a6c3ca812882ab0c344984129805605c410480a31ae602ac6c9819301121b2c6d986c71b6a0b3c6d082fd07b2179c33190831b3236a41408d8d0ade4afc84a8d80811300ac0b88209014635cc0558d93032636a41678da10d2a31246228db9289a12642e98db50cd60c5426082eb011236c431f84e70f4e04a45508b73038e0bd46cc8549212904a66dc8da1096a0fa41f286c31b66312462291d702522d1461082a30a923662094d1d70c92567434583a0811308240558d93005605c40518d73059e36846dc944d1b6a36a418a866b0ba612640c986950b521e643aa8abb180e2e2c21b82f5224a3662015c2090056021e0518d72805708240438d8d015600aa043c0891b520b3c6d080871b6a020c1048c49188a05540c281291b6202ac2b9811f0eba168c8fd8961038904a60438db50cc60b3c6d080e51b264abc8f987ec81cb02ac1044089841202ac0438db50cc60b3c6d08d930056363495787ed011247cc6d840899b26021c6da82cf1b4200ac6c692af0fe220240bc811f0eba47ec87a850f0382227c6c04087841213942bc8d8d0156364c1678da1010e05e434a85271b62075482e8d81011236a44b381af1b3102262938787062a1b1c30881c10f5a36e47f38422810f312462282fd05ea0be46da8d99025236a2015c2cf1b4215e401582fd09ca36d2015c2090036364c624862b1b6a03943fa94790112021c9388d81032200ac6cc90b31b524b3c1ca81f51212155483b85dd23d903963158db5059e36846c988b31086484495e82db0bce1d7419380e51b725364a258da881cb15e410487750b3e) (ReplayFast.packedGroup 6 0x22406186bd00a21b44059800d0b52002c28b851f0026062410585d1026a00c45548a21045a07340e380c5056e02ea061c1b70452145c04480b300a216a4009821303ee174409a92330e622224269887d031a0db42b240b983260162059c1bb01660344028800d034202e411680b30452022406140d1816e060205cc0af016708a4052c051001a002c015814b0a3e068409c956880a3002c028816e8113066402cc0af0459014600580a504520144105819b0b8615a4180805880a3066c1148089017208b405882290016147c05281a1026a063c0a388851f7648ac11e80b9045a034410e80b300a20602068c0af035a052c4d840b9a95e0bf41818283030102260cd85c30ad208a400580a50312023c02cd2b9045900f617e9210806705dc044400b801600f4184400b80160624361803d02f60682005c229007a002c0cd8157045a00cc0d081810366097417e80590416198c05c81f7016a00ac0a1914121121fd43ae88b326fa484411e85ed0bd22d9c0f28747127e0b1a05cc181016a082c33182fd006606cc12e802b028642243fa875d11664df4908823d0e0641745b381e503c61d1c25f84bd0db21b2c433821301be0fca02cc03d03421ae40bd403d807a0624047822d001608a402c802b0316066c26a8089031a4e5c11e40598312066c05b808f045a062c0c081a701120874a4e823c807b08a4005819b026a00f405b8181015e08b40c58033263e069c04487f3043a08f44118775263a084a01ec229001600f40fb802b00b2022e116803100d31ae41054059805e066c107818b09aa0224042818d047a1fcc2bc88230d964e0486d8213039e125410e81b102da0acca2d403d807a08b40578000807b08a4005818b00b2082c5c28235000200f431a84d3098e063202cc2290016066c0c580890c1a08f2005c5730a4a002c03380d100d215cc114820b031600cc02c86350d9602dc36182130306062424c80df0172198c045931f023e230410e883d0fe21d74a25937506b220242cf823d0652143c18b80e680b307dc00580d1016e060c02c80b985fa149c0c440598416002c05b8183045201a4068818b001a02e411a8059030903461168609015e002a064c23702d607f2061c0e9253502ee0fb81a1030208d4105830b032602e615188e70fea210c9e2821314ea1b1c0c440a582de145c114407d8e1a1cfa037c6f30dbe148a022c213289a0622009c1a1001a066a005c2ff0016004636781f68017082c005818900620042005c00d0595001e12e801305fe002c003807c8017001c005823300560c14116802d04161d848c180451eba077410283190172080c92c81930ba61fd48ca88b30ace15bc037867a808b082c119802b060a08b401691830ec2001c02282f100d249640c985d30fea465445985670ade19ec0c0806f8bce00b492c87f3104607dc11a82bf043a08f4928916307f205cc4a28228808b082c11987610cc600ac18280ff0459004e1058233060a08b427b823300560c14116802d041606cc8c1802b060a08b40058007014a08cc105826b045a198c181802d014a49643fa88b3008a1fc43f5883300260ea41d3829d0486012c24d806f04c221cc0998bb4802708b40528193002611a4068407d80fa3d3c36781fc80fb1b443658236808b1d9c2f88680802700b492c87f310461fc43f587f51066064c1818013008a01bc152849b10e621c441685d1044e044c03e875f0ada465203ec07d24b21fb49068193060602ec3ac931081770c0c03e84e10ad61f7c1228257113a1d9c42740a580d2080c05c820480d300340d040458012011415283cd04c10116a7e849a80270f5c09785e2800f002c10582330cc60c14116802b005a050c17e888d21121fd43f887670ebe1d84459884310661fac404867d008a001c1e98159054217ac1a9832b04ba004c130800900de04e40a187f51086056415087f10fd600b403783d705fa0d4c195866310660f4c02290890ec2223424e8873026220b2009c02d079a004c0c980d910a603cc423889d1d6a144c061910c80270f3424e887310de212c75a801304c600340eb4013905a012409640078466082c182822d05fa198c01581430fea22cc33e85e70fda3eec45e8843005a42243b0888d068e002c00980070bae08d4125806903b20c3484a80a5064e0adc17383f1017615bc0c39067048e003412a40bb821e3ada052c6630c320d540e9869b10de49f2034c3470f91004e1a3801104c5001e105830500160d1c116802b04660bf4331888d02861fd43f680bb108622cc33e85e7005a42243b3807d043212f4003914106b20d541538327065609ac0ec81df002601a43ef8049113617da034c02b060a08b4119820b005a0bf4331908902861fd4459867d1086011400391410ece0de445085f680270324061824c800f0c1411682330056050c3f6820b0cc608642b5800b068e0bf444687f51f7602ec42180450fe21fac01690890026064c247849700d20d340f087e101b220b440d80a5000e031c430955902c207a2063c19301a102962b584bd005a01f403787df044613f49884069897a0bf40a187f51086011433188b30cfa22f401690890fda01f41a980690476029445288ab0fc2031c42e423b897a238c47287e1105a031e06387de83a7228c46f80a480270c14116807d046600ac0a187ed0416)) (q (ReplayFast.packedGroup 6 0x222c0cd81e32b16520409f421f8282087c1108183021d088603a8306843f01d4015812d043e135c087421f80be050400581630132058403a802b018e073c0df421d82d61b0c03a802b0437136409642198016058c3f6809902c2496c079404b80ea002c4cc804b01e701d4015404b8096032603380c88097012c150803505ea046c3658f75042612647b8862b1d9605e41c7404b80ce3dac02580c9813208ba025c2a1006a0bd492d87f50fe2032441987eb2322002402582610e120bd4150925b0fea20cc9af87f310461fc43f5803501ae09ac31b8d1f091e125c3f180f2842b06242df409181221f6201fc02d05ea00fa109c1431fba4f1201fc0c911cd00de01f8036812b00fc04a4001857600020bfc03f02fd0846167800084170b940004209807e424a102c2eb0001059e0b38000840700fc820420192da00020ffc03f130907f6a64800083f7232400041f98e4a00020fbc58b000107d6161800083e323ec00041eda0fe00020f4c1f90001079e9ef800083cb0d0c00041e3807e17d20f0d0bb0001077e223800083bb00fc1d541db807e0f2a0ecc03f06c5075e140800083a700fc11841d1a2a600020e6c429000106fe89c8000837b00fc34141bb952e0002076c0ed000106d601f825a83670af400041ad807e08e20d3c03f19f1068601f8f3e833700fc7a7418f807e54ea0c6d4bf000106269028000830f3fac0004185a14200020c1c8d5000106060e8800082f700fc1204177a15a00020b7d0c9000105b601f86d281430284000409d813a000202ec05d0001016e02d800082d700fc7a54163807e38320b0c03f1de5055e01f8cfc829b00fc7a34147807e3d120a2c03f1d2d050601f8f4c827f00fc76041378672000209ac341000104ce01f84ae826300fc259412f807e12d2096c03f1e91048e01f832482270cf4000410f807e3d0a082c03f05a103fe01f82c880a7014c00040e9807e0b32073c03f1e3903660fd800081ab080400040d183fe000204dc09b0001027e04f8000819700fc6f8405f80be0002064c7f524ee1fc2062c4d5007e381470740c3a706000202cc059018628fc3e08a1c81871ecc3dd8a1a817728cc1048a2e817344ec0004011807e004205bc1ed000102d601f83b1077a12d2059c3c70782081a058d133000102be20f80af0f7a1edc3e18c12815f02bc3dd87c1186102be60787b3182102b6000809f03cd02ae01f8ef30153142c6fa40a58baa5482051c573028902660558000812713d43cc85cd0b5d023e2a780710a71022e1d991f4811315a44794087aa06000203fd2f7000101de00083b3077e07d407640738246387a030c5d50b923c3202cca3314621ed450c4055827204dc6ea404f809e002c020404f80020154000804f015200aa027c00d00b2118c00680591e02003402c804f001a09cc04181c700ce052c06a4059810600340398059038e01d4030802a80eb02a400040618326174400680670272052c4da405980020156041800d03f615fc034805500b20182039c00100e602a401584d9081201647bc4073800202a47508135001a020c0e382730296147c4d88551136901a6a63800080c3000402f80872a050166365803c8083000428f80a9001a38840a580411be90156901868d298101464f389bf0436278a01fc0ad000100f6000805f0afe53242609565050100ee2b990a30efe024c2968144806f00042b9805f00b6026c36990bd0b761e841bb806080233c6c02a400f8d4a3ff48fd400b8146000600586c30001002e0fb84d3001600dc000400b8016082c35a80008017003c0a6818d0d2a18d40008677001608cc03b803b098d003e0c684d90016000434a8635133a00aa001c2fd09510006001800100220602003c179010a40a488840038006000400581f7000e08b40588301037e02bc105802b007e04fc1494007800207dc13a8189037a000c0058083000e00f401590a70fea22cc00781b509aa063435c820b257a48443ae85e72882168ca2b851b22a900f613a81bd001602d40d0803d0d72082c3658213013217f410e891105f500f6034823524e21fb401a81a1001600ec0de86cb0cc6084c210821d02820cd411e91f3033500c625c80ef0b41001e1a3800b05e20bf44998031042a09ec2fe81048007000c0b740018002058c0d04001800600040b78189016e18d400084d3031a00f411e80af045a060400392ae807b002c306807e800f060400084d3031a4ad4294820f015e08b400587f5000e066c42f803d0479001e42188b303020bf40058573000e191c2fc93c5043a084c022c1c1282d00f63f988230fda21e42e593cf288e01441094007a42214941054003800e00040018058800f06240fb808b0007000c01e86bf000d00f605b8003800600f4003802b0d720a5201ec0b50341000e0c0800303260624022823511ce1fd4459803d0d9609fa01ec03d00a31af410540038ba206040288193041e020c2c3818905fa1de43fa87f3116621ac411888b00e608749928003269a1abc0cd83f1039e21fc11e4073837a09d400590950196179c01e820a80a3083c041802b000e135426c818d00e607da018c25f05ea07c2009c0750422076c10f82211389002e009800b02dd004e11480a500a200340d0822900261b2435a86c7017202cc028808f045a4a6c3f988230192134c03b40138452) (ReplayFast.packedGroup 6 0x21c05e8e268063027c079863727ea384a014c0f30a3e54d40338a20802317442e58e30801f03cc007857f01b217040d98521001a00a404a818d02e604fc85e806700aa005c00e8023024e06143d384ed00d207f406280110eee43e2008c52709da42f409391fb00de10ec16c827900221f540284029801e00a417184e68053003c0d9857f01b217041ff80ed09ca00c41f583ef0052013c0bb80f7014200541d881870a42130487d806905be18cc97a906d004a197c08d4031801e0ffc014804f00620b7c2734031801e03640508015036615fc2e080ed00ee061c066806920a2042c1f1839100220e2a014c00f01b2148485e922909da149c17180a10d9600da007c0f3001e031409c80291c42036c0038e291c2637942d28821218a1abc0314029801e03142e88e20801f15cc27690a30052003c6398600801f13b4335800f01e600a4062813923f613bc07c84ed019e01d427686710ae60034075815100620ebc04d8037217a1b2c80640cf84960b7400880ce80eb47ec2778a0d141214f42a98a0b14261c3403a80f50f1503e62018fb12179033e00689e116d62da407581510aa60fbc5b640c5801a37d2014c0f3001e003403381c500aa43d414784ef00fa4994201819f1425003e0a58573001a13b485180c5001e016c1d983bb077e0f0c299852f0242077c2da813d0a563cd4170856104da00a43bb81c5020247ea062c14b0ae6428c276800d24ca031403e91fb21ea071408086010136147203ec5730b7201f420c40c5818a28b203ec4ed0ae616e43a985250ef60aaa03ac0752a0a3f3c8fd40758d9601f460f91fa801f052c2b990fb09da19c4293800f21460fc400680f90d9600dc63980b902e2028403a812305ba07142b990a309da18048fd877721f2010c067802881f313b433885270ae6428c0aa853900be08040b680fd0072490a007c0c5029615cc85184ed01e6003c00683ad0a4e43ec2748171038a18048fd80f503fe1e2c3868bfa81eb13b42b990a3075a18048fd852701ea1ddc2b0852d01f20044091838a81f3010c1c8854281eb15cc1d690a30e6a1cdc2b0852d023503160a580f3001a03ac0a8846d018903ae068811d24c903160a584ed0ce2040c079800d00ce003c1d683af07de25f407580f901ea47ec062802901360ddc85e40c589da149c00382e104960b7431e8011018a2c2c2a98b04820700340a580f30ae620e40a883ef00ce017c018837f214613b40078527049625f416e801101f247ec8fc90f90eee07fc5b98b790aa62dc2007c0f3001a052c0b081c518e605ec081800f07ca04cc0e9847d2179040e2b9810307ba06d40b5417b87d205ec0b5c1d32179003e006814b02c20714276813103b21acc006814b03ba055c0b081c509da04c40b5804321fa1774365800e82d700340e281d90022048c300838a82c3003409887db21e9052e0068ddf0396052c0b081dd026203cc0ab816b027226d42e886bd1c6d05ae00686bd1bf9058e09c89ae82c33884003800d0396377c6fa85d115421244709414b829638820abc3e702a1052e0068df501b7003406d80070ba2389c70984910d8e055a06dc007001a37d470985d101b615bc6f2409581b20252020d4810a4209a40204105861a092c327406780ce052a07fc067020903a603380fe80a7019c074402b80a600aa0abcddf02fd05367f08006828f1cb40fb4095801a21fa03cc079012900060c18000828b242c00341418b32001a03bc3bb00ed017602e8298827f15fc105412d826e520a094c1352245043e06c90ea81e30aa400340e7967e3482058c0b1086a07b2065c0cb1bf60bdc6f740df9bca37d40be839a81830efc06a905120e901d604f8de303110116912809f0d55001e03a802b021e063c0a38045029a01d4005802b02c600b404c8161018218ac00340c181320584005816300ea00ac0168045029a0304003c007027d03060b5809902c2063c0a380c10016058c03a802b005a01140a690b3039e172c09c82f327620682060c18f028e0304073800b02c615e40a280750056068429284e5028205ac06f812d033503060a2804501820532073c145008a053407380c1827e0304005809900ea058c0b0802b005a4c4a073c045031e051c349807e808b017c0c78147001a13b42b9807502c200ac0228187217a49942d8800b0a56061409387a70a66058c01680f1028a062c07381a10efe1dd48fd813f0a1e473495440e7831e051c85e81270ae614ac3d3816301e2055c0d38965028a063c0a390bd024e15cc932800d02c213b40ab81a723f62054287806f051610ec07381d105c60b6409b812904ed03c60c781470ae6055c0d380f112be47ea078c18f028e15cc0ab81a712c901160068161031e051c03a802b027215cc02f8157034e073c06c813f0016058c0168179010a1fcc4118227044a1754246819b0352051402281a109d225f420180f10b3a06ba078c57309da47ec081825901e2040416e8028835305e409c802d010a1fcc41182270fe220242a8889e825b1364365812c831f01d4015821b00ea00ac0c7810f89aa043a0c7c21d043e198c00581630132058403a802b24b61fcc445821910f2161c03f8223029a171c99284f5276e47cc0d081f1027e408c0c781a90159088e3658587009e02640b0800b02c6064c03a802b24b61fcc4119159043a))) (q (q (ReplayFast.packedGroup 6 0x4e4003800f1c2638ac71184d9014a1d8c712882511061f1c26a8e290306387a042c0f30076002c014403b80ea06dc07980990096022c0e081010362001c0a187f310461fc43f68fbb005a006c0ba803909aa4bfc26c809b1f1a3aac7ba80b301ee060c042850f007647ea04dc0f30132012c0e081010362006c3bf809d01ee143c8fd86cb1da248ac7c0408b800e03cc0a187f31046006c02581750116037c24880a309aa4bfc04d40a385fa4502045c04b000e03cc0a187f310461fd442182fd003605d409c84d90146022c7af40a3809605d4003801b01e604e436581e303f102763658ea481373dd43658f6e812f1b2c7af408b892207e200dc04b013203cc03a8f07001637d404581b1003606ac77a86611d1613640dc8f0501271b2c785408b813203cc0d28099001602ac0798df500ea3c1c00390a70fe220243fa88bd116610fc0258175010e18540458f0503061b2c7848f0b0cc6047ca33875d1dea070407a850f23f64c2c781408b89b203ca042c61f010d01e6244901d02dd012e0058039009601e4042897d021a003a042c00b009603cc71180851bca15e426a8e1f00fe1e4c8cb85a0810b002c025809901e637d403c8e290272001c0ea80850d9638aca1d94d301250216005804b00fb07ac0794079813203cc005804b1bea04e403a8e27026a19c4292860d09da15dc26a8e1f0d72061c71289510116084407880cd01d2305c0a989da809701f404b86710c1a13b40258179010a3b3a025c0970ce213b43068007009601f424c87af01e601e405b86b9019d01e604c804b0f5e025c306867109da026c003807d093203cc04e807902c5027652b86b92a25026e09881bd016256ac00f81be812f012c3d78039012e25f414780a2812f01f402580f3005a001c03a80851f063e1417e90a70426198c3f9842105360a844118f5d1e524bfc9f4818b1d45021603e804b01e600b4003800b013201d404b809b0286029c04280fb17063b4a04dc07d0096001c07980750fea1fcc42188230136062c0c8813909aa50ec0e7809d1da63b2c17e9375064e061a04ed0b302b63a6204dc00725fe03ca04bc17928d64f3a03ec04b0f5e002c04c80f300ea02ac78390a70fea1fb4459807d1d6e025c7848663281a1d7487a8f030eaa17243cc898b2769025e04c80f30d72224203ec00b013202ac07980751e0e00b42bc801b0cc2495c844404b809603cc04c8f0b0d962242025c00b013203cc02580670202027414289b5013601f433884ed0d7a3e1a03ec0990096027404d80f3020200b4003807500fa15cc7518f83122a1fc426c855101ed01f604e809b0096168c03e877f021a3e1a03ec0f301320404005828500ce16842d18717200626cc2878075028254543f887f3104603e403e8096813b03cc04c804b0202019c005803900ea15e400d809d21f6168493c922d01a6141409d82df0282269a04dc0f30132012c0808067013603f404ec18b03223aac3ba8e988137002c04c804b050a172c07980990202019c4da404b80ea06dc01c897d01e6001c04c82fd214e1fb43f98fbb1046040c075809d01661dfc977855b0b46180402582530ace073c04f809b12a2022c07782ef268a03a41f881111d9e04e42e58106822305e40af410793b2503c4f940b39dae444c7c3404b813a03cc00382fd214e03ac3f98823020600e44be851b0c02130496f84d5027202cc083813503c2061c02541079daa444c7c240b3800e0bf485387f51086000c2f390950166017c025c04b1e4902ce05080ef064e047204ec0f3000e0bf485380eb02061fd442180b3013a03cc04c810702220282083c01d002a016ca718151020d044600382fd01e6429c3fa8843064e05341aa912b1ebe1b2c0f1409d8072146c30084c125be45540888327013a03bc08ed0d900250446260857700160264079807501420824376805b250e0ebc0a88012816700e44be800b013201d404f80b3022218049304111898246241044103807203cc2bc90fb244603ac2ad41018272118a07ec5cb136903e640480f3005a026407a813901e600b400392ff09b203dc74091111d4503de40492991da21b2c76b40f59d6e118c8f08e8a81d7135407340df89aa3d62065c50b0195036e24580ec819f001ca8a87f50fe6210c411835901e23e347c093cf1da1033608c815080eb1b0c079811b0d8e1ad4043950f00fe1b0c9b680990cd6149c2728075028e03349cc857508e64a3c098896705ae14dc34786df015e0ecc1cf8f871eca3c2c2e5840e819b1ad41b38bb1042d031604c8f02817b0a2407f40ad8232015204ac03901da1ac41de862e80ef059422c82e680eb19ac92282ef062a07ea020c041001d01be2bf80d9098a1b2c0889229223e0612034c3ad076e04ba031c11d00ab0fbc0a840518caa0a341f680fe806f28640368b3280632df45bc87b716e500460088007093238ac079802989b21b2c71240119c42083c00880f3027200a426c8e23006200dc7128175032a037c0c18e13019a38a405684f5030e07c40e78897104e08aa01bc99701e500c607981eb1c46388407980311bca265c01b818309ea38a2018ce231c4203cc09c8997030638a401884f5030e01fc0e7852903dd00de09c899703aa07bc294807e80630c9c1078e231c523884008800701e604e40148031104a22f426a8e1f0d86) (ReplayFast.packedGroup 6 0x6600c80230e020a4410083c880cb006c00087af129d018e19f800080b7011c00087730f0600e40468fd6808f00e401580130002011c02b87730f061394335857b0d861be4053804480af00043d78fcf00361ebc0008f1f0072006c068805b01421ebc1e18001042a05b432585330cbe1b7c7d640478036015c02380010f5e018c8b080e480c7015c023801b0f5e00042608071007200340a88a2d0a7216cc10081d080b31ebc0b64057808e00e400987af09d6060405c805d02da006c00087af0c46023a023c66b00021e0c3b9803904e21b0c37c80470089015610184a30141011e01c80870c4e0602022c01b00021dcc3d790430bca50e4922402b80021ebc3a592291e6a43a400d872b00021ebc81c900d077e0edc0c2801f00be1d2c79a92290056011417784eb011d01163c1868904e21be2015c7af000240341de9039030a1cac1df83b7075e007c0c0401380021ebc0099039201a06141de83af01d200aa009c09901e6014c36180128063006ca8a8175008a015a013c00b01e6009c01880471bea3f8c778404780165134714403181e63c6471f8f3d0932496c17a8350804f002c013803109320d5c41e87ef24b6389a018c00b1bea539c7774027801600043ae8663004e37d4285843f2111009e00580010eba12641ab883d20d20514a06401380260fb41f583b301e6014c329801b0f5e000403880871321004e14d80f3002603a4143828d0512006c1e283bd077203b400580010eba1ebc03b802705e20c54221807122520bbc3868661010e001c4698031093237d421f9089036d00c6003800b00021d741ac883d20d219fc00e4027803600041e283bd077203b403b800b0f5e06ec9b082e9285e1984072800711a6005424c80810061005600d800b00021d746fa850b087e422423840138f5e0f9400980b501d203ca009c0010872113c1f281a301d20a1c14482e6800302643d78001005e02d4098801307ca06f403480f3019a03a2000c055001603cc02380150002265200ac6b5008e01540008007004e126400a85d30026016400586c305a601cc6004047800e009c24c80150ba6011a02cc05501e60004005899480ab0054079802700ca001a013c0f30002032200ac01b01320054780400181e6004c3d7805f004e02bc00080518eaa0614045402780a2021a00ac0f3000e004c14d800b004a009c00a87af0d6a1b0c0298029011602bc1f680bd0cb500a61de83af01fd009e17e8212804b006c710402180363c0200ecf07132a064c00ac01b1ef5004e04c80f30036008401380af0f5e002c03c84e925d201540459229077e0ebc06a8201030a43a40a8801d002a007c38082e7042e0bbc0b680c1055600a432f853900ce0094009830d09be072202ac7af00f2002c35a84c30a42019c003849907f500ee02b8df4804f009c07987af037a04c4010805900ea055c02a803a80b31ebc23e805901150156036805480b306fc00f80b080ab015451f87bd147901563d987b7147500ee03680ba804f009c07940338326045a013c7af04060f9c1ee8021006603c4036809f007628c44f98a01145e009c3d889e7022a28ca01dc09f007628ec4fb87b7147e04544f58349000d00ee3d987bd13ea28f45038115004e27a2019c02100ea1ebc23d820307ce06f401980d9091100ce1c982068043006c3d780f30132002c8d5805500c2024404e803300b202d40de83e9010a128c0ab84770e7a5414050818721d21b8437d870f003a005400f85350c66042c17782e7004213ac01d8a7f15762abc55a8a5b15722a2c5598aa90e8a13ec34b807a80b300cc3d780550122027404c806101e60164095806300fe001c0d284990136301a019c7af00aa024404e91ab001603cc3388135016606fc06186b5012a00cc05b409da03a05bc94940918132015403080f30f5e02b404880591fca01fc0d280df006d02461f4820280b301640794055813203cc3d780cf00aa02b404e8059812201b402c409d81b20354005809901e61ebc06e84e500ce001c24c85d5006d01563d7809901e6015404e80d30115037e24c800681a71ebc04c80cf001603cc33881350a4205bc0df81cd1f62007c1f782e908820c540098066813b1ebc04c80cf013901561d781132a0a028400e801500a9033e0de83e9035a0214101873d0b7e0804431409d813203cc048809d0b7d02ce09a86710f5e026404280f301221494036805907de0734059811902d204b2066c24b061a060205bc1130142122c00f83f702460ba2059c01b00f200e406185250d721cec37086dd0dbe16140f4862e80f301e43aa40a78a6601fa052c1e501ba028204ac1e707d21ca435c86f50dbe025202ac01b077e46ac02a810b009d0276036806300b1026e00d800b01e6026c3cc8f7d220a38a204dc01b1c4644147bb408b8626049c3d3408587d204ba040c01b0f22064c0be8deb05ee378203ac835074101be00d8aaa80c3173c00d806080cf006c6fa843f1d6e3c0494280570ef9012e00d86db0dca1e2201dc01b02ea0202019c05f00a219348f6402f876a0f04097402980de075a00dc03b003603cc003804b00ea070c0e081b11bb237940198e230ae600bc0148e2a805f03cc017809900960704033801b027205d42ea849925fe286441082ad100e143c9544075803603cc01d804b02ea01d4042800b1c4e)) (q (ReplayFast.packedGroup 6 0x3400080150013002c3658008801b00440058001002605f40064011802a0002006c0110082053a000c00b0002001c002802500061b2c0064005809a001416086c70011005e04c8df48007000c05140118036004200ac00304d5004e0019158801b006c7bc4001803600047bf4009800238aa002c01b009a001436181f2800b01340008003013209ac00240038036000c079801703e5000e00486cb0006002c03e4003802a03cc009800d018e073c26c801700063e040ea93f51da1000e079800d018e073c26a84d9002e3dbc0c3832701ce064c00380150012004c01c86bd1f161b1c0db82fd0006544c9a940038086061c00380030bce0804a04813702cd005e3658008802b03cc004800d000e124426c809680130004006801303c60574715801b0002003400980150336123c248849701ae3dfc6a48d451e62064c17a820d006a1fd43f888330fd603cc09c82a1232200fc00480490e4e098200ac015000208847ba4015810e004c00681e3020a00340f081e28027004c36580f309b2002c712801b1ef23a9402780e280270004009800b1c55004e00d80010026013c7c3401380023aac00d80010ac5003604c800d001f0004049400d912203ca002c6c71e15000600680150036003c04180010f5e00343c780f3013204c42778edb002e004c00380190fea21ac00e8f5d033a0be49a883f1003e00cc00281cf0ace13049df840a803f005c062801d802600643f9888b001e000400680990eba510c3378ef48027006c000800d0f5e1e3c00980be8033003c079802d0132020c85392590155005e00780f3000e005c11f8158802f006c00b8001001a1ebc3c780130561005e00d80010f5e00340cb878e8027004c00680158132076a009c01b000200343d784ef0f1a1c3481980f3013204c40788013003600343d780010f1e03cc31a885b0d6a21940174013966a190c59b400f8036003404c800b1bea003c008400d801a0c3400d8013001a00043d780150e32007200ac01b003e0064009800d00021ebc94690950cea092c0f080e504fa005c010801526420adc1fc84eb013e05ca010c0010f5e40e40c2900c803f006c009800d00021ebc38a801d8cea1e2200cc01b002601943d78001009601c4006844b089e00e404c80b5037a006400e81f50d490076946827704a2028200cc0010872113c006809f21b9004e0068001106e1b0c009868b0001004e079811b001a0c7c00087830f5e207435a801326da2ab499d8014802703cc01c80010f5e1cac81c900d00a200a449390f0801b003435a800d0d72006c3d780011e3e00340098007013203cc0299513003a006422c8a5d14ae1264ab940198002003400e801b0032004c00680010f5e04a43a8844501ca234a00cc00d026a006200ec44f087204a200cc001001a1ebc26280a5003e0812009c01b0002004c22a87af013205d4005800d0d6a0abc10294550569004e00d800b0132003400087af0d6a00641578719002604a200cc01b00021ebc35a864a80270fe400d817504925154102400d81e6001c00e80010032004c0158099001a0084011802709320d6441e87ef0062006c009802b003a003400c80010042008c013800b0021009e04c80c50f323c22011c68f1619008600580990152006c00e8019002600ac005800d00420044000875d05ea008c01387991691009e00d8f3301c223ca011c01b0b9a174c7994021801a00043ae802305ea00842e68f3a8047006c005800d0021008600d82f51e76022479b401d80321b0ca89800680331ebc0b6801b002600ac006801d0f5e0004157864b006e032402f802300fe002c0038099019600ec85387f31116008438c80710eba14dc0308fa5024a4ef40508eb7064e0a5c013806d003100de00d8013001a1ebc0008f1f000e0074325870d0cbe019404c8499007a18cc2ea83c3016a054401b403d803612643d7800100e2026402f807f004601847d2803680470264011403b8036026400580111be9007600d87af00023c7c325870d0cbe019403883b3076218cc29b807e8033002c04c80010eba00646fa80cb0042429c3fa87f31166222c784940d1d1e3c540cc85c48033006c00087af0c961c3424c82650542006400e803b2b463cda01dc49900021d740a4811f1e7100760058e028033006c00580990569005600d800b0132071c12488d2801b006c00087af003a01c4009802b001a006400a806f0016075c03380070932006c00087af0c961c643ae804f0baa0b6c22883e7021100be043811a803b004c0068019007200043b98783003a16242bd86f90bb6021c000801d0d22004c00680190ee600e434385890af61b0c3c186f90bbe011200ec0010f061ebc00e86c30e710076361801b062a0004009802b001a002c3d780072a260074342803d26da0bb421c844504ca00ec469401d8026003400c8015076218c400087830ee600e434282712831006600d80010f5e1cb436d86e70e5200bc02580072392183c5a58d550572336200ac0010f5e3f3c00080190886116408787af001a0e24178800b007200ac0098047062a015c05c80db05de0624330805d02da234c3118007002a099400382a100021d7400e806b2112380a023c0190072007c127818905aa028200cc01b007200ac00980010f5e011c02d8f1f00ae018c03280190cbe0162011c7af00a9) (q (ReplayFast.packedGroup 1 0x40018099001d000e001800101323c12001c001000a000c00580168003001400088210fde050c004800b03d50026002800110421fbc0a180088003) (ReplayFast.packedGroup 0 0xf3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31938 : (runProg 6 (evenMask 217) (s31938,get4 s31938 0) p31938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z770,(R Z4984 u112 112),Z770,Z770⟩,⟨(R u85 Z1493 85),(R Z5733 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2578,Z6948,Z2578,Z2578⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3706,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z941 27),Z5109,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z6086,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),(R (R Z7178 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,⟨Z1113,Z5310,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z6472,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z7447 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z677,Z4644,Z677,Z677⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5478,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R (R Z7759 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z793,(R Z5022 u112 112),Z793,Z793⟩,⟨Z1514,(R Z5840 u112 112),Z1514,Z1514⟩,⟨Z2626,(R (R Z6995 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3783,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1001,(R Z5141 u112 112),Z1001,Z1001⟩,⟨Z1636,Z6154,Z1636,Z1636⟩,⟨(R Z2831 u56 56),(R (R Z7251 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1140,Z5346,Z1140,Z1140⟩,⟨(R Z2166 u108 108),(R (R Z6536 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2998,(R (R Z7512 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z698,Z4732,Z698,Z698⟩,⟨Z1356,(R Z5525 u112 112),Z1356,Z1356⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z6819 u34 34) u98 98),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3247,Z7849,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,Z5060,Z830,Z830⟩,⟨Z1534,Z5986,Z1534,Z1534⟩,⟨(R u36 Z2657 36),Z7035,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1029,Z5181,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6251,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2896 120),(R (R Z7333 u34 34) u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z602,Z4412,Z602,Z602⟩,⟨(R u85 Z1190 85),(R Z5397 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2226 44),(R (R Z6562 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3103 u108 108),Z7640,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z716,Z4924,Z716,Z716⟩,⟨(R u91 Z1389 91),Z5584,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2434 u103 103),Z6853,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z904,Z5085,Z904,Z904⟩,⟨Z1551,Z6026,Z1551,Z1551⟩,⟨Z2700,Z7113,Z2700,Z2700⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u85 Z1081 85),Z5244,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1882 37),Z6354,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2933 121),Z7390,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨(R u72 Z1235 72),Z5432,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2242 44),Z6682,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3172,(R (R Z7694 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z739,Z4954,Z739,Z739⟩,⟨(R u91 Z1423 91),Z5662,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),Z6918,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z774,Z4993,Z774,Z774⟩,⟨Z1502,Z5741,Z1502,Z1502⟩,⟨(R Z2588 u98 98),Z6956,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3745,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z5119,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),Z6111,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2788,Z7191,Z2788,Z2788⟩⟩,⟨⟨Z508,Z4160,Z508,Z508⟩,⟨(R u85 Z1123 85),Z5321,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u121 Z2106 121),(R (R Z6493 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R (R Z7451 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,(R Z4668 u112 112),Z681,Z681⟩,⟨Z1330,(R Z5492 u112 112),Z1330,Z1330⟩,⟨Z2341,Z6765,Z2341,Z2341⟩,⟨Z3205,(R (R Z7763 u34 34) u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3479,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z801 u8 8),(R Z5029 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1518,(R Z5851 u112 112),Z1518,Z1518⟩,⟨Z2639,(R (R Z6999 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3789,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1008,(R Z5158 u112 112),Z1008,Z1008⟩,⟨Z1647,Z6166,Z1647,Z1647⟩,⟨(R u120 Z2839 120),(R (R Z7255 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨Z1155,Z5352,Z1155,Z1155⟩,⟨Z2170,(R (R Z6548 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7526 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z703,Z4907,Z703,Z703⟩,⟨(R u27 Z1371 27),(R Z5535 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2382,(R (R Z6829 u34 34) u98 98),Z2382,Z2382⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u65 Z859 65),Z5065,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1538,(R (R Z5992 u34 34) u98 98),Z1538,Z1538⟩,⟨(R u36 Z2667 36),(R (R Z7043 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z424 1),Z3841,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1036,Z5190,Z1036,Z1036⟩,⟨Z1811,Z6294,Z1811,Z1811⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7349,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z612,Z4436,Z612,Z612⟩,⟨Z1202,(R Z5402 u112 112),Z1202,Z1202⟩,⟨(R u44 Z2230 44),(R (R Z6567 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3118 57),(R (R Z7648 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z720,(R Z4930 u112 112),Z720,Z720⟩,⟨(R u91 Z1393 91),Z5595,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),Z6874,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3602,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z914,Z5090,Z914,Z914⟩,⟨(R u27 Z1559 27),Z6040,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),(R (R Z7128 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z485,Z3890,Z485,Z485⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5252,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R (R Z6363 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),Z7399,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u72 Z1241 72),Z5445,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2278 37),Z6702,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,Z7721,Z3178,Z3178⟩⟩,⟨⟨Z750,Z4963,Z750,Z750⟩,⟨(R u91 Z1427 91),(R Z5687 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2542,Z6928,Z2542,Z2542⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,Z4997,Z778,Z778⟩,⟨Z1506,Z5751,Z1506,Z1506⟩,⟨(R Z2592 u98 98),Z6979,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z300,Z3750,Z300,Z300⟩,⟨(R u91 Z977 91),Z5127,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,(R (R Z6130 u34 34) u98 98),Z1620,Z1620⟩,⟨Z2797,Z7200,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z4188,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1128 85),Z5329,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2118 44),Z6498,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2975 121),Z7476,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z685,Z4684,Z685,Z685⟩,⟨Z1347,Z5498,Z1347,Z1347⟩,⟨(R Z2351 u38 38),Z6779,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3209,(R (R Z7767 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z806,(R Z5040 u112 112),Z806,Z806⟩,⟨Z1526,Z5872,Z1526,Z1526⟩,⟨Z2645,Z7022,Z2645,Z2645⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3814,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1015,Z5170,Z1015,Z1015⟩,⟨Z1654,(R (R Z6193 u34 34) u98 98),Z1654,Z1654⟩,⟨(R Z2858 u103 103),Z7290,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4343 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1168,Z5361,Z1168,Z1168⟩,⟨Z2211,(R (R Z6553 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u44 Z3069 44),(R (R Z7530 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z707,Z4912,Z707,Z707⟩,⟨(R u91 Z1380 91),(R Z5566 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R Z6843 u34 34) u98 98),Z2420,Z2420⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u65 Z872 65),Z5071,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1542,Z6009,Z1542,Z1542⟩,⟨(R u120 Z2678 120),Z7068,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3864,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1040,Z5205,Z1040,Z1040⟩,⟨(R Z1815 u100 100),(R (R Z6311 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7358 u34 34) u98 98),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4460,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1222 u8 8),Z5407,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6598,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z3138 121),Z7674,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z725,Z4935,Z725,Z725⟩,⟨(R u27 Z1397 27),Z5606,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2448 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3615,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z922,Z5096,Z922,Z922⟩,⟨(R u27 Z1566 27),(R (R Z6061 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7134 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,⟨Z1095,(R Z5292 u112 112),Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z6390,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),Z7409,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4592,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5455,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u37 Z2291 37),Z6714,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3192,(R (R Z7738 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z754,Z4970,Z754,Z754⟩,⟨Z1447,Z5695,Z1447,Z1447⟩,⟨Z2559,Z6934,Z2559,Z2559⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,(R Z5005 u112 112),Z784,Z784⟩,⟨Z1510,(R Z5796 u112 112),Z1510,Z1510⟩,⟨Z2606,Z6988,Z2606,Z2606⟩⟩,⟨⟨(R Z324 u8 8),Z3763,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z985,Z5135,Z985,Z985⟩,⟨Z1626,Z6149,Z1626,Z1626⟩,⟨(R Z2827 u56 56),(R (R Z7238 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1132,Z5338,Z1132,Z1132⟩,⟨Z2150,Z6526,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7486,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨Z1352,Z5518,Z1352,Z1352⟩,⟨Z2361,(R (R Z6796 u34 34) u98 98),Z2361,Z2361⟩,⟨Z3219,Z7835,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,Z5049,Z815,Z815⟩,⟨Z1530,Z5966,Z1530,Z1530⟩,⟨(R u36 Z2650 36),Z7028,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3820,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1025,(R Z5176 u112 112),Z1025,Z1025⟩,⟨Z1659,Z6228,Z1659,Z1659⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7301,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4360,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1186 85),Z5371,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2220 u108 108),(R (R Z6557 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3099 u108 108),Z7558,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z712,Z4918,Z712,Z712⟩,⟨(R u91 Z1384 91),(R Z5571 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6847 u34 34) u98 98),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,Z5079,Z894,Z894⟩,⟨Z1546,Z6015,Z1546,Z1546⟩,⟨(R u120 Z2686 120),(R (R Z7085 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,⟨(R u85 Z1072 85),Z5232,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6336,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u57 Z2929 57),Z7367,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z631,(R Z4488 u112 112),Z631,Z631⟩,⟨(R (R Z1227 u8 8) u56 56),Z5417,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6666,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z3150 121),(R (R Z7688 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z731,(R Z4945 u112 112),Z731,Z731⟩,⟨(R u27 Z1403 27),Z5644,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2497 57),(R (R Z6907 u34 34) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3303⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3661,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z932,Z5101,Z932,Z932⟩,⟨(R u91 Z1584 91),Z6066,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2771,Z7167,Z2771,Z2771⟩⟩,⟨⟨Z498,Z4076,Z498,Z498⟩,⟨Z1109,(R Z5297 u112 112),Z1109,Z1109⟩,⟨(R u37 Z1974 37),(R (R Z6454 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),Z7440,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z673,Z4616,Z673,Z673⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5461,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z6748,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3197,(R (R Z7755 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z764,Z4978,Z764,Z764⟩,⟨(R u85 Z1481 85),(R Z5718 u112 112),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2567 u34 34),Z6942,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4985,Z771,Z771⟩,⟨Z1496,(R Z5735 u112 112),Z1496,Z1496⟩,⟨Z2580,(R (R Z6949 u34 34) u98 98),Z2580,Z2580⟩⟩,⟨⟨Z247,Z3727,Z247,Z247⟩,⟨(R u27 Z945 27),Z5113,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),Z6090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7182,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨Z1114,Z5316,Z1114,Z1114⟩,⟨(R u121 Z2096 121),Z6478,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z678,(R Z4652 u112 112),Z678,Z678⟩,⟨Z1307,Z5479,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6758,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,(R (R Z7760 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,Z5026,Z796,Z796⟩,⟨Z1515,(R Z5841 u112 112),Z1515,Z1515⟩,⟨Z2630,(R (R Z6996 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3784,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1002,Z5145,Z1002,Z1002⟩,⟨Z1642,Z6158,Z1642,Z1642⟩,⟨(R u120 Z2833 120),(R (R Z7252 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1141,Z5347,Z1141,Z1141⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6545 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7519,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z700,Z4904,Z700,Z700⟩,⟨Z1357,Z5526,Z1357,Z1357⟩,⟨(R (R Z2379 u102 102) u112 112),Z6820,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3251,Z7852,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z833 1),Z5061,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1535,(R (R Z5989 u34 34) u98 98),Z1535,Z1535⟩,⟨(R u36 Z2661 36),Z7036,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3833,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1030,Z5182,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6256 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7341,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z603,Z4416,Z603,Z603⟩,⟨Z1194,(R Z5398 u112 112),Z1194,Z1194⟩,⟨(R u44 Z2227 44),(R (R Z6564 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3105,(R (R Z7643 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z717,Z4925,Z717,Z717⟩,⟨(R u91 Z1390 91),Z5587,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),Z6870,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z906,Z5086,Z906,Z906⟩,⟨Z1552,Z6030,Z1552,Z1552⟩,⟨(R u37 Z2703 37),Z7114,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨(R u85 Z1083 85),Z5245,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1885 37),Z6358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7392,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,Z4524,Z645,Z645⟩,⟨(R u120 Z1236 120),(R Z5436 u112 112),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6690,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3173,(R (R Z7695 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z740,Z4955,Z740,Z740⟩,⟨(R u91 Z1424 91),Z5674,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),Z6921,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z775,Z4994,Z775,Z775⟩,⟨Z1503,Z5745,Z1503,Z1503⟩,⟨Z2589,Z6971,Z2589,Z2589⟩⟩,⟨⟨(R Z272 u38 38),Z3746,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z970 91),(R Z5120 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1603,Z6114,Z1603,Z1603⟩,⟨(R u120 Z2790 120),(R (R Z7192 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z509,(R Z4164 u112 112),Z509,Z509⟩,⟨(R u85 Z1125 85),Z5324,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2109 121),(R (R Z6494 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),(R (R Z7452 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z682,(R Z4671 u112 112),Z682,Z682⟩,⟨Z1331,(R Z5493 u112 112),Z1331,Z1331⟩,⟨Z2342,Z6767,Z2342,Z2342⟩,⟨Z3206,(R (R Z7764 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3483,Z35,Z35⟩,⟨(R Z802 u8 8),Z5030,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1519,(R Z5852 u112 112),Z1519,Z1519⟩,⟨Z2641,(R (R Z7000 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3792,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1011,Z5159,Z1011,Z1011⟩,⟨Z1648,Z6174,Z1648,Z1648⟩,⟨(R u120 Z2841 120),(R (R Z7256 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨Z1157,(R Z5356 u112 112),Z1157,Z1157⟩,⟨(R u44 Z2175 44),(R (R Z6549 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7527 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,Z4908,Z704,Z704⟩,⟨(R u27 Z1377 27),Z5537,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2398,Z6833,Z2398,Z2398⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5066 u112 112),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1539,Z5993,Z1539,Z1539⟩,⟨(R u120 Z2674 120),Z7048,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1037,Z5191,Z1037,Z1037⟩,⟨(R (R Z1812 u100 100) u103 103),Z6306,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7353 u34 34) u98 98),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4444 u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1203,Z5403,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6568 u34 34) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z3132 121),(R (R Z7649 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z721,Z4931,Z721,Z721⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨(R u44 Z2442 44),Z6876,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3291⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3603,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z918,Z5091,Z918,Z918⟩,⟨(R u27 Z1560 27),Z6042,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7131 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z486,Z3891,Z486,Z486⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5255,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z6364 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4544,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u120 Z1242 120),(R Z5447 u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2281 37),Z6704,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3180,(R (R Z7735 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z751,Z4964,Z751,Z751⟩,⟨(R u91 Z1428 91),(R Z5688 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2548,Z6929,Z2548,Z2548⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z4999,Z780,Z780⟩,⟨Z1507,Z5752,Z1507,Z1507⟩,⟨(R Z2593 u98 98),(R (R Z6982 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z321 u8 8),Z3754,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z979 91),Z5129,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,(R (R Z6131 u34 34) u98 98),Z1621,Z1621⟩,⟨(R Z2804 u102 102),(R (R Z7205 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z524 27),Z4220,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1129 85),(R Z5333 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2124,Z6510,Z2124,Z2124⟩,⟨(R u121 Z2976 121),Z7477,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,Z4688,Z686,Z686⟩,⟨Z1348,Z5509,Z1348,Z1348⟩,⟨(R Z2353 u38 38),(R (R Z6783 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3210,(R (R Z7768 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z808 72),(R Z5041 u112 112),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1527,Z5954,Z1527,Z1527⟩,⟨Z2646,Z7023,Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3816,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1016,(R Z5172 u112 112),Z1016,Z1016⟩,⟨Z1656,(R (R Z6194 u34 34) u98 98),Z1656,Z1656⟩,⟨(R u120 Z2886 120),Z7292,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z576,(R Z4344 u112 112),Z576,Z576⟩,⟨(R u85 Z1175 85),(R Z5366 u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2214,(R (R Z6554 u34 34) u98 98),Z2214,Z2214⟩,⟨Z3074,Z7552,Z3074,Z3074⟩⟩,⟨⟨Z709,Z4913,Z709,Z709⟩,⟨(R u91 Z1381 91),(R Z5567 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,(R (R Z6844 u34 34) u98 98),Z2421,Z2421⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5073,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1543,Z6011,Z1543,Z1543⟩,⟨(R u120 Z2680 120),Z7071,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6312 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u120 Z2907 120),(R (R Z7359 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z617 u108 108),Z4464,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5409,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2235 44),Z6658,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3142 121),Z7675,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z726,Z4939,Z726,Z726⟩,⟨(R u27 Z1398 27),Z5607,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2451,Z6901,Z2451,Z2451⟩,Z3297⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3616,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z929,Z5097,Z929,Z929⟩,⟨(R u27 Z1570 27),(R (R Z6062 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7135 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z495,Z4064,Z495,Z495⟩,⟨Z1106,(R Z5293 u112 112),Z1106,Z1106⟩,⟨(R u37 Z1971 37),Z6394,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),(R (R Z7424 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4596 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5457 u112 112),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u101 Z2304 101),(R (R Z6721 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,(R (R Z7739 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z760,(R Z4972 u112 112),Z760,Z760⟩,⟨(R Z1469 u21 21),Z5696,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2562 u34 34),Z6935,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z5010,Z787,Z787⟩,⟨Z1511,(R Z5799 u112 112),Z1511,Z1511⟩,⟨Z2616,Z6989,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z331 72),Z3775,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z989,Z5136,Z989,Z989⟩,⟨Z1628,Z6150,Z1628,Z1628⟩,⟨(R Z2828 u56 56),Z7242,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1135,Z5339,Z1135,Z1135⟩,⟨Z2162,(R (R Z6533 u34 34) u98 98),Z2162,Z2162⟩,⟨(R u121 Z2980 121),Z7501,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z690,Z4708,Z690,Z690⟩,⟨Z1353,Z5519,Z1353,Z1353⟩,⟨Z2362,Z6801,Z2362,Z2362⟩,⟨Z3233,Z7840,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z817 72),Z5054,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1531,Z5973,Z1531,Z1531⟩,⟨Z2651,Z7029,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z400 72),Z3823,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1026,(R Z5177 u112 112),Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6234,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2892 120),Z7303,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z592,Z4364,Z592,Z592⟩,⟨(R u85 Z1187 85),Z5372,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2221 u108 108),(R (R Z6558 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3100,Z7559,Z3100,Z3100⟩⟩,⟨⟨Z713,Z4919,Z713,Z713⟩,⟨(R u91 Z1385 91),Z5572,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2430 u103 103) u112 112),Z6850,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z896,(R Z5081 u112 112),Z896,Z896⟩,⟨Z1547,Z6016,Z1547,Z1547⟩,⟨Z2688,Z7090,Z2688,Z2688⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨(R u85 Z1073 85),Z5235,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1879 37),Z6338,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),Z7384,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z639,Z4504,Z639,Z639⟩,⟨(R u120 Z1231 120),(R Z5424 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2239 44),Z6668,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3155,(R (R Z7691 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z732,Z4946,Z732,Z732⟩,⟨(R u27 Z1404 27),(R Z5656 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),Z6911,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3663,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z933,Z5103,Z933,Z933⟩,⟨(R u91 Z1585 91),Z6078,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7169,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,⟨Z1110,Z5300,Z1110,Z1110⟩,⟨(R u57 Z2067 57),(R (R Z6455 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7441,Z2946,Z2946⟩⟩,⟨⟨Z674,Z4620,Z674,Z674⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6750,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,(R (R Z7756 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z765,Z4979,Z765,Z765⟩,⟨(R u85 Z1482 85),Z5722,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2568,Z6943,Z2568,Z2568⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,Z4986,Z772,Z772⟩,⟨Z1500,(R Z5736 u112 112),Z1500,Z1500⟩,⟨Z2582,Z6950,Z2582,Z2582⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3742,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z5115,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),Z6094,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2781 120),Z7183,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,⟨Z1115,Z5318,Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z6482,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z7449 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z679,(R Z4656 u112 112),Z679,Z679⟩,⟨Z1324,(R Z5488 u112 112),Z1324,Z1324⟩,⟨Z2325,Z6759,Z2325,Z2325⟩,⟨Z3203,(R (R Z7761 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3473,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z798 u8 8),Z5027,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1516,(R Z5844 u112 112),Z1516,Z1516⟩,⟨Z2632,(R (R Z6997 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z384 72),Z3786,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1003,Z5146,Z1003,Z1003⟩,⟨Z1644,Z6160,Z1644,Z1644⟩,⟨(R u120 Z2834 120),(R (R Z7253 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1147,Z5349,Z1147,Z1147⟩,⟨(R Z2168 u98 98),(R (R Z6546 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7522 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z701,Z4905,Z701,Z701⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R Z2380 u102 102),Z6824,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3258⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,⟨(R u1 Z840 1),Z5062,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1536,(R (R Z5990 u34 34) u98 98),Z1536,Z1536⟩,⟨Z2662,Z7037,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z417 1),Z3835,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1031,Z5184,Z1031,Z1031⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6278,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2898 120),(R (R Z7343 u34 34) u98 98),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z605,Z4420,Z605,Z605⟩,⟨Z1199,(R Z5400 u112 112),Z1199,Z1199⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6565 u34 34) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z3106 57),(R (R Z7646 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z718,Z4926,Z718,Z718⟩,⟨(R u91 Z1391 91),Z5589,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2438,Z6872,Z2438,Z2438⟩,(R Z3286 u56 56)⟩⟩,⟨⟨⟨Z139,Z3595,Z139,Z139⟩,⟨Z910,Z5088,Z910,Z910⟩,⟨(R u27 Z1554 27),Z6034,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),Z7115,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨(R u85 Z1086 85),Z5249,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6361 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7395,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,(R Z4528 u112 112),Z647,Z647⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5441,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u44 Z2246 44),Z6694,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3174,(R (R Z7696 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z747,Z4957,Z747,Z747⟩,⟨(R u91 Z1425 91),Z5675,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2537,(R (R Z6922 u34 34) u98 98),Z2537,Z2537⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,(R Z4995 u112 112),Z776,Z776⟩,⟨Z1504,Z5746,Z1504,Z1504⟩,⟨(R Z2590 u98 98),(R (R Z6972 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u72 Z287 72),Z3747,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z971 91),Z5122,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨(R u120 Z2792 120),Z7196,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z510,Z4180,Z510,Z510⟩,⟨(R u85 Z1126 85),Z5326,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2112,(R (R Z6495 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u121 Z2973 121),Z7474,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z683,(R Z4672 u112 112),Z683,Z683⟩,⟨Z1344,Z5494,Z1344,Z1344⟩,⟨Z2345,(R (R Z6769 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3207,(R (R Z7765 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3486,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z803 u8 8),Z5033,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,Z5854,Z1521,Z1521⟩,⟨Z2642,Z7006,Z2642,Z2642⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3810,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1012,Z5163,Z1012,Z1012⟩,⟨Z1651,Z6178,Z1651,Z1651⟩,⟨Z2845,Z7281,Z2845,Z2845⟩⟩,⟨⟨Z567,Z4320,Z567,Z567⟩,⟨Z1158,Z5357,Z1158,Z1158⟩,⟨Z2207,(R (R Z6550 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7528 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,Z4909,Z705,Z705⟩,⟨(R u91 Z1378 91),Z5540,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,(R (R Z6839 u34 34) u98 98),Z2404,Z2404⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u65 Z866 65),Z5067,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1540,Z5995,Z1540,Z1540⟩,⟨Z2675,(R (R Z7058 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1038,Z5192,Z1038,Z1038⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6309 u34 34) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2903 120),(R (R Z7356 u34 34) u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4448,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6586,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z3136 121),(R (R Z7650 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z723,Z4932,Z723,Z723⟩,⟨(R u27 Z1395 27),(R Z5601 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,Z6878,Z2445,Z2445⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3613,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z920,Z5093,Z920,Z920⟩,⟨(R u27 Z1564 27),Z6046,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2738 101),(R (R Z7132 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5261 u112 112),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6378,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2939 121),Z7402,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4548,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5451,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u37 Z2284 37),Z6706,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3181,(R (R Z7736 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z752,Z4967,Z752,Z752⟩,⟨(R u91 Z1429 91),(R Z5690 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2552,Z6930,Z2552,Z2552⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z5000,Z781,Z781⟩,⟨Z1508,(R Z5789 u112 112),Z1508,Z1508⟩,⟨Z2594,Z6983,Z2594,Z2594⟩⟩,⟨⟨(R Z322 u8 8),Z3756,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z980 91),(R Z5131 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,(R (R Z6132 u34 34) u98 98),Z1622,Z1622⟩,⟨Z2806,Z7209,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),(R Z4228 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1130 85),Z5334,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2129 44),Z6512,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2977 121),Z7480,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z687,Z4692,Z687,Z687⟩,⟨Z1350,Z5510,Z1350,Z1350⟩,⟨(R Z2354 u38 38),Z6794,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,Z5042,Z809,Z809⟩,⟨Z1528,Z5958,Z1528,Z1528⟩,⟨Z2647,Z7024,Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3817,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1018,(R Z5173 u112 112),Z1018,Z1018⟩,⟨Z1657,(R (R Z6195 u34 34) u98 98),Z1657,Z1657⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7296,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u44 Z578 44),Z4348,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1176 85),Z5367,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2217 u108 108),(R (R Z6555 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3091,Z7554,Z3091,Z3091⟩⟩,⟨⟨Z710,(R Z4914 u112 112),Z710,Z710⟩,⟨(R u91 Z1382 91),(R Z5569 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,(R (R Z6845 u34 34) u98 98),Z2424,Z2424⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z5075,Z883,Z883⟩,⟨Z1544,Z6013,Z1544,Z1544⟩,⟨Z2682,(R (R Z7072 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u85 Z1069 85),(R Z5215 u112 112),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6326,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u57 Z2916 57),(R (R Z7360 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R (R Z1225 u8 8) u56 56),Z5415,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2236 44),Z6660,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3143 121),Z7676,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z728,Z4940,Z728,Z728⟩,⟨(R u27 Z1399 27),(R Z5636 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2454 44),Z6902,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3620,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z930,Z5099,Z930,Z930⟩,⟨(R u27 Z1572 27),(R (R Z6063 u34 34) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7136 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,⟨Z1107,(R Z5295 u112 112),Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6398,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),(R (R Z7434 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5458,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z6738 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,(R (R Z7740 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z761,Z4976,Z761,Z761⟩,⟨Z1470,Z5699,Z1470,Z1470⟩,⟨(R Z2564 u34 34),(R (R Z6936 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z789,Z5011,Z789,Z789⟩,⟨Z1512,Z5805,Z1512,Z1512⟩,⟨Z2618,Z6990,Z2618,Z2618⟩⟩,⟨⟨(R u72 Z332 72),Z3776,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z992,Z5139,Z992,Z992⟩,⟨Z1629,Z6151,Z1629,Z1629⟩,⟨(R Z2829 u56 56),Z7246,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4280,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1138,Z5340,Z1138,Z1138⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6534 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨Z1354,Z5521,Z1354,Z1354⟩,⟨Z2374,Z6803,Z2374,Z2374⟩,⟨Z3234,Z7846,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z820 72),Z5055,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1532,Z5974,Z1532,Z1532⟩,⟨(R u36 Z2655 36),Z7030,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨Z1027,Z5178,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6238,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7304,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z593,Z4368,Z593,Z593⟩,⟨(R u85 Z1188 85),(R Z5383 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2224 44),(R (R Z6559 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3101 u108 108),Z7564,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z714,Z4921,Z714,Z714⟩,⟨(R u91 Z1387 91),Z5578,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6851,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z898,Z5082,Z898,Z898⟩,⟨Z1548,Z6018,Z1548,Z1548⟩,⟨(R u120 Z2691 120),Z7092,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨(R u85 Z1075 85),(R Z5240 u112 112),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1880 37),Z6340,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7385,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨Z1232,Z5425,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6674,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3158,(R (R Z7692 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z733,Z4947,Z733,Z733⟩,⟨(R u91 Z1421 91),Z5660,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),Z6915,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3668,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z934,Z5106,Z934,Z934⟩,⟨(R u91 Z1586 91),Z6080,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7173,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,⟨Z1111,Z5304,Z1111,Z1111⟩,⟨(R u57 Z2074 57),(R (R Z6456 u34 34) u98 98),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),Z7442,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,(R Z4624 u112 112),Z675,Z675⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5463,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6752,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,(R (R Z7757 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z766,Z4982,Z766,Z766⟩,⟨Z1483,(R Z5725 u112 112),Z1483,Z1483⟩,⟨Z2571,Z6944,Z2571,Z2571⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,Z4988,Z773,Z773⟩,⟨Z1501,(R Z5737 u112 112),Z1501,Z1501⟩,⟨Z2585,Z6953,Z2585,Z2585⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3743,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z964 91),Z5116,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),Z6098,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2784,Z7186,Z2784,Z2784⟩⟩,⟨⟨Z507,Z4156,Z507,Z507⟩,⟨(R u85 Z1122 85),(R Z5320 u112 112),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2102 121),Z6486,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),(R (R Z7450 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R Z4664 u112 112),Z680,Z680⟩,⟨Z1329,(R Z5491 u112 112),Z1329,Z1329⟩,⟨Z2329,Z6762,Z2329,Z2329⟩,⟨Z3204,(R (R Z7762 u34 34) u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z799 u8 8),Z5028,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1517,(R Z5850 u112 112),Z1517,Z1517⟩,⟨Z2636,(R (R Z6998 u34 34) u98 98),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z385 72),Z3787,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1006,Z5147,Z1006,Z1006⟩,⟨Z1646,Z6162,Z1646,Z1646⟩,⟨(R u120 Z2837 120),(R (R Z7254 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1148,Z5350,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6547 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7525 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z702,Z4906,Z702,Z702⟩,⟨(R u27 Z1364 27),Z5530,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6826,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z852 u21 21),Z5064,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1537,(R (R Z5991 u34 34) u98 98),Z1537,Z1537⟩,⟨(R u36 Z2663 36),Z7038,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u1 Z421 1),Z3837,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1035,Z5185,Z1035,Z1035⟩,⟨Z1791,Z6282,Z1791,Z1791⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7347,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z608,Z4428,Z608,Z608⟩,⟨Z1201,(R Z5401 u112 112),Z1201,Z1201⟩,⟨(R u44 Z2229 44),(R (R Z6566 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3112 57),(R (R Z7647 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z719,Z4928,Z719,Z719⟩,⟨(R u91 Z1392 91),(R Z5591 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2439,Z6873,Z2439,Z2439⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z911,Z5089,Z911,Z911⟩,⟨(R u27 Z1558 27),Z6038,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),(R (R Z7118 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5251 u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R (R Z6362 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),Z7397,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,Z4532,Z650,Z650⟩,⟨(R u120 Z1240 120),Z5443,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2276,Z6698,Z2276,Z2276⟩,⟨Z3175,Z7720,Z3175,Z3175⟩⟩,⟨⟨Z749,(R Z4959 u112 112),Z749,Z749⟩,⟨(R u91 Z1426 91),Z5684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2541,Z6926,Z2541,Z2541⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z4996,Z777,Z777⟩,⟨Z1505,Z5750,Z1505,Z1505⟩,⟨(R Z2591 u98 98),Z6973,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3749,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z973 91),Z5125,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1614,(R (R Z6129 u34 34) u98 98),Z1614,Z1614⟩,⟨(R u120 Z2794 120),Z7199,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z511,Z4184,Z511,Z511⟩,⟨(R u85 Z1127 85),Z5327,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R (R Z6496 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z7475,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z684,Z4676,Z684,Z684⟩,⟨Z1345,Z5496,Z1345,Z1345⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨Z3208,(R (R Z7766 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z805 72),(R Z5039 u112 112),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1524,Z5866,Z1524,Z1524⟩,⟨Z2644,Z7007,Z2644,Z2644⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3811,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1013,(R Z5165 u112 112),Z1013,Z1013⟩,⟨Z1653,Z6190,Z1653,Z1653⟩,⟨Z2847,Z7285,Z2847,Z2847⟩⟩,⟨⟨Z570,Z4328,Z570,Z570⟩,⟨Z1167,Z5360,Z1167,Z1167⟩,⟨Z2209,(R (R Z6551 u34 34) u98 98),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7529 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R u91 Z1379 91),(R Z5552 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z6842 u34 34) u98 98),Z2406,Z2406⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5070,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1541,Z6006,Z1541,Z1541⟩,⟨Z2677,Z7063,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1039,(R Z5201 u112 112),Z1039,Z1039⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6310 u34 34) u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7357 u34 34) u98 98),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4452,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨(R u44 Z2233 44),Z6590,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3137 121),(R (R Z7651 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z4934,Z724,Z724⟩,⟨(R u27 Z1396 27),Z5605,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2447 44),Z6881,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3294⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z921,(R Z5095 u112 112),Z921,Z921⟩,⟨(R u27 Z1565 27),Z6058,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2740 101),(R (R Z7133 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z489,Z4056,Z489,Z489⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5265,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6380,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),Z7408,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4552,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u120 Z1245 120),Z5452,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z2285 37),Z6710,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3182,(R (R Z7737 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z753,Z4968,Z753,Z753⟩,⟨(R u91 Z1430 91),(R Z5691 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2554,Z6932,Z2554,Z2554⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,Z5003,Z783,Z783⟩,⟨Z1509,Z5793,Z1509,Z1509⟩,⟨Z2600,Z6986,Z2600,Z2600⟩⟩,⟨⟨(R Z323 u8 8),Z3757,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z982 91),Z5132,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1623,Z6134,Z1623,Z1623⟩,⟨Z2824,(R (R Z7228 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z4256,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1131 85),Z5337,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2130 44),Z6518,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2978 121),Z7484,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z688,Z4700,Z688,Z688⟩,⟨Z1351,Z5516,Z1351,Z1351⟩,⟨(R Z2355 u38 38),Z6795,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3213,Z7791,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z811 72),Z5048,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1529,Z5962,Z1529,Z1529⟩,⟨Z2649,Z7025,Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3818,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1019,(R Z5175 u112 112),Z1019,Z1019⟩,⟨Z1658,Z6218,Z1658,Z1658⟩,⟨(R u120 Z2890 120),(R (R Z7297 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4352,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u85 Z1178 85),Z5370,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2219 u108 108),(R (R Z6556 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3096,Z7555,Z3096,Z3096⟩⟩,⟨⟨Z711,Z4916,Z711,Z711⟩,⟨(R u91 Z1383 91),(R Z5570 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R (R Z6846 u34 34) u98 98),Z2427,Z2427⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z887,Z5077,Z887,Z887⟩,⟨Z1545,Z6014,Z1545,Z1545⟩,⟨(R u120 Z2684 120),Z7077,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u85 Z1070 85),(R Z5228 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u36 Z1828 36),Z6334,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z2923 57),(R (R Z7361 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,Z4472,Z621,Z621⟩,⟨(R (R Z1226 u8 8) u56 56),Z5416,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6664,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z3144 121),Z7680,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z729,Z4943,Z729,Z729⟩,⟨(R u27 Z1400 27),Z5641,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z6906,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3642,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z931,Z5100,Z931,Z931⟩,⟨(R u91 Z1580 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,Z7159,Z2753,Z2753⟩⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,⟨Z1108,(R Z5296 u112 112),Z1108,Z1108⟩,⟨(R u37 Z1973 37),(R (R Z6453 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2944 121),Z7438,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z672,Z4612,Z672,Z672⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5459,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6743,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R (R Z7754 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z763,Z4977,Z763,Z763⟩,⟨(R u85 Z1475 85),Z5705,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2565 u34 34),Z6940,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,Z5021,Z790,Z790⟩,⟨Z1513,(R Z5820 u112 112),Z1513,Z1513⟩,⟨Z2623,(R (R Z6992 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z334 72),Z3780,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z995,Z5140,Z995,Z995⟩,⟨Z1635,Z6152,Z1635,Z1635⟩,⟨(R Z2830 u56 56),(R (R Z7248 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4288 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1139,Z5341,Z1139,Z1139⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6535 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7509,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨Z1355,Z5523,Z1355,Z1355⟩,⟨(R (R Z2376 u102 102) u112 112),Z6805,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3245,Z7848,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u112 112),Z5056,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1533,Z5975,Z1533,Z1533⟩,⟨Z2656,Z7034,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1028,Z5180,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6250,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7310 u34 34) u98 98),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z596,Z4380,Z596,Z596⟩,⟨(R u85 Z1189 85),Z5388,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6560 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R Z3102 u108 108),(R (R Z7633 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z715,Z4922,Z715,Z715⟩,⟨(R u91 Z1388 91),Z5579,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6852,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z901,Z5083,Z901,Z901⟩,⟨Z1549,Z6022,Z1549,Z1549⟩,⟨(R Z2697 u100 100),(R (R Z7108 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u85 Z1077 85),Z5241,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1881 37),Z6346,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2932 121),Z7386,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z642,Z4512,Z642,Z642⟩,⟨(R u120 Z1234 120),Z5431,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6678,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3166,(R (R Z7693 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z734,Z4949,Z734,Z734⟩,⟨(R u91 Z1422 91),Z5661,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),Z6917,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3670,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z935,(R Z5108 u112 112),Z935,Z935⟩,⟨(R u91 Z1590 91),Z6082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7177,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z501,(R Z4096 u112 112),Z501,Z501⟩,⟨Z1112,Z5305,Z1112,Z1112⟩,⟨Z2086,Z6458,Z2086,Z2086⟩,⟨(R u57 Z2948 57),(R (R Z7444 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,Z4640,Z676,Z676⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5474 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6753,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,(R (R Z7758 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z768,Z4983,Z768,Z768⟩,⟨(R u85 Z1487 85),Z5729,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2574,Z6947,Z2574,Z2574⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31938 ok31938)
