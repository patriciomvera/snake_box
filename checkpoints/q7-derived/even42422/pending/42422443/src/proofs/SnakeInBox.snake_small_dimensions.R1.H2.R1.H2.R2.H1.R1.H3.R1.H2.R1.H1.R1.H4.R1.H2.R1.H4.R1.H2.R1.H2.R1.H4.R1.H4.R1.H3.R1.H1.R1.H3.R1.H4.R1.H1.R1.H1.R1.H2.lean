import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s15126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11006410788) (lf 57349) (lf 57349)) (lf 134702859460773) (lf 70926084202545) (lf 8412670170690432434248)) (node (node (lf 1006739465) (lf 8560280138883256778800) (lf 1006739465) (lf 1006739465)) (lf 106115557171377) (lf 140754603163894) (lf 974916)) (node (lf 103914386186389) (lf 66526426882121) (lf 3227973) (lf 8559955859918876213260)) (node (lf 102266259734690) (lf 61029942616103) (lf 9371909843336049639448) (lf 96762929217550))) (node (node (node (lf 1409359877) (lf 129754184122416) (lf 1409359877) (lf 1409359877)) (lf 1368215) (lf 8389599349) (lf 1117009263874408532)) (node (lf 83418980840616371656237074) (lf 12027664485213765386246) (lf 70926889525313) (lf 12013060164)) (node (lf 52231030431759) (lf 6376104027) (lf 3211609) (lf 738667311011233804)) (node (lf 12685025453) (lf 62129454227529) (lf 9298023790048298139676) (lf 129749620408334))) (node (node (node (lf 4764803079) (lf 15838576708) (lf 4764803079) (lf 4764803079)) (lf 12819341499) (lf 2023639) (lf 1144052852273938544)) (node (lf 10671546503) (lf 876635) (lf 3244301) (lf 9127362568)) (node (lf 8412526040113757855906) (lf 12913288357932669026390) (lf 3244399) (lf 738671705165299726)) (node (lf 130303739076749) (lf 1049465172316979368) (lf 8486529186987256873000) (lf 96766955749396))) (node (node (node (lf 900812294652502150) (lf 14764720220) (lf 900812294652502150) (lf 900812294652502150)) (lf 139101174472885) (lf 68727732019293) (lf 127555362160654)) (node (lf 86871888846994) (lf 48933972254741) (lf 3195163) (lf 1044909887320686600)) (node (lf 92919941079177) (lf 57731139018789) (lf 7895981166252251250712) (lf 12616957966)) (node (lf 97318457409704) (lf 16913375460) (lf 9150611975841031946284) (lf 1062930883168223252)))) (node (node (node (node (lf 155655) (lf 11006623780) (lf 155655) (lf 155655)) (lf 9002839869819446395028) (lf 2056437) (lf 963880278936961096)) (node (node (lf 149536802717708) (lf 120952453644356) (lf 149536802717708) (lf 149536802717708)) (lf 1153027620231151792) (lf 70927023841401) (lf 1466456)) (node (lf 121508719730843) (lf 53332287332377) (lf 3162439) (lf 96766418878476)) (node (lf 1417261) (lf 135255434215590) (lf 7379454319987958022172) (lf 1062946276330831886))) (node (node (node (lf 2483134469) (lf 12617039932) (lf 2483134469) (lf 2483134469)) (lf 4362543129) (lf 16712114389) (lf 1117015860944175200)) (node (lf 6641530511650192507012) (lf 57729259987013) (lf 70926084087873) (lf 120958292295768)) (node (lf 1368227) (lf 68725718605853) (lf 3277149) (lf 76971720097804)) (node (lf 11611185293) (lf 57731139051561) (lf 9150539909450900865052) (lf 1044956066809085966))) (node (node (node (lf 10134560903) (lf 14764703814) (lf 10134560903) (lf 10134560903)) (lf 9224227824150620029082) (lf 66527500640313) (lf 98415418212360)) (node (lf 10330428896601853558792) (lf 5167947789) (lf 3162383) (lf 9127575560)) (node (lf 8412526040113757855876) (lf 1843297) (lf 3539315) (lf 81369766199310)) (node (lf 61026184060943) (lf 7449960547) (lf 9150620980841263448104) (lf 9932832788))) (node (node (node (lf 221195) (lf 15570108510) (lf 221195) (lf 221195)) (lf 4228341791) (lf 141304224768237) (lf 12013699092)) (node (lf 1286173) (lf 134154714497172) (lf 3309861) (lf 666609712007069708)) (node (lf 97318121808009) (lf 130307497681061) (lf 7896107267041817853976) (lf 14764703758)) (node (lf 483379) (lf 138554371768492) (lf 7822320306140008218676) (lf 90170288537626)))) (node (node (node (node (lf 1204357) (lf 140748495257636) (lf 1204357) (lf 1204357)) (lf 1564857) (lf 2023651) (lf 9150620998433449492552)) (node (node (lf 10403094675) (lf 1044956066809086022) (lf 10403094675) (lf 10403094675)) (lf 680003) (lf 70927023808609) (lf 15839158380)) (node (lf 121508719730829) (lf 53332287234073) (lf 3293511) (lf 9395961868)) (node (lf 33538393350157) (lf 57731273498665) (lf 9150341751067296202780) (lf 4698177550))) (node (node (node (lf 4630814725) (lf 127555966140476) (lf 4630814725) (lf 4630814725)) (lf 12416622761) (lf 16443547861) (lf 9372063005305799114848)) (node (lf 7822230220957683957892) (lf 57729259986953) (lf 141304224555201) (lf 9126920200)) (node (lf 55528894341157) (lf 105181121517887267174711324) (lf 3342687) (lf 1044912086343942156)) (node (lf 15906218125) (lf 66527500509225) (lf 6641602578033813061672) (lf 7382745102))) (node (node (node (lf 2751668233) (lf 901190) (lf 2751668233) (lf 2751668233)) (lf 68723570860085) (lf 1153058410315284664) (lf 16577036300)) (node (lf 101165338640532) (lf 1843401) (lf 3440913) (lf 140746616209416)) (node (lf 11745419399) (lf 17248821469) (lf 3187075) (lf 81371242594318)) (node (lf 12819243183) (lf 62129722662957) (lf 864785693971841068) (lf 129752305074196))) (node (node (node (lf 95118293049477) (lf 129757942218856) (lf 95118293049477) (lf 95118293049477)) (lf 17114341567) (lf 141304224522429) (lf 12013830180)) (node (lf 33537051025421) (lf 16510542034) (lf 3408183) (lf 990868890009583628)) (node (lf 101716705222793) (lf 134706081079461) (lf 8412670144302153367576) (lf 901134)) (node (lf 1466531) (lf 13503521126143666995246) (lf 9150593972437638709312) (lf 10335485978)))) (node (node (node (node (lf 1335443) (lf 11811881008) (lf 1335443) (lf 1335443)) (lf 1466535) (lf 1859795) (lf 8412679184486756958292)) (node (node (lf 7748434236364146507923) (lf 8707908158857985982556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97926681079912863791333380) (lf 70927023611969) (lf 17181335680)) (node (lf 990895282651824268) (lf 103971162662587912732344344) (lf 3260747) (lf 129751768203276)) (node (lf 59927477723173) (lf 66527500755017) (lf 7084360458003596869660) (lf 5906153486))) (node (node (node (lf 10000375941) (lf 720964) (lf 10000375941) (lf 10000375941)) (lf 16711622825) (lf 974951) (lf 1117019159479058534)) (node (lf 10671562903) (lf 57730333745161) (lf 3211529) (lf 84671522357256)) (node (lf 88255274414894044026257412) (lf 138553499295956) (lf 3260781) (lf 8707854071681992327180)) (node (lf 103915728511117) (lf 108807751488355205353373736) (lf 8412616109902717845544) (lf 129749754937358))) (node (node (node (lf 110512261243017) (lf 15570108504) (lf 110512261243017) (lf 110512261243017)) (lf 139100906021045) (lf 8389615675) (lf 974862)) (node (lf 85232590831888008332066826) (lf 117661972979858) (lf 3277077) (lf 74772696842248)) (node (lf 57727649128485) (lf 15504007331) (lf 3309953) (lf 84667093172238)) (node (lf 7583703085) (lf 110016824881924623630434348) (lf 900814490990870572) (lf 8707601874500905631764))) (node (node (node (lf 11544002701) (lf 8117360116132747804708) (lf 11544002701) (lf 11544002701)) (lf 1581121) (lf 9445872513900345131196) (lf 12617932860)) (node (lf 51129237020685) (lf 66526426882133) (lf 3350935) (lf 81373255860236)) (node (lf 8560118005452542083208) (lf 1099008066820260004) (lf 9371900836136794882072) (lf 90167335747598)) (node (lf 103916265447589) (lf 70926084202605) (lf 1135012667536048192) (lf 129752707727386))))) (node (node (node (node (node (lf 155653) (lf 11006427172) (lf 155653) (lf 155653)) (lf 6936804533563976614036) (lf 70926084186217) (lf 8486457146985404858440)) (node (node (lf 3288457229) (lf 8707854091473201627184) (lf 3288457229) (lf 3288457229)) (lf 141300197728433) (lf 1153061709118619838) (lf 2023492)) (node (lf 121506572230805) (lf 48934106505241) (lf 3260741) (lf 8707529812508821061644)) (node (lf 11678351522) (lf 135255501365474) (lf 9150593950447406153752) (lf 990888681219162126))) (node (node (node (lf 2483101701) (lf 11812061232) (lf 2483101701) (lf 2483101701)) (lf 2023591) (lf 8121131109) (lf 9150593984532266614870)) (node (lf 83418980840614172431630340) (lf 12027736542807803314182) (lf 70926621089889) (lf 127555362160708)) (node (lf 12751986838) (lf 6241869851) (lf 3277145) (lf 8117360102938608271372)) (node (lf 11879686285) (lf 62129454227497) (lf 900805694897848348) (lf 140746078863374))) (node (node (node (lf 4764852231) (lf 901188) (lf 4764852231) (lf 4764852231)) (lf 12685107355) (lf 2039929) (lf 806225706286743560)) (node (lf 14429708439) (lf 12175328519691929403402) (lf 3260685) (lf 9127378952)) (node (lf 8412490009117514285188) (lf 12913153249393756520478) (lf 3285391) (lf 792714901499052046)) (node (lf 130304812884109) (lf 1117020816129196200) (lf 1026913081534218280) (lf 103364025614356))) (node (node (node (lf 900812294652502148) (lf 127558113624156) (lf 900812294652502148) (lf 900812294652502148)) (lf 139100905971885) (lf 70926889492541) (lf 127551335628814)) (node (lf 102265185861787) (lf 51132995510293) (lf 3244315) (lf 8560280116893024223240)) (node (lf 97318121824393) (lf 59930162274341) (lf 7822230218754297856024) (lf 557070)) (node (lf 105564995961000) (lf 15906668716) (lf 1135001672419770412) (lf 1062930883168370708)))) (node (node (node (node (lf 286739) (lf 127554355527716) (lf 286739) (lf 286739)) (lf 9002857884217955877012) (lf 2007267) (lf 1026930673720262728)) (node (node (lf 149536802701320) (lf 129749620555844) (lf 149536802701320) (lf 149536802701320)) (lf 1153027620096901296) (lf 70927023841393) (lf 2023512)) (node (lf 103914386137229) (lf 66526426865737) (lf 3211591) (lf 103363488743436)) (node (lf 33538393350181) (lf 1908841) (lf 7822176177757792567324) (lf 103358656905230))) (node (node (node (lf 4630618117) (lf 12617187388) (lf 4630618117) (lf 4630618117)) (lf 8120639529) (lf 16712114357) (lf 1135030259722092640)) (node (lf 7822122132367603810436) (lf 40136939708425) (lf 116061638510494949099438144) (lf 127555362160728)) (node (lf 1859747) (lf 105181121531399715726983244) (lf 3162463) (lf 990868890010042380)) (node (lf 15906218149) (lf 66528037642313) (lf 1035913683719208988) (lf 1062970465587003406))) (node (node (node (lf 11208302727) (lf 770118) (lf 11208302727) (lf 11208302727)) (lf 1548349) (lf 113643749955258445950943288) (lf 1044933528968298504)) (node (lf 84122774184073) (lf 7315628109) (lf 3211535) (lf 127552476479496)) (node (lf 11745435815) (lf 53332690051161) (lf 3252619) (lf 990873288056143886)) (node (lf 61026049777679) (lf 8255299691) (lf 1116985074618597416) (lf 120956211920916))) (node (node (node (lf 1155085) (lf 15838576734) (lf 1155085) (lf 1155085)) (lf 8523341871) (lf 139105067180253) (lf 98416223518740)) (node (lf 15944730714125) (lf 134155184283796) (lf 3326245) (lf 9395355660)) (node (lf 128104984289445) (lf 134706081112293) (lf 900803495874592792) (lf 770062)) (node (lf 417827) (lf 62129856897071) (lf 7822320312737077985344) (lf 96767358402586)))) (node (node (node (node (lf 1335429) (lf 103365904662576) (lf 1335429) (lf 1335429)) (lf 1515687) (lf 2023603) (lf 1117002666804641864)) (node (node (lf 14161191059) (lf 1062970465587003462) (lf 14161191059) (lf 14161191059)) (lf 811075) (lf 70927023808577) (lf 16577822828)) (node (lf 846763051944411276) (lf 66526963769369) (lf 3342663) (lf 120955675049996)) (node (lf 59927477755949) (lf 66528037642343) (lf 7822194192156302082076) (lf 5906137102))) (node (node (node (lf 9463472261) (lf 129754989428796) (lf 9463472261) (lf 9463472261)) (lf 12416622745) (lf 16443547829) (lf 1035953266137808996)) (node (lf 7822230220957885309060) (lf 57730333745221) (lf 141303956119745) (lf 81372987424776)) (node (lf 88255274414894044227608610) (lf 139103322218709) (lf 3309929) (lf 1062926485121859596)) (node (lf 103915728511141) (lf 108807751488355205487820872) (lf 774711502401011752) (lf 140746079059982))) (node (node (node (lf 79791760605869319544422404) (lf 17180917830) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 68723839311925) (lf 1121531563521933496) (lf 1062947927746248716)) (node (lf 101165338640520) (lf 1835208) (lf 3178773) (lf 738665111585325064)) (node (lf 15503581351) (lf 17181712604) (lf 3219847) (lf 10334978062)) (node (lf 104465417232550) (lf 68727060930605) (lf 9371810775139363586092) (lf 9933013012))) (node (node (node (lf 94568470126724) (lf 15570157672) (lf 94568470126724) (lf 94568470126724)) (lf 12819325103) (lf 139104664527069) (lf 16577232932)) (node (lf 51129237069837) (lf 135254360342678) (lf 3522871) (lf 76972122292236)) (node (lf 128104984289417) (lf 1099008067021611234) (lf 954846691403137048) (lf 17180917774)) (node (lf 1466515) (lf 13503584177088541573166) (lf 9298167925027583557696) (lf 120956614574106)))) (node (node (node (node (lf 89070240841860) (lf 120958090969136) (lf 89070240841860) (lf 89070240841860)) (lf 1466519) (lf 1859763) (lf 9150548947436481200212)) (node (node (lf 1220629) (lf 1044956067211837532) (lf 1220629) (lf 1220629)) (lf 97926681115941660810297348) (lf 70926889590897) (lf 17181892736)) (node (lf 1302559) (lf 103972048106303450790821912) (lf 3293515) (lf 9396142092)) (node (lf 59926403915789) (lf 66527500754985) (lf 9297969746852769595420) (lf 120952453644302))) (node (node (node (lf 11074117765) (lf 14764703812) (lf 11074117765) (lf 11074117765)) (lf 16711622809) (lf 2040055) (lf 1144040757645934694)) (node (lf 10268893319) (lf 15638012041) (lf 3326217) (lf 90169080578056)) (node (lf 88255274414894044227608580) (lf 123160135106716) (lf 3309933) (lf 1044912086343991308)) (node (lf 130304812916909) (lf 136904835899561) (lf 8486403086197690269736) (lf 140746079191054))) (node (node (node (lf 756688309476966532) (lf 15838576728) (lf 756688309476966532) (lf 756688309476966532)) (lf 103916399599773) (lf 17114833147) (lf 2023438)) (node (lf 85232590957989897477251082) (lf 1744981) (lf 3326229) (lf 990866690986786824)) (node (lf 57727112224777) (lf 1876069) (lf 6346391613663047041048) (lf 84668301131790)) (node (lf 4362477609) (lf 110016824868412175078228012) (lf 9298059827641410191404) (lf 8117360107336654782484))) (node (node (node (lf 94568470126724) (lf 8707854084876131860516) (lf 94568470126724) (lf 94568470126724)) (lf 70922862567473) (lf 9335178535360133824700) (lf 16577429564)) (node (lf 51131384569877) (lf 48934106603545) (lf 3547567) (lf 666609715228344332)) (node (lf 8560118009301034107016) (lf 1099008067021611172) (lf 8265105198911463276568) (lf 1153011673150554126)) (node (lf 103916265447573) (lf 62129856946225) (lf 1144019866925006912) (lf 10335666202))))) (node (node (node (node (node (lf 286725) (lf 11006574628) (lf 286725) (lf 286725)) (lf 9002857885867424759972) (lf 62129722695729) (lf 954873079682203720)) (node (node (lf 3288457225) (lf 990888682427482160) (lf 3288457225) (lf 3288457225)) (lf 141300197695665) (lf 140754603131070) (lf 1466438)) (node (lf 103914386186381) (lf 66526426882073) (lf 3293509) (lf 84671790792716)) (node (lf 12483674284) (lf 1108013067185963174) (lf 1116976278525575192) (lf 96763331870734))) (node (node (node (lf 4630585349) (lf 140749300564016) (lf 4630585349) (lf 4630585349)) (lf 2023575) (lf 16980582645) (lf 9371954913417183887446)) (node (lf 83418980840616371454885892) (lf 1646665) (lf 70926621089857) (lf 129754385449028)) (node (lf 1335331) (lf 6376087579) (lf 3178845) (lf 990868890010025996)) (node (lf 15906250925) (lf 66527500738633) (lf 9150485866255372320796) (lf 127550328864782))) (node (node (node (lf 4764917767) (lf 17180917828) (lf 4764917767) (lf 4764917767)) (lf 16845873339) (lf 66528306077785) (lf 12013600776)) (node (lf 1253401) (lf 6241755205) (lf 3293453) (lf 9127526408)) (node (lf 8412526037914533249156) (lf 12913288357932669026334) (lf 3309935) (lf 846758097832804366)) (node (lf 8707709976289488437388) (lf 1117020815994978472) (lf 9150611973642008690728) (lf 9932668948))) (node (node (node (lf 106507) (lf 129757136912476) (lf 106507) (lf 106507)) (lf 9298023808194401632412) (lf 68727329366109) (lf 135805256138766)) (node (lf 102265051635858) (lf 121510330785941) (lf 3277083) (lf 1044909887320735752)) (node (lf 128104447402121) (lf 130307766132963) (lf 7896017195049270280216) (lf 573454)) (node (lf 105564995944616) (lf 16913375404) (lf 1144008871808729132) (lf 8560280123490093989908)))) (node (node (node (node (lf 548883) (lf 129753378816036) (lf 548883) (lf 548883)) (lf 93696104730989123072213014) (lf 2007251) (lf 9150611991234194735176)) (node (node (lf 1812111379) (lf 120952453791814) (lf 1812111379) (lf 1812111379)) (lf 565315) (lf 70927023841345) (lf 15570722920)) (node (lf 121506572181645) (lf 48933972287513) (lf 3227975) (lf 9395798028)) (node (lf 26941055082509) (lf 62129454243941) (lf 8486258964412544385052) (lf 103359999082510))) (node (node (node (lf 2483200005) (lf 120958896275516) (lf 2483200005) (lf 2483200005)) (lf 8120639513) (lf 16980549861) (lf 1144037459111051360)) (node (lf 7822230220957885309074) (lf 57730333745223) (lf 141304224751841) (lf 76974940848136)) (node (lf 29140078370853) (lf 105180088500219139439820828) (lf 3277151) (lf 1044912086343794700)) (node (lf 12684992653) (lf 66528037642281) (lf 9150620974244193681436) (lf 127550328913934))) (node (node (node (lf 91269532549255) (lf 15570108486) (lf 91269532549255) (lf 91269532549255)) (lf 35738222026805) (lf 1153058410315284712) (lf 1112516660436992008)) (node (lf 101715094446217) (lf 6241755149) (lf 3326223) (lf 129751499767816)) (node (lf 15503532199) (lf 70925010329693) (lf 3424633) (lf 1044916484389896206)) (node (lf 11142112670088899641358) (lf 1941613) (lf 1144006672785473576) (lf 9932881940))) (node (node (node (lf 3020136461) (lf 901214) (lf 3020136461) (lf 3020136461)) (lf 8523341855) (lf 141304224653533) (lf 990890334245060628)) (node (lf 33537051025429) (lf 52232775721043) (lf 3424553) (lf 738667307118739468)) (node (lf 101716168319113) (lf 130307766132901) (lf 7896161310237346398232) (lf 15570108430)) (node (lf 1482931) (lf 69826438324327) (lf 7896107289032050409536) (lf 10335322138)))) (node (node (node (node (lf 1204359) (lf 11811717168) (lf 1204359) (lf 1204359)) (lf 1515671) (lf 2056419) (lf 1144024264971518024)) (node (node (lf 10403111059) (lf 1044956066809086040) (lf 10403111059) (lf 10403111059)) (lf 97926681115943860034904130) (lf 70927023743073) (lf 1466478)) (node (lf 990878240020267148) (lf 66526426767385) (lf 3162443) (lf 9396011020)) (node (lf 59926672416781) (lf 62129454243913) (lf 7822203199355556839452) (lf 127550328700942))) (node (node (node (lf 10000343173) (lf 12617367612) (lf 10000343173) (lf 10000343173)) (lf 16711622837) (lf 16443416757) (lf 9150621013826612281444)) (node (lf 2080579607) (lf 48933166948361) (lf 3318163) (lf 8559955857719852957704)) (node (lf 88255274378863047984037892) (lf 123709890928797) (lf 3178861) (lf 76973196640268)) (node (lf 97318390243469) (lf 108807456308923179341512744) (lf 7822320299542938452008) (lf 1062977062656868366))) (node (node (node (lf 110511187370119) (lf 14764703832) (lf 110511187370119) (lf 110511187370119)) (lf 95509714830349899919687708) (lf 1153058410315186360) (lf 1153057303689166860)) (node (lf 101165338624136) (lf 102157552558725185994768402) (lf 3195157) (lf 8117306057544056471560)) (node (lf 1384489) (lf 7181492323) (lf 3416479) (lf 792718200033984526)) (node (lf 1450033) (lf 110016824881924623630630956) (lf 7822320301741961707564) (lf 140747421515796))) (node (node (node (lf 10470137988) (lf 15838593132) (lf 10470137988) (lf 10470137988)) (lf 12819325087) (lf 139104664527037) (lf 12013928496)) (node (lf 51131384569883) (lf 16510541974) (lf 3522875) (lf 1044912086343335948)) (node (lf 128105521160329) (lf 1062977070778040484) (lf 9150539907251877609496) (lf 90166262005774)) (node (lf 1482805) (lf 13503584177088541540398) (lf 9371954901322555981888) (lf 10335535130)))) (node (node (node (node (lf 1089541) (lf 11811930160) (lf 1089541) (lf 1089541)) (lf 1564839) (lf 1728691) (lf 9150593983432754987092)) (node (node (lf 83417800140907063963435012) (lf 1062970465721352284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97926681115943859833552900) (lf 70926889590849) (lf 98417297096740)) (node (lf 52228882915343) (lf 103972048137830297584074776) (lf 3342667) (lf 140746884644876)) (node (lf 59927477723149) (lf 57731273269289) (lf 7084387479601361141788) (lf 6308806670))) (node (node (node (lf 11074183301) (lf 770116) (lf 11074183301) (lf 11074183301)) (lf 1531963) (lf 2089207) (lf 1135043453861691504)) (node (lf 14429659287) (lf 15570903176) (lf 3178765) (lf 96766150443016)) (node (lf 125905424130181) (lf 138553499295900) (lf 3342701) (lf 8707908114877520871436)) (node (lf 130304007577741) (lf 128108474212521) (lf 900812291967615016) (lf 84672327663636))) (node (node (node (lf 900812293645844612) (lf 901208) (lf 900812293645844612) (lf 900812293645844612)) (lf 139100906021021) (lf 16980598971) (lf 16576659470)) (node (lf 85232590957988797898440714) (lf 51133264076869) (lf 3424537) (lf 1044909887320539144)) (node (lf 57727649128457) (lf 59930430971973) (lf 7822176175558769311768) (lf 11006148622)) (node (lf 7583834161) (lf 110016824881924623227781164) (lf 8486529189186280128556) (lf 1062930883168206868))) (node (node (node (lf 3154370575) (lf 8707908128071660404772) (lf 3154370575) (lf 3154370575)) (lf 106115691421873) (lf 2089087) (lf 557107)) (node (lf 51131384569869) (lf 66526963769431) (lf 3178821) (lf 666609716570521612)) (node (lf 12550791341) (lf 1892455) (lf 963853890657894424) (lf 96761587040270)) (node (lf 101716973625493) (lf 70926084202601) (lf 9298276011418640646208) (lf 96768029491236))))) (node (node (node (node (node (lf 90119) (lf 120957285662756) (lf 90119) (lf 90119)) (lf 9002857885867424759956) (lf 111830139851395718072385586) (lf 9298113886230101524552)) (node (node (lf 3288440841) (lf 1044931877553291312) (lf 3288440841) (lf 3288440841)) (lf 1153027620231151800) (lf 2105473) (lf 2023494)) (node (lf 121506572230797) (lf 66526963769429) (lf 3342661) (lf 90169349013516)) (node (lf 12483657890) (lf 135255501365414) (lf 9372062965723380514840) (lf 1044931877552914446))) (node (node (node (lf 1409392645) (lf 12617023548) (lf 1409392645) (lf 1409392645)) (lf 9076653869361316282518) (lf 16712114405) (lf 1117010363386036310)) (node (lf 83418980840616371656237060) (lf 48933166964805) (lf 70926620958785) (lf 129754385449030)) (node (lf 1351843) (lf 1810525) (lf 3244381) (lf 1044912086343778316)) (node (lf 12684992677) (lf 66527500738601) (lf 8486457122796149047324) (lf 140746079010830))) (node (node (node (lf 4765048839) (lf 720966) (lf 4765048839) (lf 4765048839)) (lf 12819325083) (lf 70926621024345) (lf 98415418064904)) (node (lf 48929945329673) (lf 7315497029) (lf 3326221) (lf 120955406614536)) (node (lf 8412526040113556504708) (lf 12913288357932668993566) (lf 3391859) (lf 81368558239758)) (node (lf 1433647) (lf 7449976939) (lf 1035920280788975656) (lf 9932685332))) (node (node (node (lf 122891) (lf 14764851292) (lf 122891) (lf 122891)) (lf 9298010295745849426076) (lf 68726792364093) (lf 135805524606990)) (node (lf 102265185853586) (lf 120960574963860) (lf 3326235) (lf 8707908112678497615880)) (node (lf 101716705222821) (lf 128108474425509) (lf 7822320290746845429784) (lf 720910)) (node (lf 434227) (lf 138554371768492) (lf 7896107279136445759534) (lf 8707854076080038838292)))) (node (node (node (node (lf 1106053) (lf 11006754852) (lf 1106053) (lf 1106053)) (lf 1515699) (lf 2007219) (lf 1035937872975020104)) (node (node (lf 10134659219) (lf 127550328864838) (lf 10134659219) (lf 10134659219)) (lf 581699) (lf 70927023808625) (lf 16577790056)) (node (lf 121508719730837) (lf 66526426865689) (lf 3260743) (lf 9395814412)) (node (lf 59926672416805) (lf 66527500755045) (lf 756690506821730332) (lf 1044938474622779406))) (node (node (node (lf 4630683653) (lf 12617236540) (lf 4630683653) (lf 4630683653)) (lf 12953526453) (lf 16980549813) (lf 9298276029010826690656)) (node (lf 7822230218758660702340) (lf 48933166964745) (lf 141304224751809) (lf 630578720528236552)) (node (lf 55528357437477) (lf 105181121531399715726917660) (lf 3318163) (lf 990868890010189836)) (node (lf 15906349229) (lf 62129453998121) (lf 1116978477548830748) (lf 129749620604942))) (node (node (node (lf 1122313) (lf 15838576710) (lf 1122313) (lf 1122313)) (lf 68723839311931) (lf 9445854497302812360888) (lf 12013633548)) (node (lf 84122707067016) (lf 7315496973) (lf 3375377) (lf 9127706632)) (node (lf 15503515811) (lf 70925010329689) (lf 3449251) (lf 1062930883167813646)) (node (lf 11879702695) (lf 68727060930661) (lf 7379508371979579588652) (lf 127553281785876))) (node (node (node (lf 81000834017453136196747268) (lf 17180917854) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12953575599) (lf 141304224653501) (lf 1044933529773604884)) (node (lf 51129237069845) (lf 52232775721031) (lf 3359023) (lf 76971719639052)) (node (lf 128104447385737) (lf 134705812644005) (lf 8265096191712208519192) (lf 15838576654)) (node (lf 1532083) (lf 13503584177088541573222) (lf 1008911877164236864) (lf 10335338522)))) (node (node (node (node (lf 1335431) (lf 11811733552) (lf 1335431) (lf 1335431)) (lf 1564851) (lf 2056371) (lf 8265105231896812109908)) (node (node (lf 14161240211) (lf 1062970465587003480) (lf 14161240211) (lf 14161240211)) (lf 97926090784102505085681668) (lf 70927023743041) (lf 2023534)) (node (lf 990895282651873428) (lf 103972048137830297584173128) (lf 3244363) (lf 127552744914956)) (node (lf 33538124849165) (lf 62129454243881) (lf 6862999529118679597084) (lf 140746078846990))) (node (node (node (lf 11074084997) (lf 573508) (lf 11074084997) (lf 11074084997)) (lf 12953526425) (lf 991351) (lf 1117018059967430756)) (node (lf 10268893331) (lf 57729259970569) (lf 3178761) (lf 8707529810309797806088)) (node (lf 88255274414891845003001860) (lf 139103322218653) (lf 3244397) (lf 8560280119092047478796)) (node (lf 130304007577765) (lf 108807751488355205487591464) (lf 7896107275837910876200) (lf 1153049056546455566))) (node (node (node (lf 110512261111943) (lf 770136) (lf 110512261111943) (lf 110512261111943)) (lf 106115557187765) (lf 8523849851) (lf 417806)) (node (lf 1269787) (lf 14430150867) (lf 3227925) (lf 1044909887320522760)) (node (lf 26940786647049) (lf 15504023779) (lf 3383707) (lf 84666958954510)) (node (lf 3288703017) (lf 110016382146554406048989228) (lf 8412616112101741101100) (lf 738671707312914452))) (node (node (node (lf 11543879812) (lf 17180917870) (lf 11543879812) (lf 11543879812)) (lf 12819226783) (lf 139104127525053) (lf 16577331248)) (node (lf 33537050976269) (lf 53332287348821) (lf 3309885) (lf 1062926485121253388)) (node (lf 8560081976655523119240) (lf 1099005867797004452) (lf 9298113859841822457880) (lf 1062939679260966926)) (node (lf 33538661720085) (lf 62129856946281) (lf 1116998268758130752) (lf 127553684439066)))) (node (node (node (node (lf 872488965) (lf 127555160834096) (lf 872488965) (lf 872488965)) (lf 1564823) (lf 9224480056518695862450) (lf 9150611997831264501844)) (node (lf 83418980732527781374738436) (lf 12027736550504451858498) (lf 70926889525345) (lf 1062947929356861476)) (node (lf 52228882882575) (lf 103972048137830297449857048) (lf 3162451) (lf 738667310608580620)) (node (lf 11879686309) (lf 66528037642341) (lf 9297996768450533867548) (lf 127550328717326))) (node (node (node (lf 1105927) (lf 15570108484) (lf 1105927) (lf 1105927)) (lf 11585104751533025091634) (lf 2023655) (lf 1144050653250650224)) (node (lf 10671546515) (lf 876621) (lf 3195149) (lf 103363220307976)) (node (lf 6641602578041397330052) (lf 138553297895580) (lf 3211631) (lf 9932275726)) (node (lf 103915460010125) (lf 136904835670185) (lf 9150485872852442087464) (lf 90169885884436))) (node (node (node (lf 7379454317793297612932) (lf 17180917848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106115557138589) (lf 2072701) (lf 127550328561678)) (node (lf 102815008792731) (lf 51133264076821) (lf 3162395) (lf 1062924286098456584)) (node (lf 89462576903014139050622984) (lf 59930430971941) (lf 7822194189957278826520) (lf 11811553294)) (node (lf 864788446912544936) (lf 139104127590573) (lf 1026915280557473836) (lf 990873288056553492))) (node (node (node (lf 9961448981879698046982) (lf 990888681219342384) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 141300197744817) (lf 70927023726687) (lf 1466436)) (node (lf 86322065875085) (lf 53332287348761) (lf 3195205) (lf 8117234002149041668108)) (node (lf 12550791331) (lf 61029942616135) (lf 9150548914451132366872) (lf 96761721257998)) (node (lf 103915996881045) (lf 62129856913457) (lf 9372062987713613070400) (lf 103365099356196))))))
set_option maxRecDepth 524288 in
private def p15126 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2516198845f07c90f6628a853507b105ee01d817a928725142b7453d91e20c844a144eb89d614f24a7c549078e253a45cc8b9053113c6146835d080a13c24abc01500bd24fe22e88e08a37063c1e3851b127d2556480829892a70054057451b8a76146a4a8c03106c60a724a7c50d0a2d253601c80ff00e9252e019810700e9252601988aa8a8f041c2a34947858e0a5a4a2c27501c9116e017845a928722fc16149418a1a138a49fc363114924f606182f4914b0f1c45242eb852e0bac18c455382ca154a495c92b00dd24ee09381ab028524e6081809101c913d627a840681b30c9406c4937819a23a200bc01702890fae1e383eb07ad155e0938556926b060c0c3814b04e6074a499c1bd00f124c626b84e2923310ac48c492d85de24b2497c1cf030524b61bf829e9257153c14c4929815202ac21a8204924f10cc1054925811a03ac189492382560dda103c13f02860dc4103492188da0f9248fc50d0a4d247617782a0923706941f14919846a1142475c019028502ce4758206815b02cc00880ac922f06940c14915806622b222dc2c508b5244e170829692230aa4486490f88da0f82486c3610531116e171829686d70dac22d438586ae0e12485c2d705e52426019807689cb1394161490786b60f8a478c32111e12416480829692070d8415488fc9203142427e48ff86c20adc14c48fd853223ee1bf84fd0a120a8a47cc36d07c523de0e383ba91eb09cc47048d3876e04bc1d944b78a1212da060c02f11a502fe05f80c1003523ce27e83230a2923760fa88dc91e30d2c19648d591d2016a469c3d70a021562466c4db0a7923260e88226918b0b7414b463d81f2009c037455985c60a722abc19f0285154644f83230aa2036206ec89f064603742a8c00d0a29152e191808d01b915261bf82a28a870a8c1f8852f8a8a1442295c03702d2016a0b1c16302e2089a27dc2c9118913e614688d288970194466431380d218f211fc0eb047d0bf618982fc852f0a3414b429b851a0a6a14ec28d05390a56146829485330a3414c4437886e112a06ec06901b9036e03480da853f0a3c14f42a3851e0a8a06cc06901b101fe033807e85430a3c150406f80ca01ba27ac4fb09e913ae27c84ea89cf13e427344db89f2136a266c4f9099913be2ab84ee8a4714bc2ac44f78a5e13da28fc5430a4514362a5850c85ab154416a45158aa2145228cc5510a55101e2a4840685ab147c16a42c38a320b0a28bc5170585146e28d82c28a2b145416144f1858e13c2463c43b1191230e21d88c685f310ec17c414d887e0532240c2b7118510f621e848088a710ec229444f8876113a226c43b0899121621e8484813307cc04c420783da081a0a9c43f02a50e2621f8388870710fc1c14385887e0e12178c44105e10bd622082f48827104c46a43bb835613621acc3bb06b114b62a1852c91df067c26c45458a5e1512476c47f07e523ae01e814291d30124025822691cf0dfc1d94547834601e2278c299097714041eb420d806601d2031c4f909750186030800f00c5052610684070a8e13c20a0c149002605022a9c175044d13ce10684fb09e513862a984e091cb0f141e18357071112fe2a984be8a5314a42a1850291c7119c1ec424983de09d4124430788760c1a470c1ef0491237e093818685e7110417948dd807203fc04880b0897312e426ac55309a9135e2a584d689bf137c2a884fc91b700ec0d4807a91b3049c09f434d869a0cba46bc1a90a41131e27c84c691ab086420d838491a714cc14c48d1896a1412272c54309c9233e0f981f100350e461c883d8919b0b3c013806f07220f5a29dc52f0a75120e21e848291971c24079881a8a3b1474161445188761142458c43b1161232611d88b0847310ec11c844e8c7b0c9408e80d889ff154c27f454f898e13e4283445b86ca107a130c43d08b61202117c1ed04c208bc21782068a9b153c2a6420b83da082a2c3c1ed045e081a2c1c7f70fda0aa43f7458181de1c1226ec54f09b913b621d842b046a113a22cc54f09d908fe07987ca840b07b4102420983da08220f4c45903d208fa26cc12703050dee04f850306eb150c26c420383da080a1acc43b084e0be20a7c43f029e0d641c2428b86ea102c1bd40d585ba0b843a540cf81aa0854067428985160844144457f8bea18b425286308af717dc31e848d0c7d15be04880e0850b0a1413f82268a6714141da84b5896a14ca2b6c1c10a4300ec03b45018a6e11562a58500870f00e4086807485d713fc2a9852085cf10ec11c8454836b0b9c20682ea82f706d403b414d829a0e1a0bbc177042605ea17cc23908a50bde17c85750afe0bdc2c143078476115217cc2fd0af60be42b742fd85fa0c1c2b645798b0e160417c8578918f109c22648c5851a12f427e829705b601bc074833e91870a34163835d004a0a62460c2c706ba0f5a261c4c3117f150c29448bd851a0b1c1b18031053122ee018828d053204e445cc50509d314bc27448b7837a01da45ac1b107c522ce23383da9163109422848af802622b60d880769157068c03b48a9802e004c2aac17300b9151e2aa85468a13154428448a7802e004c02e48a587f60f5a451c16f00b9228625e84c98aa2132244fc55109bd132e270855309950e4629d852f0989054e0a98388871b0e3431c83a30b910e361c683910b95) (q (ReplayFast.packedGroup 6 0x1d743b0816b03c207943b881c705060f1c3b983f9118a14142a288ed0ed5231616489130ecd07f6040802b059223143b289f70eba05ac0fe806f097a14244fac76713921daa0fec771078e03a401e802b033e049c4dc8557027e07840f2876106b607f413780fd139e27d414349f7810223143b883d980560b2445e8507098e01bc0748363078e26dc1ec89cf0ee627d63b489f388be23ae1a8833c918b066c0ce875d118a1d8212bc16b028223ac072825703c927c61e3835d07ee12ea4f7c363139d1b8e27f89128dc31b8c04087a88dbb1b7415982a911191b7644a82a711211b6644786dd05660aa436c46dd911e1b8415386dc911f0adc15a82ab111d27b62818375014d0b0e1618925917e0cc2272c065064a139449248f383da089a0c0c1c7030123160b589b88cdb05a4462464d91e6116a325c64d0c96089a231c02b059219b21c8c3f9078e118c07b8390936f0fe44db48a180de228403f49eb878e0ca21a1c2ef06850ca6032850509fa141c29d8515098e0f6c194806e93d314244b549e786b60a724f2c11b07410e8e01582c9133603f41d149e39202251a4f0c357085a0f121abc3c507860d5c1bc49df82d6067c0f243d980560b2428384c700de13f4032828d078e0f6419489ce93bb00ac19c833d05b603a42a749db8f920b743e5496581d6107c4b249d9848624e2460c3c707ee23024ebc35d13ad26a6164802b06ba26a24ebc2c900560fdc1548992922700bc48949d5818e03bc04f49d387f60f1c22d850111c5274619182e301de0cb21d4c19308ce0ea207ac46701ea0cba4e7c2c70532273628083da9397023c00d49c9808224724e3c11b13310f661e3851485ff0b1417f42718326119c1ec41ad84e21212039c039021606b403949c585c60b8442a49c3878e0fec4de41a9806606a24e0c1d709f126fe1b1835d10150bae17782ea812b025400d49bd80620d8c0c784ba85d700bc17082ea921b00c448640ab806a032c04780aa9373049c4dc49bb8a1215224dcc1a70c4526de1e384ba82db00dc0b689b6828f069c0a348e38326238a1ecc3c707f60f6228dc28d0a3506060938243034e06024dbc1fd027d26d629d83da935b06b44bc441f80d226b2132c24304c90dbe1b7841e87af0d8c0c783d6847f08fc4da80f90fe526d611f87bc91d7004447546a98d5203f407c87c28d5320b407b87ca8cdb03dc170854f80de153c14b466b8cda0b8c16e866a8cdb19b417086a887d311dc1f449b388b6153c31e49b18f9203dc41549af837626024d6c3250a2926ae02089a284cf07b40f7826691eb07cc0f780e483d7061c47a8182828f00f40ff814683cf102420a8376826f07ac0f381369173061c3088922826f22e409b49a985520a624c8c35b08be0fa2060c2cb0181037603480dc8aa301a42a849038062240a2aac2bb0aa9185e162899085ff009430b42fd85fa0bfa0fdc03503f52446018891091ff008c47f49a7836e23e216ac29105a915660178558934b0aec45445d5834e17524a8c2c712a118f6166863c8a9703bc2a544bb858e12ec14c48c7895a231a059c0b30281268e1548548896305cc15d806103c20794169826f0b5612c41f249a184de074a4cfc2bb05a526760b7806086870c841a1499b85ba0a9c3034623807a188a4ccc1030add265e0d0824103a20602451c0371145102e22883c18816109c1c4c3890781265611d845093270dfc27c499185ba23c24c7c42908992636147898a80f700e403d494f80ce010c156894e85af0b5c178498b86421452265c2b10a9110de1e383f707ad108e0e484ca8457108c1d3822b086d09262148248931310ac11a8452840b08d42158204930f1fc40798854930b11bc1f2498383760f924c0c47707c925fe167806e92fb115428b497b899a14c2265c11d0626132c1d041f9806e07e40b6813e92bb04444bb4101820225724bcc10500f125de01d81bf00f506a60d48076840708cc101488b85be222a4bac0430a91254e0cb806e918b00dc2ab469d86ae0e0a25cc0530972027225bc4b700a508c611882028c4707fc09f461d86e20da420f461b8486061230bc2b5118918460d588de8c1b070c03c460b806606b403b4607859200ac14b45d5824e090c0c342a380820a8a2e4c2970b7f14a419545bb88aa0a520b3c28102ce07920a3c127028d16ae11b8286802f003c00b43dd806a254c02d43d5811a0c4a04cc0b701310bfe17f85bf072616ea1e9c6050c0e0f4c2ea40bb817602dc00d43a987aa0afc1ee43a591d2006a1d1c54f00dd0e86021807e872b0e841d14309873616aa17fc3ad072e184217ec39507560ebc2e442fb86ba0d7c34e42f785ee0bf418482ff05f61872184c61b0612188a17ec30f05fa0c1430b43a1874a0ea41d783a10b890ea61d285cb075218da1d2c3ab07620e942e145b991d2017a1d1c5b90746182c1d3861287470e8c1d6860c8b7316f42df839f0b7125ce02182a292e300cc45b496f88fe0d124b6c111037201e203ac10701c2004403a4391859e0e44037496b85de010c150496985be23c24b3c5290661259625e806e92c70a5c294832c83f703340fd80a892c3039400c818692bf009415a891292bb024412180e485f3121421e821108121142124c3bf05f1037e06f8248869b0c841a6494f851e253a4adc3b5096a14424acc45d030d) (ReplayFast.packedGroup 6 0x624164802b0cc21994308812707ca246c22e835b0c3a0a6404984fd0036142401f879f0f5a24743d2416782c6016c0cb880a82c702dc02d824b031212c405b8163016e016c0cb81fd02cd05c6480896a82cf1d740b1c03d02d60db42ab40b780b6065c1258055016e1ed443e815501021b9a05bc05b032e092c0c48055024a00d40b982bb0aaa07840f2820100c2012c024826f046e02dc34f88e8824b0154092876e8257090c1f284751171016e0c4805b025620c433d867902e60aec0f081e504de02b2095c05b0d7e02043b0405b80aa059c02d817102d207ec01a81890d1a1a3c438891b07ca10b41bb88b90256090447489cb02c5016e0fd81890d1a1a3c0f2827d050223a402d41fb806a06240b982bb134a15540f28281083106ce04086ca82cf06cc0b389af00da06240fd41fd81021aea0fdc2c90056246c1f2835b08be11bc14c8503010222fc36386d1069a1b220d9c167024b0154092416780aa1dbc4d7806d03120b24015876912360f941ad845f08de0a643b98503117e0d343b5414581962352092c0810d99023e192811d12dd015602a8145005627c43b8802b05920d7414c84fd0a12023c0a289f107b22172047c02b028a27c44284055828a07f404780551062059c092808f03fa01541e68155833e05520b3c831059200ac4df82990a0e131c03780e901fa03c407b88630fee1f3c4cc8939012200d413a8123042a032c4944145833a023c02a82c9005605120aac169006e07b43368127027e05b42198373082210540f58183012207441d241458ec220c41ae88290532010c47d8834824b1f3c2318858815b00d402e893700c1023e0fe8173011e00dc05682bb0aaa01840248125026b08ec068412583fa05cc0478037057608042aa804b11c902de0f681e103ca09bc14285aa815b07f4047803702e60aec4d282d30aaa0804030804b019a239405684b313bd02b648c8451084e0512047c08f03fa05cc02a83cd059200ac05680b7117a140c283851f098e01bc07486a905760b4c03083490c46031419f89b105b60c7c22183c508620d5a05bc08f03fa05cc1e6875d05760b4c030862304ad02b604781fd02e60154164802b051a00d405688bd06c6140c283851f098e01bc07482bb0aaa0b4c1008061002a012c1a480c5019a2394221820501620b6c214831f08a221741a889eb10a902b60fe808f02e601541e6802b00ca1ffc3ae82bb00c20b4c4018623100a0e8c40384fb13d22022047c19b00aa06743ff40578366026202ac05700aa06cc0fe83cd0131015e02a81b303fa05a44dc816680ab00ac16481fb016e26fc14c8507098e01bc07484fd0a1201541e6828b0342015c2ef805913e2100c3e989b301d6068443388770ff60a0c238826480b3213442c896b10d1015e01581fb016e099a02ac0b703fa07ec164802b137e0a6428284fd0a0e13a428484c700de03a41e6828b137e00d40d085d704ce0f4c2ef805502aa016402b81350276233c09281f5132e006c056814d011e09242ee81630bc20e4c34740558342079402a82830d1e100c34d43d992d621b2133c3d90ed902de0fe82bb079a05cc03082d30c4610ec05b4257805601943df89b3100e13ec404880513d2200a05bc1fd057605cc1008061134a07ec164802b0342265c2ed81e103ca17640e7828105060f3c14c8507098e01bc0748267044e02dc05c80e1047e095c472443b83fa0aec0b98061134a00d406685550833012c0b982010342265c0f288e511d20a0c2078450840310fc21d83c283db07b40f8813e83f707f40c4820103f60f341c5809982d226e404c41fb840200ac164835d053213f4284819b07a61d7202ac03503be106400a8055009601240fd88f30151106601a88cf00b700d40ef805b019a032c1138129125d077e0e8827d03bd0f4e4018805008624744044201831207f41e684e507a6059c04cc169006e19b4093899703f204fc0f6820106e6104420c88d511d2006c2ea809882cf05a401b82bb0aaa059c030804901a10f4e0cd880b09ca07f40c482bb02e60794169828105060f4a311c8c713c10f4e0fe81730312066c1e687bf1022203c1fc88050c460b8403683d30b460cd40da44e583fa06240cd84e48c4722c44f044e5806a139440586730ce205cc4d2855503ca265c14088e889cb05a44dc41fd80560b24311835d053207f44f9819d0592188c46281fd051a1ac435f86cf078e251c27286b2928f07f446286cf137205544eb86c28c4707f43658623128d273e36186c512d61b224a3c8c502d607f401582c9139e01bc26084550532251c1ad8557007a1acc17086c4939f23140cf816b03fa00ac16486cf13ee1afc07b86b3007a155c1ad89cf0531188e0ce8189118a07f4164828d0d621b2c35f816b024e188c36786b3078e13962ea86c909ca1ae24fbc16b024e188c35980eb0baa1ae2462c8c503fa1aec1b188bd13e71b3c4e7c02b0592141c263806f01d20a341e389b713d6273c36889f30d8d23160fe819b0d7507f60fe8081090213f4284877113561d921ecc9f10ee107f604081fd0ed9095e458845108520cfa0fec0810ee202040fe873f13ee0f643ae802b0592095c03784c108aa231212bc16b005603a407b80eb0ec21d4c0d9825703ca0d6c14189b70ee50f66040877101020f624fbc08103fa1cfc0c4819b033a))) (q (ReplayFast.packedGroup 6 0x103c10782d305ee233c19d83bf08a20ce403884af03c91476344847b818e19a21e7c3cd082e103c335847b0ae215cc1e7857687130f1c28e43778c9e07b433a805506ee0aac34243778c8e0a9c32441ed8a5e1a5433a841b081e07b41c4837708260e944a4868d0a820bec29c45418ca611c4353453987ee18cc1bf86848a630b24062438983da19d41d2838883db07b433a452f8cea07b433a852f074a1a92297c6950836103c1e6837907120bec351841307ee18cc1bf86a08713106c20783790cea106c10c82bb02e60e22295c3a50ce91436480847c87630adc02b43af805627c217dc9bf05f61a8a1d6c0810eb90eae1d585910b4a0ebc2d743ab875a16241d5858e875b0ec41d685a287370cfc1a9423f847e1c4c2c086f8872f20ec07c87c48727207c1c7c0830ed90bf639d86e501021eb202dc38f00b60bf41cc83b10b8d0c261cb83090b1a0e4c2c74309875a0c221cbc5910b5e0e5c2d6438f80b60bf431c839d0b95044e0738112871b0e3c1c68637073618d227dc6d701021e5227bc2a70c2e247c48e44e780420b7c4ea43dd85ce263c1ee444d87fa111c31f442585920a621f0c44d118610941f0414b85de0d3c18b406f86c601ba09dc14b03a504ce15b8054800b04ec002813289cb00e445544cb92d6240445e44a9895220fa25cc9250a7112de4df84a910e10e9e01889ee873f12cc1a9439b872e17121c7c39f0736170c1c785c687370e9c1cd8632873f0eb41c9839f0b8112a6254880d06c22102258c7f9023a21aa254c35d06be200203dc10b00f5128e01c88ac892f15cc2ae83ad0ae91256480829a891f0234076809e88fb0a9c4b5406f833601ba03dc1c300f5104623e841080df0b24037400185520002175c2cd05d5077e0d081de891b0a3c20f448b858a2742244c0911285120616285588187030c4854475804212e2238c2a900ad118e15789c8868f008c1a3444b853214a419744438c0a15cc18a8620887f069c46f443b85c20b743ef4433860a15aa218c0fd050110be4ba852f08530fdc1bf83c707e10176008801500b9109e20c872505be1bea20cc2e105ba1bfa20ac273030d104620c857b0822105220cc48f092e122c2fe4411894a124c2084415891e12242fc4411893a1902205c21b083a0bca12bc5d10bc612342f2406f8056095c0374403831a020c3bb43eb878e0b2c1fd88e283d701dc00981ea87b304144bb43d387a60f642f884970c610f6624a84a90bfd0f4e25284a3091e17d21e1c88b0fb907c6214845083db067c0f641ef83e207bc0c343a583e207bc0d2818683db05a40f642518b4209442ce437d807a155a000c9f1118200044dd85348287053c0a1437393da0a5a12bc25709810d9602084ca86af24f42b242b1890224044d542a387d60a8a0adc37f07ee0ac40ad835f12b60a8a1a6c1b912f10d1e158804102b612dc2a4431f885e082a175c0f90c7a130c4b4428588fe0d3c1778346850703c4140c02912a509f619b83e484f3139c2984275855a24b204cc35f013102f605e82f484df14fc2a084ff0a1a0a64000854884cf099c39682b30e51099e15482a70e6107b601b81ec84cb0d844c9425788aa0a72101c20300c1095605c8928815f0cd405741fb8d221a4c11341e1938a276a092c2a7109902660cd83c707ee112a036c1fb0ed1016e17e86130c1e0e6c2de405780b2015404c805700da049442d805510660e2c23187d102aa0154164880d121a13f428481e1109d015e02d80590716015c09241f585c20b743f34099813201b402a87d10592213c42d891309fa14240f0c96b10d5059e2c585a7073616a2095c2e305c2225a062c043120502660c4805907160154036805b01021b3404c815480b701640368055059220344278043120621d202cc12b018a016c164802b12360d6c14c84fd0a120162095c05b0ed903160b3805b80b60b24015812b03ea05cc15d82d300c2054c0c481bb03c20d6c1ef82990a06141c28f84c700de1aa407480c50692080419f82db13620c7c22188e5046f088410980d083c30f8446383c482a707841f183e506ca231c0a983c283eb04ac0fa8081046e00ac164825682e305c44894237923604aa0fac6b1059200ac48d835b053213f428489f50ec9058e06382e10acd04ae02d8055059204940b982bb00c20b4c06283490fa221ac42d82eb109d016e164802b00b6058c11b81f512360d6c14c8507098e01bc12a886301fa03cc41887f7037604aa12ac0e9006a26bc41880f10fee024449c899904ea048c10a8049019614ac494424992b207aa11bc163046e07d60fa8255059200ac124825786b60a6427e8509139d095604081f48493246c0b141f582c607d411b876c84830d6c48d4237806a05cc15d855500c20b4c100804b11ca081646381fd834a0f920fac1f50ecd07ee07e876083eb058c35882c900561d9448d876b06b625544e441b3869e11fc3124163824a01b40b1816780aa21c20b1c05510b605cc01a8055059200ac15d855505a601840258349018a033405b816305ba0a5c27e85030a12147c4278973063e0df422183c282c7015443240b785a608041a8840b11c901b602a876e80b70b24015818900b602dc0b3803d02c605a403681e504f219b41ad82990a0a13dc3088127047a0f9409f845f03ea09520b1c1630366059c01e8163016e) (q (ReplayFast.packedGroup 6 0x124a07ac2cb01e902d611480b480830abc020425b84b62382096c2b502590db6146836c80830084020438980ce0e2224dc4b709510b9e27682e702810efe01b893a849f0efc127862f094a17ca127c4a1093e126c2f841f383e6165c2cd824f0b31124e015854e865b0f4c2bf8629092617ba113c2c5065905160a28226865b1204294832c844b0b8c11243ab85660eaa140c0fd0502130c47843ab86c20b241d54145806a051221ac2ff1202118a19fc20b086a11cc19f44e78aa602b226fc091003512be16e8332878704ac1e14445833a0654409410985ba0d7414a40f5864603d2059c10907ce09cc23981d30276084c0594149889211140a4449d835e186a24bc08d01da029205fc0bf024510ce219861285d326041744483910615b443c425b84ba096a23dc12705d10fa60d888af05d105560b489b902a904260d783e881cb042407240118022255a118c02500621b4a101c231040511e64568820865b0b8c19642658062099222dc105014d114e0828054889726b402a443f803e009438640a786460152050c94d00a9000e0538003014109561bc8255024510de465805488570b3c21b44258306136449142f383320bca0fac1f51132220c1ff889c83eb07d444083f7110907d61fd8405113504ae09581f50fc50f7e44387ad01061cea12cc9510a0209620c9c193050d0f5e04380810f010eae015892a8723078440a438381061ab2131c2730c2106ee0dd8984804f009c131437380561092194c2cb06510db6162864c86d3009c4b24337805e0dca199c2c512c50c1616589d285fb0b1c28d42d9840223920b1c2b502c5098e0ce839084b30b1c1eb4137806204da129c11d00a909461318259030d09361e389bf0975032616489dc816b02d406441f384a20934129859e827b03dc14040e5848606bc4b040e1836e0f9204bc1f3012e187201dc36d085600ea02dc2c50b9100ee09e80e505a6038401e803b00b611bc256811908360eaa02dc13d01ca0da41b6838307c2016a072c2d30692038401e803700760db41ef845f06b6039439b87010e4e1cec19082c505c616fc24040e585fa039427d86e106420b3407c830484930b8c1908225858a259c24040e181c210fc16940e58d6a02043a640e186660cdc23b801300220f7c12480e101ca24f416c40e5866e11ac1ef88f501ca038430e84d904e60894091443f86da10ae01b82bc88471e1c02c8794883b013433f41f9824e069c0fc441b8d52106c37c80fb0e25106e354870a812b012404a44178b76145a12fc25f0b0d104e3e280eb0e19014e0dc89088083010406380528823020c38c440f8106205a1e8c08d08450f3e15a8058877f18a4315849d0bdd0e76153891284cb0564132414b888e052a075c0eb00a90e660d78980863b111c1a7831c86f30854108812286ef042c4bb4339858a0f941f1845f06b6112a12dc25b07cd0c16171832d0a4e1154483848085f7023427342f782062664244812285e7063c40942e984920f92143c1610e3206243b7808512121b320ffc54b09be12020b0c19502c2020c3b740b1848a10fa049c093007a043c0ff82e5016105860b081d981061d8a0b0c287032206340ea818903ae076404380830eba0d6c1b682e9054a0584154839285d30b2401583930eca13e41bf877082c31b0c26c861104e6049c0f7803710521a1c0fc88e903a6006c0b0805c85430acc489428783120f8a02ac2870e0a01543f582a10312242417486b885430bec35c80550fd60bdc15082f285f70a843f481a9050e1c12179c8d70fd10a8615087f905e61ae402a87eb0ea6020c48a870485ef021c38242f380aa1fac174c0850ea50a8615080550fd61fb41b182c7117a141429d88a50ff50a863f782e90fd90a1e02a87eb01061d4a05dc0bb01a101563f682870ff20a8402a870485430a844a486b885431fbc17987e9050e1fe402087ed055622f427e850905421fd417787f085e705ec38282870ff21fb402ac05505d21fba143c7fb0ea61fbc02182870d7225c438282f30fd206dc4d383e30fee1fb42c1835b059200ac47e42f3850e1ae44b887050ea61fbc02187fb05e61fdc11a87ec85e70a1c35c89710e0a1fbc1c587ed00b20ba615387f0850f1fb43f782ab0ea61fd4040870509ca06f403c87bd01d20a1c3f982c508b60b8c1908503117e2512143c1bd07ca22dc009807902220922096c2e1018e008c48983730a06141c096837500c6027c0048052846b0b244814209885608d4104423984ba24fa10dc26107c9085e04286c4841f044430641fb8716121c1fe847f04c2185431d8399073a18fc11c85cc82f307dc2b1404d809a086410b820f043614ac0fd40d385560162038c1bd07c5013633a837709ca07b40388643041e086410d8217009a192c0bd817905f6106c20783cd06f2107422980d30c920ba417082f3092e1864182861e80e307b410c867506ee05ec107804d02f20bec20d840f079a0de4272841d0436034c17480710cde1aac17080c70ae101c6207820f08a6104c1c6404d83da191433a83770432086c0f6804d0836103c1e6817b06f21394107841d01a60ba4038866b050e06e428e85710ae60f442af42878d1211ec1e740718436107417984e5079a105c2078217041e25b4344807106a211442418479050e11ec2bc84110d3101c610d841d05e6) (ReplayFast.packedGroup 6 0x1c615680430a92143c29685110a8a0dfc1fe847f06520a12028c00101360e1c03886eb0e1e1c5c384871100860dfc15685490e2a142c288850f0a260bbc27084b50a46147c29684cd018a036c1a483510e3a111c1fe847f063a0a141db84ab00a2022c26884dd0169036e38a82ad06760cf416d846d08750316074810300aa094c19280db074208f40e3812880e300041c387190dd61c3c38b871107ee0484021837f055a072c2a4850b0a2213fc25a80710d5a0ac43864071870e013c04584d108b21c341ae88bd07660ed4224815e800301c400080c502b61d9404289150d85056e2b6815b039a1db43b3873f0eba0ffc1bf82a9005e0b8409541cd810a073448a86ca839b15b41ff82a904ca245435d415b8ada056c042876d0ece1cfc1a3875c82b7245436040c5818a1c3a095c36102b214cc14d40c58e1a099c06286ef0dd21bd401782e107fe0dfc214850b0a2213fc2a2839d05360afc1b083f111ee1bb2062c70d010a1c5c0e4804304ce07541ff837f1346150c28582bf09fe1be4133802f12260a64062835b077604ec1df86ae800301c4095815b04de1b7400088910f36224c3ef8085078e00bc0e686da80030bb40ea81f50e961eac3d4802f00020b1c1ae830085db07540fa82ed11320f1c4de88d710150bb60e48265085e235c43d426f9112218c3b4885505da21920adc6f10e6e1ce439782ed0e5504ae038812b02b609bc426826f108e1d9442787c7056602141e3802f0d8607360e684f084df09bc438876d10b20f1c1fd8085054e26f436581a9101509be1ff837f05520dbc39f826f0edd0dbe15481c912ea10bc28984cd0742046c03a84b082b71c3c13381d502b61cf437a87010e620b1c48984fd0a1225ac1ef415b87fe0dfc0ad86e90dee09be0178001058e0d744e0415b86fe0ffc02181c912ea150c217850b057e1c0c3718732825720dc038883f10821d8c176883880e304ac0ad84271092109c36e83cd04de01c43c187db11020e442418975005e0fba038c1b50dba25c415e80710d3a218c0f0837f0c0509be39186f10e6e1bfc1b78975005e09ba213c427092a121c40b44958e1e109e2138487103e121c2b682a90f821d7c40c87fd005e0b841f78974890f25c40de82bd04fb01e413e82d2884f1c2413387170e22109c37c443b82961c72213c02f05c210a428584ff05360d6c1b083e3036e109a214c97504ea1bca213c7210dda11f4137c50b09fe09ae120829a82b720dc095870d107e20542b689710d82200441c83470f8904ae0ad826b0dba06d4137812b112221fc44688930fbe05ec21d835d07ee00bc1458601049a0af40e6c189121104ae0ad826b04de06d436e812b113222043f2889502f60b8414589bf0c02252415e412b82b609ac13786dd039a1f9c09588830f5600bc0bd897510f60fbe28583610851073600082b10312022c2908909099e1b5427781cc84df1b7437887370dfe1ce4397872b084e121a135c15b04de09ac426881712da05ec41484b7108e213c3e3880305660f1c1fb802f033212ea135c26b103e05ec405887110b21db41e9886884d70aa41f787c110421d7c1358818890f00bc4f1897487df0aa44b6817b096e0fbc42d876f101a1f444ba803105c21252214c4ff05350fbe00082b10312242435d81990d7d09be387815b04ce09bc39e86f50e021cc41638043122613f4284891d0e7509be0ad82670e321bac38886f904d70b1c24341cd84de10a41fb837f078e0fbc13582c71206010c02381cc84df0d74163826e890f121c489415b8932127441f8837102a05ec360884102b6200224ec70f0e321bac35687170e121c44090815b038e23bc38344998e1a252440a44938ada1d72248c083103d031638f87290e62031439a412382462662160c19905c603ec160448b85ba0c62244c10706790e16041881a829f053c4978384883302143754005831e00120bbc1770b650c5642e80c70fa5081e18a820686df106437e82e30e5d0cde23681fc8163264419840a585c2031c19b40938162051c049836e813b023401681f701da0c4c27184d7014a0c3404e4003919a000a232c02300421f5a230c02300421f621a3c0c7068d0fd640c80c70f810ca603e83f483d3117c0fe418583d2119423084f4825306940c24019835e12741218187003204a40e9827701cd0b0623382c506c625441948505058226d2194c2c512ce2542188c08d04f325ac4a08312823b0ca44a840d981da0474046808f04f20362181c0f700dd06460c8819510650c061bf89c084cb0724132804306fe0afc2a142c38586122a132c2a904c90bb60e48120849f093c181830085870c4404f4149851a0b741614121855a10ba08fc3410242047c1768148890f24044ba40ab820602aa051c50311760dd4005c00b0145121616e805a82130acc08440bf933200f40818489017d09661e38258815715bc24480ab0245113e286839c88130b1416e847d054e2412112c0fb04490f4e15384ca862b084c0e9430186021612127c6090afa0c543134005875213ac00241ad890e18b40d682610812093a03fc11d011e25ec03f432d87a60cb422784a7093218fa227c32d07a617ec24885f6887b06ac1f2413b84c604ea204c485087a0844204844e82130b2c084447b835611ea21bc06b086d0db6034836c85cf230c17342298592)))) (q (q (ReplayFast.packedGroup 6 0x54c02c4123864e0004091812f01061f02097c3270002048c0418125902a2074164844f102d048e05a802282230a9c02c40f781061af2075c0810d81008e1938001004601bc1c983270002020c1938001102a0b24159890d01cb13f4284808f102d01be04187fc80470444011806f01ca0c9c000849b0133026441f812500ad02661938001023621040cd842b0a6a1424047883680df0444193800100de026404ec83f024a016204cc129032e026407b87c50a621f1a04cc3ab107a20dc0388337108901be193800100de20fc3e7887110620b84181406f8236209c42087c501ee0262011c11100460e641938001024620fc3e7887105c203ac037402382220c9c0008055004620fc3e7883110d2027402c40238252065c07883ab00461f12094c8270a6220a2011c197075620f404e80228247046c3e284130132210208dc2b300ad0446405832700021efc40082b305c2181c27e850912ea200a083c19d12fd03b61fb80310566093205bc2ad016e023a06dc98906b2236206cc2a7138502561cc8035034a246c0fe81e708e6109445c81d102fe238404a8122816f144425a88e6816b0aec0b98061046e028e16c823b016d023e156897480c7049c0cf816d11de07440e7814480170004005876911ae2154031881b1076201c04286c70066212415389c3016901fe15d82030bd1018e42a817b09ca212440387cb008620ec0da81e1054e018c0dc805300f21b1c06780e9020a031c2af8055011a03b4097813108e9018e27281e10f9605ec4038855105a07dc031886512e21b1c06780c70ac6249c48d406387a62182005c7130003002c0004041810a1b1435986c105c20222016c3fb04b1002e047800b005a1d7c3b2876700820e1c39f876b05de018c35880cf055e031c2b482d702c61d8a031c7650ece018c153876280c700cc456876f0ec60f1c1fd89bd03521d72020c76305761ac41c3873f0ed6118c285851309fe018c0b880410ede055c249402d80fe00b4051408b91ae2012016c153005901fe0458387041a252c074811100aa041c08d82d306920d4419a828900fe036c153882910960364429407f8f821f1c3e687d50392010c03f40db85c2023430285eb03ba036a08dc819108e1f241e88856820f20dc40a87c507a220f2076c02f05c202341bd829a81b7205c13c881c8047008c41b408b854a0aec051802d870e033c01680db0236022c012856d041e0e1c1708085018e205c40e88130ffa03b417781f700aa041c03a833f06ad046e1c380db0ada083c36186b30d921af435f86bb005e0b844b581c903ee142c28984d5099a125c1d08055023601d206dc1290116021440b882101b62072094c6c30d661b240ad86cc81471b140428818811702143e040898d761b3412c86bc805b205404286c08017023c0ea817b09ca25b400587650ece1cfc3b5875d0ec200b404482d3018a04a41a8876f0ee61d8c09c808a81130bbc15282bb0d621d8c063846305c2142c2878513011213fc28f806309a20a6c18c831b008215341a7822a8017028c06281290016054c3628847055620e20a9c1390d860ad441b4139854e0abc3604129837a09f2062c4e5006605cc0e5855481470a9415d800b00fb06f445b80790026041c17440238f8a0c4441e400b92da13940bd800b0d86211c42787c7100620a441b8023018e05c40cc81f7058e0d8c17080a2801725b40bd800b1072201442b885b105608c416388bd078e066404584fd074e217c246845f06a2122402a400b92da13940bd800b0d9a1f44435884108c220cc094854700a9002e06780c500161f141e987cc801725b4016807d02a622f41e9836305c2141428186c9105e13a41ba80c7033207dc005813882a720f436084630a2613341d0811b00ea094a03ec07d058e22f41e983630a0a13f4364882f0a7614240cc82a280fb20f4360882705de031c0cc81a30ac201f449e855a818b1aec40088090f7e14340b8408f811e1c4438782a70e19023e37580c502d61c6438687110e2a1c3c23e850b03b61c240a986ad087e143c29684ff05a6023c0e686f883b71c5423e8513099a14442a2850b09fe07241d0811b04a60b4c4cc83510df21c74489840108fe0afc1f9415382e6018416981a502a505ae38687110e1e076c356843f02d5076e38683c7018a099438483fb137a1c1c0b786eb0e12072438780c50e22228c4ce8715009602f417785e70b6e26840ed85ec84cb1c3c388817300c20b4c05e871506a20bbc38e83f90c110316375870d0e220aec356870f087e05ac38c80c502bf021438440c585761ab421f870f0e1a193c388871508fa142c287851309c213fc29684cd039a1be4062815f011f0d241a8871d011e07d614289c700a9057e19d833d05ae0b94235846d04c2057a0e6c2e104d505ae375816b08321c220b5c2c7039a1c1c0b5871508fa142c27f817105321be41ad837c839b0f4c38a41cb80c206ce0258049026a0b620b8c2c712bd057e17781b30caa0dac48d415b858e05c2094c0c705c203b604680ed091e24c418940db92d6008417089e281170d8c0cc89b680a305641b083b911a20a6a000c00100a2022c3b488630e26212442a81c90072048405ac07703622192045c3870dd61c3c38b87110392010c15685490a2613341d0811b1332094c38a40518002014438984e51035) (q (ReplayFast.packedGroup 6 0x1ac011803f03aa1074097816901ee055200ec00d00d6008c01f801d009e0acc0ea841d12360d6c1b984fd0a12023c361868700c5013e0ea841d0d06018c360403f801a0204006806b004601c401f804f00b101c61c5800d00d6008c04a81b71236038401d80db06e2048c03881b5018e20dc36188490f8e07840b480f9014a059a063c38b001a01ac0118095036e246c070803b01b60dc41ad8123055a023c28584ff06e61b041cb8169061202960f2825f11b101c6006806b0046246c1b8835b01c20e2c091833700e2212c42981fb08fe0ff41a782d1035901c6156808f0a1613fc1b9883d00e2211204ac00d01020074006806b004600fc02b804f8222054c026884c807f1b04026883e803b003403580230236210441b8121038e23ba006c00d003a002c01f81bd02f6139403c88b700260254027409d818e04b42af409581d20bfc28188bf0c2e0b1448b81d103fa061c11c8243105e20243e681f70149013e45b801302f6139419381b5009e033c0de80790f8a031c16f87c51002246c48b81d103fa061c21682390486082c0bc8826807f002c006801d0e1a027417f84fd0a12269c38b83650e1d003600e811f09ca00340278841001603ac435400d878e0074027811f09ca033c033800b064e0b2c0da803f012a031c16f80dd025606e403c855f01d2041409680550cfa1a04006412b85be209c02d8321105d03760bd87ff100206e415a836d08a601e204ac4e502f61f143e187bf05ba06e402d845b00f100fe272817b012a008401f8321107a0b04404402188ce0b2c3e287bf05ba0372006c0c700420b7c1e38067064603bc006411f8e32007400582cb078e019c386828d05fe13f44c5871481ef0aec1008062809b05a401b812a803b047c00e817b03aa013432886ad01ee018c37c40f7803a05ec387811f001603dc38a408d86b602344c48140803b047c00e80230016031427286b302531b0c07b86c8803b047c01184e500160b741628949025206f445b86d900f2007414b80e90a0622fc16e82c511e21b22094c6cd0d761b2c35983c705820acc1b6844b0d7d018e0b48062815b077c056411f8252047a095c2bb0aaa06cc4ce412982f61c3208fc6c11292008a062c2bb018900f601e86110776049c139813b03a626e40a884df08f5044e01b81ab0776049c089813b027e09441f24113835618441dd8127126a09cc10340eb86960c8416e80eb056a009421a83330fc203a407d8079037220ca075c6b701ee1b7a073c2bb133903961628067078e119c0a440dd86c625440cc89cc81730b2c1f584670971024e0498367028d02de017802880b70b1c02d40a3874a028a052c2b50149027e152824e812b0094232408d86b60e3202ec2cb04e10146480808e80530f1c16e82c5051a019c191836d01de0234014851509b61494161400d801a025201fc2df018e0032014c2cb07110036165846701f60cc429285270a2a135c006809e8047008c04e80dd023e00fc05b802901321024207403f813a01441c5803f02a60164075403f80a20aec0b982010046014415d82d306a605cc030805d03aa107404e811f0052037416680e5017200d4056855504fe00fc0f181e5038e09dc139818901ce015412980f3114102e611b82d9041204d425684b30172078c0f2817d0312068408982eb0f86106c0f9411f8256037609b8806816f020c40e409d80161c1c38a870d00621024387405b851a019c1e380dc80a3008c028809d026204dc014805b10d220fc204884c80b700a4041805b102a2074204881680b70b3401480e506420d2c05b883705660b7402d811f08be260c09440b7859a00a4204808f016e142c25f81bb01da209a072c83d01ca212a09bc145070904c6403812b9012200401584091005048e48d81a5029d047e1668280813b047c04e812b026e0b3408d8841107a04e441b405180161c1c38b871506420d2c09881230e121c3416282dd00a1048e38a834b06421c5c38682b3024504c638a83210e2e1c1c033871905960f1c1af870d051a0acc0984159810a205205bc0e5108a0ff42238241016d051641d88490592039209bc83f10e20b7408e412b90c6046c41d411f901620041598057013904761468029078e066c1b1811c80a300c4146806702b20ffc1b082b3026e0a7420b812b00a213f41e483cb08720e041f68519023e0d1209cc321129d048e018812282630b7420b412385ba07a402d40f7858a113a076c2cd086103960218903022103764be8950814706940c1892f119102561e382cb05be0bec19184d309ae136c1c480dd0aa2149c149829104d20614198406f87fa111c469402380460254051832700020264037808301ca207440b82c9054e11f4285850f097e13fc296837306b60e644878813104a0a0c0fa40e58106208440b83d31039028e1938001010204c4025c0350aaa05cc15d804b0146018204ac023064e000404a839300de026416482b3121a020c072409d892201bc04c80831042066c07640998106205204ac327000202041938001013a0c9c000809901ee048c16482b3121a13f4284808f012a1b0a091c099012a1b0207bc80b10020acc401808f0a1613fc120837281330c9c000849b0132202c08d880080470c9c0008081064e0004011812301ed008e0918023064e0004040813187160c9c000812f8d82) (ReplayFast.packedGroup 6 0x20e401882c5064e0154026882b038601ec3e481e101de0f5444f807c809b000c024804110b6092c1f4404180920c9c001808d1072013c02688190f9207840bd88050582016c41583230081013e00180490116000c41c808d00920c9c03382fd005a0c8c05081e0809b139440c4049803a013a01dc1af1309006e1dd8611035610f413183e308de11a4470803b012e006a021c3c7010900f618f892707cd00961b18480803b01c4001885d00a2009401e81d503da0074001868b0f92216403188050a62211a012c03d004a0074001803f0f9200f44cf834902e60aec0308201134a035c01581d503da000c06580cd130e215405680a3105601a442d4025803a000c3e4803d0102010c0ea81ed000600d4345805500c6040401288051056215411a80ed00b2216426282a502e61554454853b00c2012402680cd0146216a040c003108d006e1dd812704c6006c0a881d2809b0d8c044401d8102000c362803d00060234423804d10b220e40218003059211c44d182a91206142c40284ff036e00dc0b4801d06e5013604d8003009a00fc0b982bb1072201442a81e1133e018408e823710b6081416c408d80062172044c2cd078e0674459408587f223b2041c1ab11f101fe34e814d072901f627e852501620a72034c107098603d202ec06906460172038c00301021b12028c0031071013e0018710807b020c00188188043046c1e74003800600f4010884300e21b3c027871b00a21b3c4338843058a0b740bd81bd1266139440780e9036a1f4c067809c80e300f4001804f122a1c6a027c02b0042000c4338851081221b201ec00310860084001886710ea00f438d804f0d9e014417f850306ea05ec272880f0fa60b0417d80411069013e001803d0e360084433820d01d2214402184f710d900f6001804f007a0444428404f809e0e2c010800310ce21d442182dd06ba01c43678085104605ec272828b036a033c18a857080e3008400188670212141429d835d1292208c20283a90c1620d2027c0030e36210c001811b007901061a680548043000c4218021070e000c43680210fa6010443a804f0d9e01f4028c0851045013e001886d0fa6010443a89150041010600182c7089e2142010c0030e36008404086ce8043000c38d886d004200f604188228043000c38d803f10e600844214023855a052a010c0030d2a1a5c164885108fa113c28587d309fe2444031880e801b11b447540038006002c041800d00421f040018125001500860068003001601ac011803d0006002c041800d0006002c03580231042205440d828d0056205c010849100a226a2010c821059e0f1c33b8675011a024c02a8445102603c44bf84bd083e2072001c04f000600cc45680208007000c03886b302521b02010c04f008206a40068071009e010404483270c1606d4010880d0fa2213c4198841078607dc02182c512060a9c03f8870804301c4027820d01d2019c1e382cb011e0a3c01082df0a7a0244413802d0ffd024616583eb0a6e11541ce883c804300843e1408f906e200c3e382c1105102263e088210c16235c40987fd05822052020c04f11ae000c366800d0d7a0fec0388040809f008c038800d024e02240d583bb082a24d40f7804f03a6088c109808f001a000c038802301120eec02783830776049c0d5841503a6084c11181ef126a1af4047c03711a902260118071064e00340338089012a015408a823f064606d404882dd0132023c0d3859302c20a1c05b86f881330a340c9805d01310256044841100e2008c0018089070600dc0938327036a00340488095011e07e405d81c901061c3c09080e70e2d025616e81c900e20c9c12581930232106c2ca859302fa025404cc7190746213a04ac1c907d614d404180e309922794387409181321c32047c0830e1502260068821078e1c2416680710f820b7c07c8067102a0a3429e881c80e3023c01c88ad011e01c404882dd0112083430580e901fe235c02a8323012a00b407287fe812b023c10680e9109e010c27b886a8113024416e808f00e2000c00686cd07f6022446d837701d203fc35f80a701c9024604780710006019c360820d0c1603fc02a83231082209c02e828f106d023e011800d007a008c038800300ce023c14682c50122015419180950e321ab41e3805d0a2a1c2c27e89b9021205bc38b4095810601c2048c28d00ce175404187190e1601741908714811f01c4041870c80e3000c00686bd006a01c423c80710006003435e820d01fe0154191810b102603a4072881480e3003438482cd00460c9c033803d10420f1c0388055086e0c8c40a828d05ba00ac0728515102613f44f3814680e317542228813102e0e8c40a404f846e074c10f821101a100a6086820c804b27644cc89390122040c123825480070034038808500061f04040800b058a205c227881c8007000c251804e800701c4012800d010a208404787c107ea0b84040800b0e1200a402a800311ae1ff2001c3c706c626b4001408f80e20a34006806710420f1c163808f00d6002c17f84fd0a2a0c8c050408f801a0204384408d824e02fa038c00d02b1000e165881305e6119c07d81f700060f6a027c081001a057a025c23700c100fe02580b4803b0e2c1ad8143011900360068081007e00340358023003a01c40278111134e2132038c01d001a))) (q (ReplayFast.packedGroup 6 0x122006c00d01ea002c02e812a801b0c9c00682bb015a027406b804d133e0d4407782ef054e0062006c09d001604ac0248161011e046415480ad001604ac16480ef05c20a84114850301d2147c006802301e101861d8812a80a7044404b400780c601c404e80eb015a001c077404785760594023404f8566006a025c0a901ca01ec0308091000e027a023c21d0432088c11084e70095005e005812b002e036a00fc2a9001604ac164838b01ae02b4078827508fe142c00f84ff121a022a022c46d06a2248401ec1890191007e0db82e70436113200cc0510c11000e00980f5007a04ac001804501d604cc0244013808a00f407a812b009e0122001c0f5007a04ac00f8121008e014c009800300ce021c08f80b50572006c0798019020d019e03380530579019e090801301ea035c01e812b008e014c001803b0246246c0fe842d08be07ec0018321003e01f415c834b090a02da001c0870005004e029804701ea00f409580130122007c06780fd012e223c00d4013818e00f4009812b059a03d403384c108aa0eb447f80ea80cf03b404540138242011c19080f5007a04ac00f832701ae06ac03380cd056e01b4009833880cf10f422f8321059a03f4009832f0a4a14241b2809c80a7011c01e812b01ea014c07d80f5007a04ac02380530716019c1e780870145019e02380f5007a04ac05080538716014c21a80ea80a702fc06983d6808f0274023803d0256014c07a405d810e0122029c38b01d6021c0698048809f03bc1e780ea808f03d406b803d025602cc04783650a1613fc077899b01d5000e0018097056a0242022c03d006204aa01ec00b0073035c002812080670e1c0954031810e03d200dc3210035009602d82d7009d006e1a584ae802f0b2404d8095002e0dcc488835b0062022200bc09b00fa025427e850904ea0292003c0071335004e00980ac802b002c00280a68017002c06b4013869603ba005c00b09ca046407580ad0016246c1ad81fd08be24cc45b8013037a061c12e818303a208e422e80df00ea03a41248040801700944d6894d001603ac02481b1018e046400a83e30106249c00b808b013a055c0fb82ab007a0ef42e7401580ce00944d6800b009206c4484808f07fe057400a801b002e05da00ac049004a02b44d680c703620a24078827b08fe00542908016804b0094019804103620f9423581ea8067083c020402581d606c4193807700f222bc01c8183030e105408b823d048a096c1ad811903fe015200bc0c70316022a005c1b1121203d2002c0250016005c07a80eb008a0464272804907f6011c0458033005a055c1b180c705b623740024047808a046401280ff11b50116075801701ea00940058045011605ec1ec8049018e0c1415a80ee808b03ac00582e3004a00b41608049069a031a012c00b008a015416583c7009203ac272817b051a0464045802509fa107c056404581d6235c005808b005a0b74077403387f6002c1e3808b031e0d8c03980c10231002e035800a802f24240c483c7008a01041658033002e03ac02380530902030428283fb07ee14ec1ed84671026031406740538596040408680e1054e119c06a89cd0529011e4848189037e014c023810101c2045406c80f6808f0f1c06083fb0091005e00b8033808a010410680e9021603fc2728033008e0b74063805500920c8c05c40478142033408480b5051e0172019c0bf01a204a408f828d00b9005e075835b00660d741b1808b002e023a022c06b064e002a00bc2bb02de039c45188a7017608cc00b400986fe01ba003c2ef054e0b741a58321058a13f428185090a32147c45f891d053e0d0c1a0831709160cac0038009008a011c1368457084208b44c682d509e60d5420340038006108a036c00300d9035600180d4825b000c333412b80061baa094c0030eb5049e00187a0824b000c3c4412180061dba08fc0030f010476001874e8233000c39f411580061d0a086c0030e8904260018756820f000c3aa410580061d62081c0030f0d0406001874681f7000c3cc40f780061d0207ac0030d6103c6001877281df000c3b340eb80061d8a072c0030f51038e001875081c3000c3a440dd80061ec206dc0030f75035e001877081a3000c3c640cf80061e3a066c0030f15031e0018760817f000c3c940b780061e5a05ac0030ef902ce001879c8163000c3c240ad80061daa054c0030f59029e00187ae814b000c3d940a380061dfa050c0030f21027e001879e813b000c3b2409b80061e8a04cc0030f71025e00187a4812b000c3db409180061e52047c0030ed9023600187788117000c3ae408980061dea042c0030f690206001877480fb000c3d3407b8006198a038c0030cb101a6001865c80cf000c32d40638006195a030c0030cbd005610d85d2801f005400780a880b7027c219860880a30bd405e82f105ae08542068451009f110c0278613061e15aa027c30b061a1612026c04900820b4c200800306a21dca024c0030ebd00de0b48037036e079446c8063045e07f2020c0030ed1007615983ae8007000c00e800b011900f601e85b0806306ac26c8611024e246c05940038092000c020885b006220140bd81c11032242410b40318006215c00180490082216c41c8321006225343e489ad105606c445a83e506b6117c11240318642000c024804110b6) (q (ReplayFast.packedGroup 5 0xd4001809d054e0bbc304844105ea02f4028840b042a087c012890f06b216e2004c0050716004a002c005000f000c005812b000e0102002c08f00120b4c1a88003000a03ac04e82a901ae005c1bf83fd00fe183a004c2d1000a03ac04e8003054a002400b800d04c20cb423b801905110036001800b025600f41f240098006002c022812a800b03ac001800b0256001415282bd008a2624000830707b9001600182d306a20f82001c0ef0002005401980eb000600540028009001a040c029809e801b00fc024400981d603d4010805c80070054000803303b2006c002801501ae048400e8023003e0754006804d004e000c004806b00020e3c023802b12320be4007816f02ea07c4458839b021e0a2401481c504ae21ba007c0350782265402f8011015e003a015c2d902de00a405980d9010100a6032808b05fa03641928104804f00044cc80ab05ee0de406181f10196016a011c2d3003f0aec047401d86a2267c1c78002803700540188002801307540008189032a064400481ef025a024c0424015801a0102002c00d008203ac00282b3002a04ac02b812100920acc00a812b02c20ebc06b401580520002002c0eb000203d40028049010e00ca006c121000e008c095400988060492002c00109ca0182001c03300030004095800b0006047400280e280070004095800b01d6009c077802f00120c841a580030036089c153800d0039000e00f80028013005406e400181d6009c077800101ea046417f8503117e0b1407c89690159000608c80eb004e03bc00081b501aa00b400481d5005602a415989b3032a06340538113010100ae07c802b006d002607c802b03da0024081804f0161002607c802b001200de00d82b300950026162806901520acc08d89b3001200dc04040098152046c05982a10a0e131c28284b5056604f4417803b01ba0024052402d805a0a9c01c80a30166267c1a48173057603e419082eb044e06241ad81e5073e0f1201cc03902c20baa01cc2a7016500b615d838b01f200ac00d89b300b202c40eb818d0b6a05bc04040278002010200fc0e901f20834095401d81320d8c46b808c801b00140934001801a0004075809d003a0a9c077401d813a0066005812b00b2011400f80ee800303ac00683270002015c077802102360a9c07a803f013d000600080d6801b03ac024800d003200e4090811901ae009c047801d01dd009e164828d015a035c1e3836900aa00c406b80ad0592267c1a880ef01e20b84016808b004e14fc27f839d0139009e01380430302031a01cc00d007204aa011c00501ad00660248019025604840c9818f018e2574045401982c2) (ReplayFast.packedGroup 0 0x6b8007000a002415d8327007e013407780ad01d6001400482bb0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15126 : (runProg 6 (evenMask 217) (s15126,get4 s15126 0) p15126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7401 u16 16) u80 80) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1351,Z2868,Z5755⟩,⟨⟨(R u8 Z354 8),Z7674,(R u8 Z354 8),(R u8 Z354 8)⟩,Z1643,(R (R Z3258 u111 111) u119 119),(R (R (R Z6311 u16 16) u80 80) u98 98)⟩,⟨Z703,Z2231,Z3635,Z6913⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2601,Z5035,(R (R Z7111 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7431 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1390 91),(R u57 Z2947 57),(R Z5811 u120 120)⟩,⟨Z482,(R Z1787 u39 39),Z3279,(R (R Z6534 u98 98) u99 99)⟩,⟨Z744,(R u37 Z2278 37),Z3726,(R Z6954 u111 111)⟩,⟨(R u85 Z1123 85),Z2659,Z5146,(R (R Z7142 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7450 u16 16) u80 80) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1475 85),(R u121 (R u91 Z3041 91) 121),(R Z5871 u120 120)⟩,⟨(R u91 Z555 91),(R u37 Z1885 37),Z3375,(R (R (R Z6783 u16 16) u80 80) u98 98)⟩,⟨Z931,(R Z2403 u39 39),Z3821,(R Z7039 u71 71)⟩,⟨Z1140,(R Z2696 u120 120),Z5403,(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z7474 u16 16) u80 80) u111 111),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1539,Z3166,(R Z6154 u71 71)⟩,⟨(R (R Z666 u69 69) u109 109),Z2132,Z3443,(R Z6865 u108 108)⟩,⟨Z1018,Z2557,Z4958,(R (R (R Z7071 u16 16) u71 71) u80 80)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120),Z5496,(R Z7262 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7406 u16 16) u80 80) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1357,(R u121 Z2931 121),(R Z5764 u120 120)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z7735 u98 98) u99 99),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,(R Z1656 u80 80),Z3265,(R (R (R Z6322 u16 16) u80 80) u108 108)⟩,⟨Z707,Z2236,Z3642,(R (R Z6934 u16 16) u80 80)⟩,⟨Z1095,(R (R Z2646 u99 99) u119 119),Z5078,(R Z7115 u71 71)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7435 u16 16) u80 80) u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1400 27),(R u121 Z2975 121),(R Z5847 u120 120)⟩,⟨Z506,Z1821,Z3284,(R Z6630 u108 108)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2339,Z3746,(R (R Z7002 u99 99) u108 108)⟩,⟨(R u85 Z1127 85),Z2663,Z5162,(R Z7159 u71 71)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1496,Z3072,(R Z6002 u108 108)⟩,⟨(R Z586 u16 16),(R u37 Z1912 37),Z3382,(R (R (R Z6788 u16 16) u80 80) u111 111)⟩,⟨Z935,Z2435,Z3841,(R (R Z7046 u71 71) u108 108)⟩,⟨Z1158,(R u37 Z2712 37),Z5409,(R (R (R Z7195 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7479 u16 16) u80 80) u111 111),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1565 27),Z3186,(R (R Z6174 u16 16) u80 80)⟩,⟨Z671,(R (R Z2167 u98 98) u108 108),Z3495,(R Z6884 u71 71)⟩,⟨Z1027,Z2574,Z5013,(R (R (R Z7076 u16 16) u71 71) u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z2805 u102 102) u120 120),Z5608,(R (R Z7293 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7410 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1379 91),(R u121 Z2936 121),Z5780⟩,⟨⟨(R u65 Z437 65),(R Z7783 u99 99),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u37 (R u1 Z1677 1) 37),Z3270,(R (R Z6338 u16 16) u80 80)⟩,⟨Z717,Z2241,Z3649,(R (R (R Z6939 u16 16) u80 80) u108 108)⟩,⟨Z1109,Z2651,Z5085,(R (R (R Z7128 u71 71) u98 98) u99 99)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7440 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1422 91),(R u121 Z2980 121),Z5851⟩,⟨Z510,Z1828,Z3306,(R (R (R Z6733 u16 16) u71 71) u80 80)⟩,⟨Z901,Z2354,Z3757,(R Z7018 u108 108)⟩,⟨(R u85 Z1131 85),Z2667,Z5314,(R (R (R Z7165 u71 71) u111 111) u119 119)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R (R Z7459 u16 16) u80 80) u99 99) u119 119),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1507,(R Z3101 u108 108),(R (R Z6044 u16 16) u80 80)⟩,⟨(R (R Z614 u80 80) u108 108),(R u104 (R u103 Z2042 103) 104),Z3394,(R (R Z6792 u16 16) u80 80)⟩,⟨(R u91 Z979 91),(R u104 Z2475 104),Z3866,(R (R Z7051 u71 71) u119 119)⟩,⟨(R u85 Z1176 85),Z2766,(R Z5460 u120 120),(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨Z290,(R (R Z7483 u16 16) u80 80),Z290,Z290⟩,(R u91 Z1586 91),Z3200,(R (R Z6294 u16 16) u80 80)⟩,⟨Z679,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3574,(R Z6895 u71 71)⟩,⟨Z1032,Z2585,Z5023,(R (R (R (R Z7080 u16 16) u71 71) u80 80) u119 119)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2829 u39 39),Z5735,(R (R (R Z7300 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1384 91),(R u121 Z2942 121),Z5790⟩,⟨⟨Z455,Z7837,Z455,Z455⟩,Z1735,Z3274,(R (R Z6346 u16 16) u80 80)⟩,⟨(R Z723 u80 80),Z2245,Z3666,(R (R Z6943 u16 16) u80 80)⟩,⟨Z1113,Z2655,Z5116,(R (R (R Z7138 u71 71) u99 99) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1429 91),(R u57 (R u27 Z3014 27) 57),(R Z5863 u120 120)⟩,⟨(R u91 Z544 91),Z1838,Z3352,(R (R Z6764 u16 16) u80 80)⟩,⟨Z908,(R (R Z2376 u102 102) u109 109),Z3814,Z7024⟩,⟨Z1135,Z2673,Z5376,(R (R Z7170 u71 71) u119 119)⟩⟩,⟨⟨⟨Z187,(R (R (R Z7470 u16 16) u80 80) u108 108),Z187,Z187⟩,Z1533,(R u57 Z3112 57),(R (R (R Z6111 u16 16) u71 71) u80 80)⟩,⟨Z640,(R (R Z2112 u97 97) u109 109),Z3417,(R (R Z6849 u99 99) u108 108)⟩,⟨Z1002,(R u121 Z2529 121),Z3891,(R (R Z7059 u71 71) u99 99)⟩,⟨(R u8 Z1217 8),Z2777,(R Z5469 u120 120),Z7212⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7506,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1606,Z3206,(R (R Z6306 u16 16) u80 80)⟩,⟨Z689,Z2226,Z3613,(R (R Z6902 u16 16) u80 80)⟩,⟨Z1039,(R Z2592 u98 98),Z5028,(R (R Z7093 u71 71) u119 119)⟩,⟨Z1344,Z2861,(R Z5748 u120 120),(R (R Z7304 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7402 u16 16) u80 80) u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1354,Z2870,Z5756⟩,⟨⟨(R u8 Z356 8),Z7675,(R u8 Z356 8),(R u8 Z356 8)⟩,Z1647,(R Z3260 u111 111),(R (R (R Z6312 u16 16) u80 80) u98 98)⟩,⟨Z704,Z2232,Z3637,Z6914⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z2641 u99 99) u119 119),Z5039,(R Z7112 u71 71)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7432 u16 16) u80 80) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1391 91),(R u57 Z2948 57),Z5820⟩,⟨Z483,(R Z1788 u39 39),Z3281,(R Z6554 u98 98)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R u37 Z2285 37),Z3729,Z6976⟩,⟨(R u85 Z1124 85),Z2660,(R Z5153 u120 120),(R (R Z7144 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z7451 u16 16) u80 80) u98 98) u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1481 85),Z3052,Z5962⟩,⟨(R u91 Z557 91),(R (R u37 Z1888 37) u39 39),Z3376,(R (R (R Z6784 u16 16) u80 80) u99 99)⟩,⟨Z932,(R Z2404 u39 39),Z3823,(R Z7041 u71 71)⟩,⟨Z1141,(R Z2698 u120 120),(R Z5404 u120 120),(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7475 u16 16) u80 80),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1544,Z3173,(R Z6155 u71 71)⟩,⟨(R (R Z668 u69 69) u109 109),Z2135,Z3445,Z6870⟩,⟨Z1021,Z2560,Z4982,(R (R (R (R Z7072 u16 16) u71 71) u80 80) u98 98)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5504 u120 120),(R Z7275 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7407 u16 16) u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1358,(R u121 Z2932 121),(R Z5775 u120 120)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z7751 u98 98) u108 108),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R Z1658 u80 80),Z3266,(R (R (R Z6324 u16 16) u80 80) u108 108)⟩,⟨Z714,Z2237,Z3644,(R (R Z6935 u16 16) u80 80)⟩,⟨Z1106,Z2647,Z5079,(R (R Z7118 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1403 27),(R u121 Z2976 121),(R Z5848 u120 120)⟩,⟨Z507,Z1822,Z3289,(R Z6638 u108 108)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2350,Z3750,(R Z7003 u99 99)⟩,⟨(R u85 Z1128 85),Z2664,(R Z5183 u120 120),(R Z7160 u71 71)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7456 u16 16) u80 80) u99 99) u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1500,Z3074,Z6014⟩,⟨Z593,(R u37 Z1913 37),Z3384,(R (R Z6789 u16 16) u80 80)⟩,⟨(R u91 Z967 91),Z2436,Z3854,(R Z7047 u71 71)⟩,⟨Z1167,(R u37 Z2714 37),(R Z5412 u120 120),(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7480 u16 16) u80 80) u111 111),Z247,Z247⟩,(R u27 Z1571 27),Z3192,(R Z6206 u108 108)⟩,⟨Z676,(R (R Z2169 u98 98) u108 108),Z3496,(R (R (R Z6886 u16 16) u71 71) u80 80)⟩,⟨Z1028,Z2578,(R Z5017 u120 120),(R (R (R (R Z7077 u16 16) u71 71) u80 80) u111 111)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2813,Z5708,(R (R Z7295 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7423 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1380 91),(R u121 Z2938 121),(R Z5783 u120 120)⟩,⟨⟨(R u65 Z441 65),(R Z7784 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u37 (R u1 Z1678 1) 37),Z3271,(R (R Z6340 u16 16) u80 80)⟩,⟨(R Z718 u80 80),Z2242,Z3651,(R (R Z6940 u16 16) u80 80)⟩,⟨Z1110,Z2652,Z5093,(R (R (R Z7130 u71 71) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7441 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1423 91),(R u121 Z2981 121),(R Z5853 u120 120)⟩,⟨Z511,Z1832,Z3309,(R (R Z6749 u16 16) u80 80)⟩,⟨Z905,Z2367,Z3799,(R Z7019 u108 108)⟩,⟨Z1132,Z2668,(R Z5323 u120 120),(R (R Z7166 u71 71) u111 111)⟩⟩,⟨⟨⟨Z165,(R (R (R Z7460 u16 16) u80 80) u99 99),Z165,Z165⟩,Z1513,(R Z3102 u108 108),Z6090⟩,⟨(R (R Z616 u80 80) u108 108),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z3412,(R Z6799 u108 108)⟩,⟨(R u91 Z980 91),(R (R (R Z2484 u80 80) u108 108) u111 111),Z3868,(R (R (R Z7053 u16 16) u71 71) u80 80)⟩,⟨(R (R Z1199 u71 71) u119 119),Z2768,Z5463,(R (R (R Z7200 u16 16) u80 80) u119 119)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z7484 u16 16) u80 80) u119 119),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1590 91),Z3201,(R (R Z6296 u16 16) u80 80)⟩,⟨Z680,(R (R Z2220 u99 99) u108 108),Z3579,(R (R Z6896 u71 71) u111 111)⟩,⟨Z1034,(R Z2588 u98 98),(R Z5025 u120 120),(R (R (R Z7081 u16 16) u71 71) u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z2830 u39 39),Z5736,(R (R Z7301 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7428 u16 16) u80 80),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1385 91),(R u121 Z2943 121),Z5793⟩,⟨⟨Z459,(R Z7838 u119 119),Z459,Z459⟩,Z1736,Z3275,(R (R Z6348 u16 16) u80 80)⟩,⟨Z724,Z2247,Z3668,(R (R (R Z6944 u16 16) u80 80) u119 119)⟩,⟨Z1114,Z2656,Z5125,(R (R Z7139 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1430 91),(R u121 (R u91 Z3029 91) 121),(R Z5865 u120 120)⟩,⟨(R u91 Z546 91),(R u104 Z1863 104),Z3359,(R (R Z6779 u16 16) u80 80)⟩,⟨Z909,(R (R Z2377 u102 102) u109 109),Z3816,(R Z7027 u111 111)⟩,⟨Z1136,Z2688,Z5377,(R (R Z7172 u71 71) u119 119)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1534,(R u121 Z3132 121),(R (R (R Z6112 u16 16) u71 71) u80 80)⟩,⟨Z642,Z2117,Z3420,(R Z6850 u99 99)⟩,⟨Z1005,Z2541,Z4922,(R (R Z7061 u71 71) u108 108)⟩,⟨(R u8 Z1218 8),Z2778,Z5471,Z7232⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7554,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1621,Z3209,(R (R Z6308 u16 16) u80 80)⟩,⟨Z690,Z2227,Z3620,(R Z6907 u98 98)⟩,⟨Z1041,(R Z2593 u98 98),Z5029,(R Z7094 u71 71)⟩,⟨Z1345,Z2863,(R Z5749 u120 120),(R (R (R Z7305 u16 16) u80 80) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1355,Z2872,(R Z5757 u120 120)⟩,⟨⟨(R u8 Z359 8),(R Z7676 u119 119),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1650,(R (R Z3262 u111 111) u119 119),(R (R (R Z6314 u16 16) u80 80) u99 99)⟩,⟨Z705,Z2233,Z3639,(R (R Z6917 u16 16) u80 80)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z2642 u119 119),(R Z5051 u120 120),(R (R Z7113 u71 71) u111 111)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7433 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1392 91),(R u121 Z2973 121),Z5822⟩,⟨Z484,Z1818,Z3282,(R Z6558 u98 98)⟩,⟨Z830,(R u37 Z2291 37),Z3742,(R Z6995 u98 98)⟩,⟨(R u85 Z1125 85),Z2661,Z5154,(R (R Z7154 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z7452 u16 16) u80 80) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1482 85),Z3066,(R (R Z5970 u16 16) u80 80)⟩,⟨Z565,(R u37 Z1910 37),Z3378,(R (R (R Z6786 u16 16) u80 80) u108 108)⟩,⟨Z933,(R Z2406 u39 39),Z3824,(R Z7042 u71 71)⟩,⟨Z1147,(R Z2699 u120 120),Z5405,(R (R (R Z7192 u16 16) u80 80) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7476 u16 16) u80 80),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1550,Z3175,(R Z6156 u71 71)⟩,⟨(R (R Z669 u69 69) u109 109),Z2150,Z3446,(R Z6874 u111 111)⟩,⟨Z1025,Z2568,Z4983,(R (R (R (R Z7073 u16 16) u71 71) u80 80) u99 99)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5505 u120 120),Z7279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7408 u16 16) u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1377 27),(R u121 Z2933 121),Z5776⟩,⟨⟨(R u1 Z411 1),(R (R Z7776 u99 99) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u37 (R u1 Z1666 1) 37),Z3268,(R (R Z6334 u16 16) u80 80)⟩,⟨Z715,Z2238,Z3645,(R (R (R Z6936 u16 16) u80 80) u98 98)⟩,⟨Z1107,Z2648,Z5083,(R (R Z7121 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7438 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1404 27),(R u121 Z2977 121),(R Z5849 u120 120)⟩,⟨Z508,Z1826,Z3302,(R (R Z6716 u16 16) u80 80)⟩,⟨Z894,Z2351,Z3754,(R Z7005 u99 99)⟩,⟨(R u85 Z1129 85),Z2665,Z5184,(R (R Z7163 u71 71) u111 111)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R (R Z7457 u16 16) u80 80) u99 99),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1501,(R Z3099 u108 108),Z6016⟩,⟨Z605,(R u37 Z1914 37),Z3390,(R (R Z6790 u16 16) u80 80)⟩,⟨(R u91 Z971 91),Z2438,Z3860,(R Z7049 u71 71)⟩,⟨(R Z1169 u21 21),Z2753,(R Z5414 u120 120),(R (R (R Z7197 u16 16) u80 80) u111 111)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R (R (R Z7481 u16 16) u80 80) u111 111) u119 119),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u27 Z1572 27),Z3198,Z6210⟩,⟨Z677,Z2171,Z3510,(R Z6887 u71 71)⟩,⟨Z1029,Z2580,Z5021,(R (R (R Z7078 u16 16) u71 71) u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2817,Z5709,(R (R (R Z7297 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7424 u16 16) u80 80) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1381 91),(R u121 Z2939 121),(R Z5785 u120 120)⟩,⟨⟨(R u65 Z443 65),(R Z7819 u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1733,Z3272,(R (R (R Z6342 u16 16) u80 80) u119 119)⟩,⟨(R Z719 u80 80),Z2243,Z3661,(R (R (R Z6941 u16 16) u80 80) u111 111)⟩,⟨Z1111,Z2653,Z5106,(R (R Z7133 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7442 u16 16) u80 80) u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1424 91),(R u121 Z2982 121),Z5854⟩,⟨(R u27 Z518 27),Z1833,Z3326,Z6760⟩,⟨Z906,Z2368,Z3810,(R (R Z7020 u108 108) u119 119)⟩,⟨Z1133,Z2670,Z5373,(R Z7167 u71 71)⟩⟩,⟨⟨⟨Z176,(R (R (R Z7468 u16 16) u80 80) u108 108),Z176,Z176⟩,Z1523,(R Z3103 u108 108),Z6100⟩,⟨(R (R Z617 u80 80) u108 108),Z2086,Z3413,Z6800⟩,⟨Z989,(R u57 Z2499 57),Z3875,(R Z7056 u71 71)⟩,⟨Z1201,Z2775,Z5464,(R (R Z7201 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z7486 u16 16) u80 80) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1591 91),Z3202,(R (R Z6302 u16 16) u80 80)⟩,⟨Z681,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3596,(R Z6897 u71 71)⟩,⟨Z1035,(R Z2590 u98 98),Z5026,(R (R Z7090 u71 71) u111 111)⟩,⟨Z1307,(R Z2831 u39 39),Z5737,(R (R (R Z7302 u16 16) u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7429 u16 16) u80 80) u111 111),Z35,Z35⟩,(R u91 Z1387 91),(R u121 Z2944 121),Z5799⟩,⟨⟨Z480,(R Z7840 u119 119),Z480,Z480⟩,Z1737,Z3277,(R Z6362 u98 98)⟩,⟨Z739,Z2248,Z3670,(R (R Z6945 u16 16) u80 80)⟩,⟨Z1115,Z2657,Z5127,(R (R (R Z7140 u71 71) u99 99) u111 111)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z7448 u16 16) u80 80) u98 98) u111 111),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1447,(R u121 (R u91 Z3038 91) 121),(R Z5869 u120 120)⟩,⟨(R u91 Z548 91),(R (R (R Z1868 u98 98) u99 99) u108 108),Z3372,(R (R Z6781 u16 16) u80 80)⟩,⟨Z925,(R (R Z2379 u102 102) u109 109),Z3817,Z7031⟩,⟨Z1137,Z2689,(R Z5378 u120 120),(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R (R Z7472 u16 16) u80 80) u108 108) u119 119),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1536,(R u121 Z3138 121),(R (R Z6152 u71 71) u111 111)⟩,⟨Z643,Z2128,Z3434,(R Z6852 u99 99)⟩,⟨Z1008,Z2553,Z4943,(R (R (R Z7068 u16 16) u71 71) u80 80)⟩,⟨(R u8 Z1221 8),Z2779,Z5494,(R Z7254 u98 98)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z7561,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1634,Z3211,(R (R (R Z6309 u16 16) u80 80) u98 98)⟩,⟨Z691,Z2229,Z3632,(R Z6910 u108 108)⟩,⟨(R u85 Z1070 85),Z2594,(R Z5032 u120 120),(R (R Z7108 u71 71) u98 98)⟩,⟨Z1347,Z2864,Z5750,(R (R Z7399 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7405 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1356,(R u57 Z2929 57),Z5759⟩,⟨⟨(R u8 Z365 8),(R Z7678 u111 111),(R u8 Z365 8),(R u8 Z365 8)⟩,(R Z1655 u80 80),Z3264,(R (R (R Z6316 u16 16) u80 80) u99 99)⟩,⟨Z706,Z2235,Z3641,(R (R Z6932 u16 16) u80 80)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z2645 u99 99) u119 119),Z5055,(R Z7114 u71 71)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1393 91),(R u121 Z2974 121),(R Z5832 u120 120)⟩,⟨Z485,Z1820,Z3283,(R Z6590 u99 99)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2329,Z3745,(R Z6997 u98 98)⟩,⟨(R u85 Z1126 85),Z2662,Z5160,(R (R Z7157 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z7454 u16 16) u80 80) u99 99) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1487 85),Z3069,(R Z5994 u99 99)⟩,⟨Z580,(R u37 Z1911 37),Z3380,(R (R Z6787 u16 16) u80 80)⟩,⟨Z934,(R Z2407 u39 39),Z3835,(R (R Z7044 u71 71) u99 99)⟩,⟨Z1148,(R u37 Z2703 37),(R Z5408 u120 120),(R (R (R Z7193 u16 16) u80 80) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z7477 u16 16) u80 80) u119 119),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1551,Z3178,(R Z6160 u71 71)⟩,⟨(R (R Z670 u69 69) u109 109),(R (R Z2165 u98 98) u108 108),Z3449,Z6878⟩,⟨Z1026,Z2571,Z5012,(R (R (R (R Z7075 u16 16) u71 71) u80 80) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z2804 u102 102) u117 117),Z5543,Z7280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7409 u16 16) u80 80) u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1378 91),(R u121 Z2934 121),(R Z5779 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z7778 u99 99) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u37 (R u1 Z1672 1) 37),Z3269,(R (R Z6336 u16 16) u80 80)⟩,⟨Z716,Z2239,Z3647,(R (R (R Z6937 u16 16) u80 80) u99 99)⟩,⟨Z1108,Z2649,(R Z5084 u120 120),(R Z7124 u71 71)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7439 u16 16) u80 80) u111 111),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1421 91),(R u121 Z2979 121),Z5850⟩,⟨Z509,Z1827,Z3303,(R Z6724 u108 108)⟩,⟨Z896,Z2353,Z3756,(R Z7016 u108 108)⟩,⟨(R u85 Z1130 85),Z2666,(R Z5187 u120 120),(R (R Z7164 u71 71) u111 111)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7458 u16 16) u80 80) u99 99),Z141,Z141⟩,Z1504,Z3100,(R (R Z6042 u16 16) u80 80)⟩,⟨(R (R Z613 u80 80) u108 108),(R u37 Z1915 37),Z3392,(R (R (R Z6791 u16 16) u80 80) u119 119)⟩,⟨(R u91 Z977 91),Z2441,Z3861,(R Z7050 u71 71)⟩,⟨(R u85 Z1175 85),Z2764,Z5433,(R (R Z7198 u16 16) u80 80)⟩⟩,⟨⟨⟨Z272,(R (R (R Z7482 u16 16) u80 80) u111 111),Z272,Z272⟩,(R u91 Z1584 91),Z3199,Z6218⟩,⟨Z678,Z2175,Z3536,(R (R Z6894 u71 71) u108 108)⟩,⟨Z1031,Z2582,Z5022,(R (R (R Z7079 u16 16) u71 71) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2827 u39 39),(R Z5734 u120 120),(R (R (R Z7298 u16 16) u80 80) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7425 u16 16) u80 80) u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1383 91),(R u121 Z2941 121),Z5789⟩,⟨⟨(R u65 Z450 65),(R Z7820 u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1734,Z3273,(R (R (R Z6344 u16 16) u80 80) u119 119)⟩,⟨(R Z720 u80 80),Z2244,Z3665,(R (R Z6942 u16 16) u80 80)⟩,⟨Z1112,Z2654,Z5115,(R (R Z7136 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z7444 u16 16) u80 80) u98 98) u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1426 91),(R u57 (R u27 Z3003 27) 57),(R Z5857 u120 120)⟩,⟨(R u91 Z541 91),Z1834,Z3351,Z6761⟩,⟨Z907,Z2371,Z3813,Z7023⟩,⟨Z1134,Z2672,Z5374,(R Z7169 u71 71)⟩⟩,⟨⟨⟨Z177,(R (R (R (R Z7469 u16 16) u80 80) u108 108) u111 111),Z177,Z177⟩,Z1527,(R u57 Z3106 57),(R (R (R Z6109 u16 16) u71 71) u80 80)⟩,⟨Z618,(R u121 Z2093 121),Z3415,(R Z6844 u98 98)⟩,⟨Z1001,(R u121 Z2516 121),Z3881,(R (R Z7058 u71 71) u98 98)⟩,⟨(R u8 Z1213 8),Z2776,Z5467,(R Z7205 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z7488 u16 16) u80 80) u119 119),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1596 91),Z3204,(R (R Z6304 u16 16) u80 80)⟩,⟨Z688,Z2224,Z3603,(R Z6898 u71 71)⟩,⟨Z1038,(R Z2591 u98 98),Z5027,(R Z7092 u71 71)⟩,⟨Z1324,Z2860,(R Z5747 u120 120),(R (R Z7303 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7430 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1388 91),(R u121 Z2945 121),Z5804⟩,⟨Z481,(R Z1786 u39 39),Z3278,Z6390⟩,⟨Z742,Z2249,Z3697,(R Z6952 u108 108)⟩,⟨(R u85 Z1122 85),Z2658,Z5136,(R (R Z7141 u71 71) u99 99)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7449 u16 16) u80 80) u98 98),Z88,Z88⟩,(R Z1469 u21 21),(R u121 (R u91 Z3040 91) 121),(R Z5870 u120 120)⟩,⟨(R u91 Z550 91),(R u37 Z1876 37),Z3373,(R (R Z6782 u16 16) u80 80)⟩,⟨Z930,(R (R Z2380 u102 102) u109 109),Z3820,(R (R (R Z7038 u16 16) u71 71) u80 80)⟩,⟨Z1138,Z2693,Z5379,(R (R Z7188 u16 16) u80 80)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7473 u16 16) u80 80) u108 108),Z191,Z191⟩,Z1538,Z3158,(R Z6153 u71 71)⟩,⟨Z647,Z2130,Z3441,(R Z6853 u99 99)⟩,⟨Z1010,Z2554,Z4957,(R (R (R Z7070 u16 16) u71 71) u80 80)⟩,⟨(R Z1248 u72 72),Z2797,(R Z5495 u120 120),(R Z7259 u99 99)⟩⟩,⟨⟨⟨(R Z326 u39 39),(R Z7654 u99 99),(R Z326 u39 39),(R Z326 u39 39)⟩,Z1641,Z3219,(R (R (R Z6310 u16 16) u80 80) u98 98)⟩,⟨Z702,Z2230,Z3633,Z6911⟩,⟨(R u85 Z1079 85),Z2600,Z5033,(R (R Z7109 u71 71) u99 99)⟩,⟨Z1350,Z2866,Z5751,(R (R Z7400 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15126 ok15126)
