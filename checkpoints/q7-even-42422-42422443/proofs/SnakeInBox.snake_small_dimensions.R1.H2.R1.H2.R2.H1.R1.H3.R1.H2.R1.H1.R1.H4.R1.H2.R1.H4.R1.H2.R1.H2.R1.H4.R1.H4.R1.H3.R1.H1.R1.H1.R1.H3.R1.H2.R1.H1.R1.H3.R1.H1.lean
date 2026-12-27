import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 15369412777) (lf 1080980469271134236) (lf 15369412777) (lf 15369412777)) (node (lf 1062970472097415308) (lf 1802332) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203907735759)) (node (node (lf 7379454317793767399558) (lf 109964250251288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 1144046259633373248) (lf 35737416605737) (lf 35737416605737)) (node (lf 8255168603) (lf 96767358402586) (lf 8255168603) (lf 8255168603)) (lf 1693423836756508728)) (node (node (lf 14429642899) (lf 954870336271843392) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 7231817306008113594376) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 9445732872617296904260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023841377)) (node (node (lf 14832378013) (lf 131951999713310) (lf 14832378013) (lf 14832378013)) (node (lf 141300197630113) (lf 8117459182130410602508) (lf 141300197630113) (lf 141300197630113)) (lf 132506789404901) (lf 3359011))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 9371810772940340330536) (lf 15503515783) (lf 15503515783)) (node (lf 1728595) (lf 5903651739295679725588) (lf 1728595) (lf 1728595)) (lf 141303419347177)) (node (node (lf 97317584773257) (lf 1116999920441557020) (lf 97317584773257) (lf 97317584773257)) (node (lf 1080961229026295952) (lf 136355549610104) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332555767837) (lf 107762877497376) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 101715631349909) (lf 138551888470140) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980123805) (lf 122054918258696) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 127558113624156) (lf 1876069) (lf 1876069)) (lf 141304358904033)) (node (node (lf 122606352326807) (lf 109963646206010) (lf 122606352326807) (lf 122606352326807)) (node (lf 117111747322053) (lf 87970862596116) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 3359031))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 1144019866924613676) (lf 12416589993) (lf 12416589993)) (node (lf 12544200348022960848916) (lf 96766955749396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2007251)) (node (node (lf 15944596496403) (lf 1116999921246863400) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564857) (lf 1144050660901109880) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 9445732852826087604256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14020102025498824900700)) (node (node (lf 837756402579759250) (lf 1135030264486920288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341871) (lf 120955675049996) (lf 8523341871) (lf 8523341871)) (lf 16443580645) (lf 9482770504547611443392)) (node (node (lf 35736342732825) (lf 139651399680126) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466154191170060422) (lf 127553684439066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925347) (lf 3178821))) (node (node (node (lf 1188972293469052932) (lf 107214867136570) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 164933992316973) (lf 1144024268595511348) (lf 164933992316973) (lf 164933992316973)) (node (lf 1098999269653250196) (lf 129752305074196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980582645)) (node (node (lf 117110136348821) (lf 1135014320159031342) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 120955406614536) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 8117459212916736180292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14093889002893577404510)) (node (node (lf 10478164982626875818004) (lf 756690508969213980) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705568800) (lf 84671790792716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 128108608413863) (lf 3326221)) (node (node (lf 123705863938201) (lf 138554572406908) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679555) (lf 127555160834096) (lf 1679555) (lf 1679555)) (lf 139104127590605) (lf 3342673)))) (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 15302295720) (lf 9298167905236374257692) (lf 15302295720) (lf 15302295720)) (node (lf 909391) (lf 1949806) (lf 909391) (lf 909391)) (lf 9372026984762366017742)) (node (node (lf 1155085) (lf 131954482806808) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 131955624050772) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846135515) (lf 8781532969282489057306) (lf 16846135515) (lf 16846135515)) (lf 1153058410180968632)) (node (node (lf 7895918115861830975622) (lf 1035935129564659776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056379) (lf 6493974564656153624584) (lf 2056379) (lf 2056379)) (node (lf 141302345474209) (lf 122059079008326) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 14832345229) (lf 131952670801960) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 127552744914956) (lf 581699) (lf 581699)) (lf 132506789404873) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 131954818482216) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916691) (lf 8117261028144852451348) (lf 14295916691) (lf 14295916691)) (lf 1153054011731837160)) (node (node (lf 96767761850504) (lf 109964250300446) (lf 96767761850504) (lf 96767761850504)) (node (lf 1482805) (lf 1144052857240010876) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 8117459193125526880288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816699)) (node (node (lf 720660063086346376) (lf 131955624009812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1135012671697354908) (lf 8707854069482969071624) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 13134604257418583777378) (lf 130856782774366) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224751841)) (node (node (lf 855771900802187414) (lf 1008911879311720512) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412634141899923931268) (lf 1212436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 15637881001) (lf 131955757334572) (lf 15637881001) (lf 15637881001)) (node (lf 121510330785989) (lf 8117450179329202356244) (lf 121510330785989) (lf 121510330785989)) (lf 137455329886418)) (node (node (lf 46732801187861) (lf 13423370284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 76974940848136) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 8117450194722365145136) (lf 53332690001951) (lf 53332690001951)) (lf 16980599005)) (node (node (lf 981886983952621714) (lf 1135032463510175844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575583) (lf 140746884644876) (lf 12953575583) (lf 12953575583)) (lf 15906676933) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 1008923973939626070) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128106595147913) (lf 108862389141536) (lf 128106595147913) (lf 128106595147913)) (lf 59930565189677) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 123158389719136) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702695) (lf 1080987068354265146) (lf 11879702695) (lf 11879702695)) (node (lf 1540278906820018198) (lf 8560280123490093989908) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980549861)) (node (node (lf 7822230218758660702340) (lf 1026927929504596020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 140746616209416) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 120959433146436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358887647)) (node (node (lf 121506840682651) (lf 109961632940060) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575585) (lf 87970325725196) (lf 12953575585) (lf 12953575585)) (lf 1071984270166999238) (lf 3408153)) (node (node (lf 106113677861009) (lf 1144052853481914492) (lf 106113677861009) (lf 106113677861009)) (node (lf 1794255) (lf 120959433146436) (lf 1794255) (lf 1794255)) (lf 1135039063399416012) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 130856648556636) (lf 16040714439) (lf 16040714439)) (lf 9372026984762097385646)) (node (node (lf 85771571798148) (lf 107212853051420) (lf 85771571798148) (lf 85771571798148)) (node (lf 132504104607919) (lf 1144037464077221984) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070875) (lf 8707863086577828479002) (lf 14967070875) (lf 14967070875)) (lf 2056315)) (node (node (lf 31338296188937) (lf 1144021520621748288) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953542837) (lf 8191147077034557440008) (lf 12953542837) (lf 12953542837)) (node (lf 140752589668512) (lf 140750776959046) (lf 140752589668512) (lf 140752589668512)) (lf 70926620958785)) (node (node (lf 34636831121435) (lf 16107307052) (lf 34636831121435) (lf 34636831121435)) (node (lf 1630403) (lf 8191345237617185357836) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848227366) (lf 9298167911833444024360) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8043744303020015894674) (lf 7231844334202947633172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011731804336)) (node (node (lf 10134659219) (lf 1116999920575774750) (lf 10134659219) (lf 10134659219)) (node (lf 1515701) (lf 1080989269927690336) (lf 1515701) (lf 1515701)) (node (lf 123709890928845) (lf 127554087092256) (lf 123709890928845) (lf 123709890928845)) (lf 2072701)) (node (node (lf 828750302635262088) (lf 1117010368419266646) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362592315) (lf 9445732839631948070920) (lf 4362592315) (lf 4362592315)) (node (lf 15638241507) (lf 140753327095916) (lf 15638241507) (lf 15638241507)) (lf 141303956250849)) (node (node (lf 999903581619609750) (lf 1144019868133081152) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12027736550504854511682) (lf 129752305074196) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8255299691) (lf 3440955))) (node (node (node (lf 11208302727) (lf 13423370251) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1135043453861691436) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330671253) (lf 9445615752638705991700) (lf 121510330671253) (lf 121510330671253)) (lf 8121131093)) (node (node (lf 83418980840616371656237060) (lf 878300895061114926) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543157) (lf 9445363544462503018504) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 8117459201921619902512) (lf 140202833862875) (lf 140202833862875)) (lf 17249050861)) (node (node (lf 51129505521691) (lf 136355549569144) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325179) (lf 7305577262904345001996) (lf 17114325179) (lf 17114325179)) (lf 61029942616135) (lf 3211529)) (node (node (lf 88521357598865) (lf 1117015862554853472) (lf 88521357598865) (lf 88521357598865)) (node (lf 1044945627757707400) (lf 127554087092256) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1639370194860933164) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 16107307075) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458762415) (lf 1135017070146060352) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 9445732846229017837588) (lf 122609976533143) (lf 122609976533143)) (lf 16443547829)) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7231790284410349322248) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 130855037943876) (lf 53332690051105) (lf 53332690051105)) (lf 140203773386943)) (node (node (lf 10537361549) (lf 131951865495580) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 7305703363693911605260) (lf 12953526449) (lf 12953526449)) (lf 1071983720075411622) (lf 3195163)) (node (node (lf 7084274890716363292816) (lf 8264898035527627112476) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1925339) (lf 130855037943876) (lf 1925339) (lf 1925339)) (lf 69826438324271) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 9371954882630858309662) (lf 11745435815) (lf 11745435815)) (node (lf 22549364814) (lf 130857453863016) (lf 22549364814) (lf 22549364814)) (lf 132507192107185)) (node (node (lf 112160656171140) (lf 109964250284060) (lf 112160656171140) (lf 112160656171140)) (node (lf 132503030800529) (lf 1144039663100477540) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810525) (lf 7305703374689027883040) (lf 1810525) (lf 1810525)) (lf 8389615675)) (node (node (lf 88520954929301) (lf 125357748936804) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980074677) (lf 8191237149027105013768) (lf 16980074677) (lf 16980074677)) (node (lf 15504023779) (lf 8560289158177139441734) (lf 15504023779) (lf 15504023779)) (lf 141304359002305)) (node (node (lf 10551960982613844549654) (lf 1008901983707070510) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1459221260487139394) (lf 8560289126291302236172) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 136904835899561) (lf 3424565))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 131953072652332) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 8707583860102396117012) (lf 64327672045637) (lf 64327672045637)) (lf 1007715)) (node (node (lf 14161207443) (lf 878307491728326696) (lf 14161207443) (lf 14161207443)) (node (lf 16443154581) (lf 9298276029010826690656) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811344076) (lf 8560280130087163756576) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68727329366109)) (node (node (lf 85232590957988797898440714) (lf 131956428505099) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228341807) (lf 84671790792716) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 9445777921807710224476) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506747171700960)) (node (node (lf 35736342749213) (lf 126457260146790) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023044231) (lf 107762474844186) (lf 127008023044231) (lf 127008023044231)) (lf 1941739) (lf 3408193))) (node (node (node (lf 1122313) (lf 107213659177000) (lf 1122313) (lf 1122313)) (node (lf 15704998062) (lf 1117002670428586030) (lf 15704998062) (lf 15704998062)) (node (lf 990909030104334484) (lf 9445624759837960749076) (lf 990909030104334484) (lf 990909030104334484)) (lf 8389566517)) (node (node (lf 117108525703317) (lf 1026927929101942830) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 96766150443016) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 140749300564016) (lf 140202833862815) (lf 140202833862815)) (lf 16980484317)) (node (node (lf 18143888187405) (lf 1144050657881211000) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 9445399575458545303564) (lf 1581121) (lf 1581121)) (lf 131407277777123) (lf 3195149)) (node (node (lf 123705863954577) (lf 1117018061578109028) (lf 123705863954577) (lf 123705863954577)) (node (lf 876623) (lf 107763951239216) (lf 876623) (lf 876623)) (lf 139104127639781) (lf 3211601))) (node (node (node (lf 6198790635083801870468) (lf 139651064135806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1450033) (lf 9298167925027583557696) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 8117288053041151606810) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693423836756607080)) (node (node (lf 10671562903) (lf 131954483085370) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 8559955857719852957704) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 8707854102468317904964) (lf 8657838173) (lf 8657838173)) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 109961767157790) (lf 10805813397) (lf 10805813397)) (node (lf 17248559281) (lf 8117450174931155845132) (lf 17248559281) (lf 17248559281)) (lf 66527500754985) (lf 3408159)) (node (node (lf 8265006124671624741008) (lf 1080959578549895196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758931085) (lf 127556637229126) (lf 13758931085) (lf 13758931085)) (lf 13503584176538181550126) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 15369314437) (lf 8412724189696705167388) (lf 15369314437) (lf 15369314437)) (node (lf 1695823) (lf 1818718) (lf 1695823) (lf 1695823)) (lf 140203907735727)) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369121227842879528) (lf 9298276011418640646208) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376087579) (lf 7305793443383040573466) (lf 6376087579) (lf 6376087579)) (lf 141303956283625)) (node (node (lf 10671546503) (lf 963877535526600768) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 84671522357256) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490653) (lf 8707908145663846449220) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 10537312397) (lf 1144001176435408926) (lf 10537312397) (lf 10537312397)) (node (lf 9445602264933327044768) (lf 8560181039900245147660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835916005) (lf 3375401))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 1008916278968844328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839167571) (lf 7231817312605183361044) (lf 5839167571) (lf 5839167571)) (lf 132507057856689)) (node (node (lf 87970662154376) (lf 1135014318951071772) (lf 87970662154376) (lf 87970662154376)) (node (lf 1080969475564880016) (lf 138554572865660) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 68725987057693) (lf 8117450185926272122912) (lf 68725987057693) (lf 68725987057693)) (lf 16980598971)) (node (node (lf 101715094446217) (lf 139651400097918) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980025501) (lf 129751499767816) (lf 16980025501) (lf 16980025501)) (node (lf 57731139264581) (lf 129757136912476) (lf 57731139264581) (lf 57731139264581)) (lf 141304358904001)) (node (node (lf 122608365609119) (lf 1008908580776837178) (lf 122608365609119) (lf 122608365609119)) (node (lf 125908377215173) (lf 96766955749396) (lf 125908377215173) (lf 125908377215173)) (lf 9150666052579048063144) (lf 3408183))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 11879653513) (lf 123158724870188) (lf 11879653513) (lf 11879653513)) (node (lf 12544308438262509879316) (lf 8117360107336654782484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056419)) (node (node (lf 29139004497941) (lf 1135014319756378152) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515687) (lf 1144052859924365436) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 8781695102167609573408) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768221)) (node (node (lf 981871590655615122) (lf 1144037463741677664) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341855) (lf 127552744914956) (lf 8523341855) (lf 8523341855)) (lf 15638241477) (lf 9482761497348356702400)) (node (node (lf 53330676293661) (lf 1008922874427998292) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 129752707727386) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056427) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 107215269789760) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 1080987067951611956) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 130851816718356) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 6641530511650192507012) (lf 878307492533633076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 127552476479496) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 8191246189211708604484) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14093889002893577404478)) (node (node (lf 10478164982626875817996) (lf 85771571003420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705503264) (lf 8117261023746805940236) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 131407143526599) (lf 3195157)) (node (node (lf 106113677893777) (lf 139654084034686) (lf 106113677893777) (lf 106113677893777)) (node (lf 1794253) (lf 130853695766576) (lf 1794253) (lf 1794253)) (lf 9298240007368016167116) (lf 3391829)))) (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 15302197380) (lf 9371954881531346681884) (lf 15302197380) (lf 15302197380)) (node (lf 7449731143) (lf 2097280) (lf 7449731143) (lf 7449731143)) (lf 9372026984762366017710)) (node (node (lf 1206980094170578948) (lf 1116999920173121560) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318524493969) (lf 131956429357152) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832853147) (lf 8560181047596826542106) (lf 14832853147) (lf 14832853147)) (lf 140754200461496)) (node (node (lf 1253401) (lf 131954483134528) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 7231844327605877866504) (lf 16845856923) (lf 16845856923)) (node (lf 140752589668572) (lf 127556637229126) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590881)) (node (node (lf 8117288054694580748428) (lf 13422952492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 129751768203276) (lf 680003) (lf 680003)) (lf 132506789404841) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 1117002670025932840) (lf 57728186064937) (lf 57728186064937)) (node (lf 14698602707) (lf 8559982885914686996500) (lf 14698602707) (lf 14698602707)) (lf 9445818464107210014896)) (node (node (lf 792721505079361672) (lf 1008913529518686238) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169332575764533) (lf 1080987070099095636) (lf 169332575764533) (lf 169332575764533)) (node (lf 12839492374438441861148) (lf 9445624766435030515744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846250171)) (node (node (lf 828750302635278484) (lf 1117009268907638868) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138551351525532) (lf 8781641045777941495816) (lf 138551351525532) (lf 138551351525532)) (node (lf 13134604255219359170628) (lf 140752387571806) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304224751809)) (node (node (lf 999887088878043286) (lf 131954281414720) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670170696942895236) (lf 120956211920916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (node (lf 15637749897) (lf 131956428505132) (lf 15637749897) (lf 15637749897)) (node (lf 121510330785941) (lf 8560172037099036901396) (lf 121510330785941) (lf 121510330785941)) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 116561319460908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 8117197971152999383048) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 8191237171017337569328) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085)) (node (node (lf 1286173) (lf 131956831969382) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 5682263784414951669772) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3514795)) (node (node (lf 10625756967207516209176) (lf 1026938372449140822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 128106595131529) (lf 1310752) (lf 128106595131529) (lf 128106595131529)) (lf 68726792478765) (lf 3342661))) (node (node (node (lf 84122371432581) (lf 125357412974692) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819243183) (lf 1008916280579457088) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 8707854076080038838292) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 7822230220957683957892) (lf 131954483036212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526441) (lf 5682263782215928414216) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 122058944790596) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 86322065875085) (lf 954848892573876252) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559295) (lf 8117288045344570212364) (lf 17248559295) (lf 17248559295)) (lf 1071984270166999206) (lf 3490073)) (node (node (lf 123705863905425) (lf 131951596240920) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925327) (lf 122058944790596) (lf 1925327) (lf 1925327)) (lf 1135037413930598604) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 131954818400286) (lf 3154452519) (lf 3154452519)) (node (lf 16040845519) (lf 140752253354076) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710)) (node (node (lf 918820095555379332) (lf 878300893853155356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030849681) (lf 1035953272043389028) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569883) (lf 9445732849527552720922) (lf 14698569883) (lf 14698569883)) (lf 8523849851)) (node (node (lf 10330428900450345598996) (lf 116561655914580) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953542813) (lf 7305793433487435923464) (lf 12953542813) (lf 12953542813)) (node (lf 140752589652128) (lf 8191345269503022563398) (lf 140752589652128) (lf 140752589652128)) (lf 141304359002361)) (node (node (lf 52229017165851) (lf 136349106503724) (lf 52229017165851) (lf 52229017165851)) (node (lf 1728707) (lf 8560280119092047478796) (lf 1728707) (lf 1728707)) (lf 132506789388489) (lf 3309873))) (node (node (node (lf 1122437) (lf 3473785) (lf 1122437) (lf 1122437)) (node (lf 10920940896786378440712) (lf 1080990365681238056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1744981) (lf 87970862596116) (lf 1744981) (lf 1744981)) (lf 1153054011597586608)) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 12416622741) (lf 1117024664016584800) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218709) (lf 129753110380576) (lf 139103322218709) (lf 139103322218709)) (lf 70926889607277)) (node (node (lf 32437673631771) (lf 1135024766928781398) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592303) (lf 8781695088973470040072) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 8560289170271767347292) (lf 130307497681093) (lf 130307497681093)) (lf 141303956250817)) (node (node (lf 999903581552459926) (lf 116561655496788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664488512300269574) (lf 130851816718356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040960235) (lf 3506491))) (node (node (node (lf 13355786375) (lf 107212585435160) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 1144050653250650156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134705007206549) (lf 108861583835156) (lf 134705007206549) (lf 134705007206549)) (lf 8121131061)) (node (node (lf 99516071190675) (lf 878307492130979886) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 81372987424776) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 8191246178216592326704) (lf 140202833862871) (lf 140202833862871)) (lf 17249050845)) (node (node (lf 15944730714125) (lf 138554572824700) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 81373255860236) (lf 12819226783) (lf 12819226783)) (lf 57731273252903) (lf 3227913)) (node (node (lf 106113677910169) (lf 1135030261064368224) (lf 106113677910169) (lf 106113677910169)) (node (lf 127556839325832) (lf 129753110380576) (lf 127556839325832) (lf 127556839325832)) (lf 1639378441399517228) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 16107724944) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 1144024269400817728) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809414) (lf 8707908119275567382548) (lf 122060220809414) (lf 122060220809414)) (lf 16443416757)) (node (node (lf 5838675991) (lf 109964250529850) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 81372987424776) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 140750642741316) (lf 8657838175) (lf 8657838175)) (lf 1153061709118554334)) (node (node (lf 121506572230797) (lf 1116978479159509020) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 96766418878476) (lf 12953526433) (lf 12953526433)) (lf 1908841) (lf 3277083)) (node (node (lf 8264866511433774596240) (lf 1080956280014962716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1053962173398220994) (lf 140750642741316) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 69826438291503) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 131952669982760) (lf 15503532199) (lf 15503532199)) (node (lf 2752590) (lf 130857722298476) (lf 2752590) (lf 2752590)) (lf 141303419363561)) (node (node (lf 88520417976457) (lf 954870333855924252) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607889) (lf 131956832010342) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725718605909) (lf 96767761055776) (lf 68725718605909) (lf 68725718605909)) (lf 8523833403)) (node (node (lf 84122774184073) (lf 126457260564582) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980074653) (lf 108860778528776) (lf 16980074653) (lf 16980074653)) (node (lf 15772459235) (lf 9445732873716808532038) (lf 15772459235) (lf 15772459235)) (lf 141304358969585)) (node (node (lf 88521357615255) (lf 131953073455150) (lf 88521357615255) (lf 88521357615255)) (node (lf 1459212463387459588) (lf 9445732841830971326476) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 136905372803273) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 131954280759340) (lf 15637749927) (lf 15637749927)) (node (lf 51132995510293) (lf 9445453623052120358932) (lf 51132995510293) (lf 51132995510293)) (lf 1666398940121808978)) (node (node (lf 14161240211) (lf 109964250382376) (lf 14161240211) (lf 14161240211)) (node (lf 516153) (lf 9372063005305799114848) (lf 516153) (lf 516153)) (node (lf 8265136760400524181660) (lf 8707854082677108604960) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14020102025499227619436)) (node (node (lf 85232590957989897410068490) (lf 131956428505155) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 9445795936206219739228) (lf 130307766132933) (lf 130307766132933)) (lf 9482770506747171700928)) (node (node (lf 35736342749209) (lf 16107765904) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486466157489772093634) (lf 108861986488346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3440961))) (node (node (node (lf 1188963496369373188) (lf 13087408172) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1917114) (lf 1144024268192858158) (lf 1917114) (lf 1917114)) (node (lf 1098999269653364884) (lf 120956211920916) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852564565)) (node (node (lf 99516071190661) (lf 1035935128356700206) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705081) (lf 107761266884616) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 8191345257408394657840) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131228)) (node (node (lf 51129505521685) (lf 1144052856904466556) (lf 51129505521685) (lf 51129505521685)) (node (lf 70922862469153) (lf 5903651734897633214476) (lf 70922862469153) (lf 70922862469153)) (lf 128108608643271) (lf 3244301)) (node (node (lf 123708011454623) (lf 1135032460087623780) (lf 123708011454623) (lf 123708011454623)) (node (lf 647179) (lf 108863462883376) (lf 647179) (lf 647179)) (lf 139104396091621) (lf 3244369))) (node (node (node (lf 7379382255801213173892) (lf 878287699444989976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189365801) (lf 9371954901322555981888) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 8560009910810986151962) (lf 1794139) (lf 1794139)) (lf 13872528070710125199416)) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 172631513350203) (lf 8707529810309797806088) (lf 172631513350203) (lf 172631513350203)) (node (lf 6510321697) (lf 8781641078763290329156) (lf 6510321697) (lf 6510321697)) (lf 1148555359906676926)) (node (node (lf 121506840682645) (lf 963857191340261406) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559265) (lf 8560172032700990390284) (lf 17248559265) (lf 17248559265)) (lf 66527500738601) (lf 3490079)) (node (node (lf 8265006124671490523280) (lf 1080969474154692636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906611405) (lf 129755660517446) (lf 15906611405) (lf 15906611405)) (lf 140203907735787) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 15369412741) (lf 1080987066340999196) (lf 15369412741) (lf 15369412741)) (node (lf 647239) (lf 1900648) (lf 647239) (lf 647239)) (lf 132507191861423)) (node (node (lf 106507) (lf 1008913529116033048) (lf 106507) (lf 106507)) (node (lf 1369129474381430824) (lf 9372062987713613070400) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 8560172040397571784730) (lf 14967087323) (lf 14967087323)) (lf 141303956185273)) (node (node (lf 14429708439) (lf 1008913531800387648) (lf 14429708439) (lf 14429708439)) (node (lf 16845889723) (lf 8559982879317617229832) (lf 16845889723) (lf 16845889723)) (node (lf 123710025212065) (lf 9445777908613570691140) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808609)) (node (node (lf 121506572181645) (lf 109962438246440) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9445624755439914237964) (lf 1597507) (lf 1597507)) (lf 128108608659625) (lf 3408169))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1026930677478359080) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 7305604288900155785236) (lf 14430150867) (lf 14430150867)) (lf 141303419347121)) (node (node (lf 96766755176584) (lf 1144021518205829148) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497287824) (lf 139654084493438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725718556701) (lf 8191237162221244547104) (lf 68725718556701) (lf 68725718556701)) (lf 17114816747)) (node (node (lf 101715631349897) (lf 1008922877850550356) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565599989916) (lf 140746616209416) (lf 105565599989916) (lf 105565599989916)) (node (lf 59930430971973) (lf 130856648556636) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929)) (node (node (lf 122606218076311) (lf 1026922979286351930) (lf 122606218076311) (lf 122606218076311)) (node (lf 8412670172896167502018) (lf 107762072190996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8855486620552901755048) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 15637815465) (lf 139651399532588) (lf 15637815465) (lf 15637815465)) (node (lf 12544308434414017740820) (lf 7305793440084505690132) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056403)) (node (node (lf 46731190542357) (lf 107214463729708) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515671) (lf 76974940848136) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 7305793455477668479024) (lf 1826911) (lf 1826911)) (lf 17249050875)) (node (node (lf 981886983952629915) (lf 131956697751652) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575611) (lf 129751768203276) (lf 12953575611) (lf 12953575611)) (lf 134706081079493) (lf 3162371)) (node (node (lf 53330676293657) (lf 1026937272937513044) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147973) (lf 130852219371546) (lf 128106595147973) (lf 128106595147973)) (lf 1941613) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 13423370384) (lf 92918464454791) (lf 92918464454791)) (node (lf 61027123601455) (lf 1117024661063794740) (lf 61027123601455) (lf 61027123601455)) (node (lf 52232641470535) (lf 140747421515796) (lf 52232641470535) (lf 52232641470535)) (lf 16712114389)) (node (node (lf 7822122132367603810436) (lf 109964250480692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 129751499767816) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 8560181070686570725444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 14093889002893577273406)) (node (node (lf 88521223397525) (lf 810733704497758236) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806492703664302850080) (lf 9445426597056309575692) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 127008828350631) (lf 3277077)) (node (node (lf 123705863938193) (lf 1135043455203901560) (lf 123705863938193) (lf 123705863938193)) (node (lf 1925325) (lf 108864805060676) (lf 1925325) (lf 1925325)) (lf 1135039063399416036) (lf 3424597)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 125356406538372) (lf 1117024659453181980) (lf 125356406538372) (lf 125356406538372)) (node (lf 7449862223) (lf 127558113624156) (lf 7449862223) (lf 7449862223)) (lf 8855513644349823500462)) (node (node (lf 1206988890263601156) (lf 1135014318682636312) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132503030849705) (lf 1117015866312949856) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070931) (lf 120956614574106) (lf 14967070931) (lf 14967070931)) (lf 136905574121656)) (node (node (lf 18143619751945) (lf 1116999922857476160) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325083) (lf 8560009900915381501960) (lf 12819325083) (lf 12819325083)) (node (lf 123709958095008) (lf 129755660517446) (lf 123709958095008) (lf 123709958095008)) (lf 70926889590849)) (node (node (lf 1302559) (lf 116557896908844) (lf 1302559) (lf 1302559)) (node (lf 811075) (lf 130851279847436) (lf 811075) (lf 811075)) (lf 136904835915977) (lf 3440941))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 1144024267790204968) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 9445426601454356086804) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587504)) (node (node (lf 1204243) (lf 1026927928028200990) (lf 1204243) (lf 1204243)) (node (lf 1387172460663054356) (lf 1135039061720793172) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 12839492374438441811996) (lf 120957017227296) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 828746454143238280) (lf 1135023667417153620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138550948823196) (lf 9445723832432693313544) (lf 138550948823196) (lf 138550948823196)) (node (lf 130307766132963) (lf 140753058660456) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686305)) (node (node (lf 8191210140627843104918) (lf 1116998270368809024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 122055723565076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742819) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222793) (lf 131956831207468) (lf 101716705222793) (lf 101716705222793)) (node (lf 117112149942421) (lf 8707745989688981749780) (lf 117112149942421) (lf 117112149942421)) (lf 8389599349)) (node (node (lf 83418980732527781374738436) (lf 136352529055788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465954029718) (lf 8707493781512778776584) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364418591) (lf 8560172052492199690288) (lf 69825364418591) (lf 69825364418591)) (lf 17249050869)) (node (node (lf 18143888236565) (lf 1117019164512288870) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 5903624713299868942348) (lf 12819325103) (lf 12819325103)) (lf 9003074085041039229124) (lf 3547567)) (node (node (lf 88521357631633) (lf 1144031962760986710) (lf 88521357631633) (lf 88521357631633)) (node (lf 127556839325892) (lf 120957017227296) (lf 127556839325892) (lf 127556839325892)) (lf 68726792429613) (lf 3162439))) (node (node (node (lf 92919001325701) (lf 126456924602470) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040468655) (lf 131954818678848) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 9445723839029763080212) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813)) (node (node (lf 7822230220957885309060) (lf 1116999922052169780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 5903624711100845686792) (lf 12953526425) (lf 12953526425)) (node (lf 6510338141) (lf 127556503011396) (lf 6510338141) (lf 6510338141)) (lf 141304358756543)) (node (node (lf 10537361557) (lf 1008892088102420508) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 8191075021639542636556) (lf 106115691323553) (lf 106115691323553)) (lf 1044962122311188646) (lf 3522841)) (node (node (lf 123708011454617) (lf 131954818351128) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794243) (lf 127556503011396) (lf 1794243) (lf 1794243)) (lf 1135039063399366860) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 9150593953745941037086) (lf 6912548903) (lf 6912548903)) (node (lf 130856783569094) (lf 130856782774366) (lf 130856783569094) (lf 130856783569094)) (lf 132507192107241)) (node (node (lf 112159850864772) (lf 878304192388087836) (lf 112159850864772) (lf 112159850864772)) (node (lf 106114751733905) (lf 131956697792612) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846119067) (lf 8707908122574102265882) (lf 16846119067) (lf 16846119067)) (lf 8389615723)) (node (node (lf 10330428896601853558792) (lf 117661167542358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980123835) (lf 107761266884616) (lf 16980123835) (lf 16980123835)) (node (lf 6913040483) (lf 8560280150977884684358) (lf 6913040483) (lf 6913040483)) (lf 141304359002353)) (node (node (lf 10551816850933027127318) (lf 138548129792044) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1859779) (lf 8707854071681992327180) (lf 1859779) (lf 1859779)) (lf 132506789388457) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 9298275998224501112872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132995625029) (lf 8117288049742616723476) (lf 51132995625029) (lf 51132995625029)) (lf 1007733)) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 1482901) (lf 1135039062526099552) (lf 1482901) (lf 1482901)) (node (lf 123709890928797) (lf 140748226822176) (lf 123709890928797) (lf 123709890928797)) (lf 68727732019293)) (node (node (lf 85232590831888008332066826) (lf 1026943873429831776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 9445804897225986129928) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 9445732885811436437596) (lf 15906676963) (lf 15906676963)) (lf 141303956119745)) (node (node (lf 1318945) (lf 123158725263456) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 140747421515796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726115) (lf 3522875))) (node (node (node (lf 13355901063) (lf 107212853870620) (lf 13355901063) (lf 13355901063)) (node (lf 1523886) (lf 1144052852273938476) (lf 1523886) (lf 1523886)) (node (lf 134704470204565) (lf 8117459186528457113620) (lf 134704470204565) (lf 134704470204565)) (lf 8389566565)) (node (node (lf 117108257235091) (lf 109964250431534) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639541) (lf 84671522357256) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 8560181059691454447664) (lf 123710025162911) (lf 123710025162911)) (lf 16980549869)) (node (node (lf 51129237069845) (lf 139654084452478) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 8117234002149041668108) (lf 17114325167) (lf 17114325167)) (lf 13208364209916567371814) (lf 3326217)) (node (node (lf 123705863954585) (lf 1144037460319125600) (lf 123705863954585) (lf 123705863954585)) (node (lf 127556839309448) (lf 130852622024736) (lf 127556839309448) (lf 127556839309448)) (lf 1639378441399468076) (lf 3195211))) (node (node (node (lf 110512261177481) (lf 136352529252472) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583343) (lf 1080987068756918336) (lf 16040583343) (lf 16040583343)) (node (lf 122060220809366) (lf 7231844337501482516506) (lf 122060220809366) (lf 122060220809366)) (lf 9298276040562678857908)) (node (node (lf 5838725143) (lf 954870335869190202) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 8117233999950018412552) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 8191345268403510935620) (lf 6510338081) (lf 6510338081)) (lf 1153061709118554302)) (node (node (lf 14832345243) (lf 1134992877669023772) (lf 14832345243) (lf 14832345243)) (node (lf 17248559289) (lf 7305793435686459179020) (lf 17248559289) (lf 17248559289)) (lf 66527500755045) (lf 3490077)) (node (node (lf 8265006124671624773784) (lf 131951864676380) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14832738501) (lf 1622086) (lf 14832738501) (lf 14832738501)) (lf 13503516619794991923246) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 8265006128515753967656) (lf 11745419399) (lf 11745419399)) (node (lf 22549364814) (lf 140753327095916) (lf 22549364814) (lf 22549364814)) (lf 132507192074417)) (node (node (lf 97316510998665) (lf 1008913529384468508) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912512144) (lf 1117019164847833190) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 51133398294557) (lf 8117360113933724549152) (lf 51133398294557) (lf 51133398294557)) (lf 17114833147)) (node (node (lf 88520954929289) (lf 16107765955) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953493661) (lf 9445624753240890982408) (lf 12953493661) (lf 12953493661)) (node (lf 15772475619) (lf 9445777909713082318918) (lf 15772475619) (lf 15772475619)) (lf 141304358969569)) (node (node (lf 105014166282395) (lf 109963243552820) (lf 105014166282395) (lf 105014166282395)) (node (lf 1459221259480481796) (lf 9445777877827245113356) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136905372803241) (lf 3506485))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 1116998268757737516) (lf 97318121824393) (lf 97318121824393)) (node (lf 64327672045589) (lf 7231916391796985692180) (lf 64327672045589) (lf 64327672045589)) (lf 2056437)) (node (node (lf 945840594210685075) (lf 1026927928699289640) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 516119) (lf 9372081019704308629600) (lf 516119) (lf 516119)) (node (lf 9298167940976811344028) (lf 8781641058972081029152) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14020102025499227619420)) (node (node (lf 102815008792731) (lf 131956429316192) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 108861046964236) (lf 8523341883) (lf 8523341883)) (node (lf 15906709733) (lf 8781713150650979549278) (lf 15906709733) (lf 15906709733)) (lf 9482770506747171569856)) (node (node (lf 53328528793625) (lf 136352864796792) (lf 53328528793625) (lf 53328528793625)) (node (lf 7896134315035445444742) (lf 1261594) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3522881))) (node (node (node (lf 1188972292462395396) (lf 107214061830190) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15704998062) (lf 1080987067548958766) (lf 15704998062) (lf 15704998062)) (node (lf 1098995421161226388) (lf 122055723565076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7852564533)) (node (node (lf 117108257235077) (lf 131954482987054) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 108860778528776) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 8781650074967428808752) (lf 140202699579551) (lf 140202699579551)) (lf 2089087)) (node (node (lf 51129505521677) (lf 109961364504600) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806208975238511067168) (lf 7231817308207136849932) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 131407277777095) (lf 3260685)) (node (node (lf 88521223381137) (lf 131956831551590) (lf 88521223381137) (lf 88521223381137)) (node (lf 12175328519692063621130) (lf 1441840) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 132507057823949) (lf 3260753))) (node (node (node (lf 7379454313395251101828) (lf 878300893584719896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 1117024661869101120) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376104027) (lf 7231916395095520575514) (lf 6376104027) (lf 6376104027)) (lf 1693423836756607032)) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 14429659287) (lf 14429659287)) (node (lf 1414197357364863002) (lf 8781316786604770230280) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 70925010313249) (lf 9445723865418042146884) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 10805813389) (lf 1008893187614048286) (lf 10805813389) (lf 10805813389)) (node (lf 106115288670369) (lf 9445615748240659480588) (lf 106115288670369) (lf 106115288670369)) (lf 1621353597059760168) (lf 3178785)) (node (node (lf 159435763007523) (lf 131954818383900) (lf 159435763007523) (lf 159435763007523)) (node (lf 14832738445) (lf 130855172161606) (lf 14832738445) (lf 14832738445)) (lf 140203907735783) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 12080971908) (lf 9150593952646429409308) (lf 12080971908) (lf 12080971908)) (node (lf 778319) (lf 1933420) (lf 778319) (lf 778319)) (lf 140203773452463)) (node (node (lf 221195) (lf 1026927927625547800) (lf 221195) (lf 221195)) (node (lf 1369129474381414440) (lf 9372081002112122585152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853203) (lf 8707745992987516633114) (lf 14832853203) (lf 14832853203)) (lf 140754200461544)) (node (node (lf 14429642887) (lf 1026927930309902400) (lf 14429642887) (lf 14429642887)) (node (lf 1532059) (lf 9445426594857286320136) (lf 1532059) (lf 1532059)) (node (lf 141302345490593) (lf 120959567364166) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808577)) (node (node (lf 14832345237) (lf 1008898685172187176) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 120955675049996) (lf 565315) (lf 565315)) (lf 136905372803303) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3539315) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1035937876733116456) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 84672327663636) (lf 14698586323) (lf 14698586323)) (lf 141303419314353)) (node (node (lf 96767761850508) (lf 878307491057238046) (lf 96767761850508) (lf 96767761850508)) (node (lf 1080969475564830864) (lf 1144050658216755320) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12839492374438441861204) (lf 8560172043696106668064) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816731)) (node (node (lf 6789122479188201341064) (lf 1026937276360065108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551351525556) (lf 8191345235418162102280) (lf 138551351525556) (lf 138551351525556)) (node (lf 64328477483077) (lf 140752253354076) (lf 64328477483077) (lf 64328477483077)) (lf 141304224751857)) (node (node (lf 122608365592731) (lf 109964048859200) (lf 122608365592731) (lf 122608365592731)) (node (lf 7822338331541218279556) (lf 108861583835156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9150666052578913616040) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 131955623100460) (lf 12416524425) (lf 12416524425)) (node (lf 12544308438262509764628) (lf 107762072190996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1859795)) (node (node (lf 46732801155093) (lf 107215269134380) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 5460866824533992112136) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 107763951239216) (lf 69825498701911) (lf 69825498701911)) (lf 16980599021)) (node (node (lf 981886983818403986) (lf 1117018065000661092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575599) (lf 130851279847436) (lf 12953575599) (lf 12953575599)) (lf 16443613413) (lf 3252619)) (node (node (lf 10625756950164884652056) (lf 1135023663994601556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514274869385) (lf 107762877497376) (lf 110514274869385) (lf 110514274869385)) (lf 68726792478821) (lf 3260741))) (node (node (node (lf 92919001325703) (lf 116561319952468) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360147564766552102) (lf 1144024268998164538) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1540282755446358038) (lf 8191345242015231868948) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16712114357)) (node (node (lf 7822230220957885309074) (lf 954870335466537012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 130851011411976) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 9445624786226239815748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358985967)) (node (node (lf 10805813403) (lf 864776900026302492) (lf 10805813403) (lf 10805813403)) (node (lf 12953575601) (lf 7231844329804901122060) (lf 12953575601) (lf 12953575601)) (lf 131407143297191) (lf 3375385)) (node (node (lf 123708011454621) (lf 1144050654458658936) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695939) (lf 1605700) (lf 1695939) (lf 1695939)) (lf 1080994218402152652) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 15302295684) (lf 1135039057962696732) (lf 15302295684) (lf 15302295684)) (node (lf 14966972615) (lf 129757136912476) (lf 14966972615) (lf 14966972615)) (lf 9372026984762365821102)) (node (node (lf 1206988891270258698) (lf 878288799225069596) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751783057) (lf 1135030264822464608) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846151899) (lf 8707854079378573721626) (lf 16846151899) (lf 16846151899)) (lf 140754200363192)) (node (node (lf 31337759285257) (lf 1135014321366990912) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856923) (lf 96766150443016) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 130855172161606) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889394241)) (node (node (lf 18144022454295) (lf 123154966773804) (lf 18144022454295) (lf 18144022454295)) (node (lf 1614019) (lf 140746884644876) (lf 1614019) (lf 1614019)) (lf 136904835915945) (lf 3440943))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1080987067146305576) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 6493974571253223391252) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104)) (node (node (lf 1812111379) (lf 131954482855966) (lf 1812111379) (lf 1812111379)) (node (lf 169332575739924) (lf 1080987070233313366) (lf 169332575739924) (lf 169332575739924)) (node (lf 139103322218715) (lf 122056528871456) (lf 139103322218715) (lf 139103322218715)) (lf 9372081034554964132026)) (node (node (lf 828750302635278472) (lf 131955758227542) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551351476380) (lf 8781650052977196253192) (lf 138551351476380) (lf 138551351476380)) (node (lf 128108474425541) (lf 130857722298476) (lf 128108474425541) (lf 128108474425541)) (lf 141304224686273)) (node (node (lf 999903581619609754) (lf 1135012668878323776) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 127553281785876) (lf 1630279) (lf 1630279)) (lf 8255283307) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 136355548954668) (lf 128104984289417) (lf 128104984289417)) (node (lf 134705007206597) (lf 8781532965983954173972) (lf 134705007206597) (lf 134705007206597)) (lf 8121131109)) (node (node (lf 83418980840614172431630340) (lf 138551552344108) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 8781280757807751200776) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 108863462883376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653533)) (node (node (lf 18143888236557) (lf 1135033563021803622) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 7231790286609372577804) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 3383707)) (node (node (lf 123705863954589) (lf 131956428898400) (lf 123705863954589) (lf 123705863954589)) (node (lf 110514207752328) (lf 122056528871456) (lf 110514207752328) (lf 110514207752328)) (lf 1639378441399517284) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 16107307019) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221927) (lf 1117002671636545600) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 8560289130689348747284) (lf 118211661586583) (lf 118211661586583)) (lf 16443547861)) (node (node (lf 1237015) (lf 1135014320561684532) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 6493920521460625080328) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 129755526299716) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 121506572230805) (lf 1026906486611935260) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744801) (lf 8560009903114404757516) (lf 141300197744801) (lf 141300197744801)) (lf 1071984270166769830) (lf 3162395)) (node (node (lf 123708011454609) (lf 1080987066072563736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315)) (lf 1957999) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 9298167906335885885470) (lf 6912598055) (lf 6912598055)) (node (lf 22549364814) (lf 129757942218856) (lf 22549364814) (lf 22549364814)) (lf 141303419363565)) (node (node (lf 112160656195725) (lf 878307490923020316) (lf 112160656195725) (lf 112160656195725)) (node (lf 132504104607913) (lf 1117018065336205412) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 7231916398394055458848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615707)) (node (node (lf 10330428900450345598984) (lf 123158725681248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550840477) (lf 8117450172732132589576) (lf 12550840477) (lf 12550840477)) (node (lf 6913024035) (lf 9445723866517553774662) (lf 6913024035) (lf 6913024035)) (lf 141304359002337)) (node (node (lf 86441664369572614550798358) (lf 109962840899630) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 9445723834631716569100) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 11879653543) (lf 9372080988917983051816) (lf 11879653543) (lf 11879653543)) (node (lf 51132995624981) (lf 8560009907512451268628) (lf 51132995624981) (lf 51132995624981)) (lf 958547)) (node (node (lf 10403111059) (lf 878297596123529256) (lf 10403111059) (lf 10403111059)) (node (lf 2007221) (lf 1144046261780856928) (lf 2007221) (lf 2007221)) (node (lf 139103322218701) (lf 8191345248612301635616) (lf 139103322218701) (lf 139103322218701)) (lf 70926889492573)) (node (node (lf 85232590957989897477251082) (lf 1035951072684589152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523358271) (lf 81373255860236) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 8707908158857985982556) (lf 15369789637) (lf 15369789637)) (lf 141303419248833)) (node (node (lf 18144022470681) (lf 125357748519012) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023060679) (lf 87971265249306) (lf 127008023060679) (lf 127008023060679)) (lf 16846266603) (lf 3350935))) (node (node (node (lf 13356032135) (lf 107212988088350) (lf 13356032135) (lf 13356032135)) (node (lf 1917102) (lf 1008916279371497518) (lf 1917102) (lf 1917102)) (node (lf 1098999269653364932) (lf 8560181044298291658772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566549)) (node (node (lf 117108525670547) (lf 1008913530592428078) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 87970057289736) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 120958090969136) (lf 140202833862863) (lf 140202833862863)) (lf 16980549853)) (node (node (lf 51129237069837) (lf 1135043458626453624) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 8559955859918876213260) (lf 17114325151) (lf 17114325151)) (lf 13208337187768711561254) (lf 3178765)) (node (node (lf 106113677910161) (lf 131956697333860) (lf 106113677910161) (lf 106113677910161)) (node (lf 745551) (lf 140748226822176) (lf 745551) (lf 745551)) (lf 139104396091627) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 138551552508028) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 9150593972437638709312) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211594469526) (lf 87971265249306) (lf 118211594469526) (lf 118211594469526)) (lf 70926621024313)) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 8191020976244990836744) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329633) (lf 8560280149878373056580) (lf 70925010329633) (lf 70925010329633)) (lf 1153061709118423230)) (node (node (lf 88521223348365) (lf 1144000076923781148) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953460897) (lf 107761535320076) (lf 12953460897) (lf 12953460897)) (lf 57731273498665) (lf 3359007)) (node (node (lf 8265006124671624773776) (lf 8264925057125391384604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480325) (lf 120959567364166) (lf 15906480325) (lf 15906480325)) (lf 13503584176538449985582) (lf 3342685)))) (node (node (node (node (lf 106662426886276) (lf 3359091) (lf 106662426886276) (lf 106662426886276)) (node (lf 15503581351) (lf 9150449844055423057960) (lf 15503581351) (lf 15503581351)) (node (lf 2752608) (lf 140753461313646) (lf 2752608) (lf 2752608)) (lf 141303419363505)) (node (node (lf 97317584773261) (lf 131954482839580) (lf 97317584773261) (lf 97317584773261)) (node (lf 1080969475564880040) (lf 1144040762612105318) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057749) (lf 8191147090228696973344) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 88520954912905) (lf 136352865214584) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980123829) (lf 120955406614536) (lf 16980123829) (lf 16980123829)) (node (lf 1053968771944571074) (lf 122060555403356) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304358969537)) (node (node (lf 122606352326811) (lf 1008905282241953844) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940565910645915652) (lf 84672327663636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132506789159081) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 1135012667535654956) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262509879364) (lf 7305703368091958116372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007267)) (node (node (lf 1220629) (lf 131954482937896) (lf 1220629) (lf 1220629)) (node (lf 1396149973103722518) (lf 1135043461646352504) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9298167940976811278492) (lf 9445723845626832846880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14020102025499227553884)) (node (node (lf 102814874558611) (lf 1117015865977405536) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 1146892) (lf 4228243487) (lf 4228243487)) (lf 134705812644037) (lf 9482770506746634698944)) (node (node (lf 53330676293663) (lf 138551888052348) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486430125394151096454) (lf 120956614574106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958123) (lf 3547567))) (node (node (node (lf 1188972293469052934) (lf 107214464483380) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926672416781) (lf 1080969475765305396) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 127553281785876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852433461)) (node (node (lf 117110136316053) (lf 1116999921649516590) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 1114120) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 108864805060676) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 69826438225983)) (node (node (lf 51129237020685) (lf 1008889889079164952) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568816) (lf 7305604284502109274124) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 131407277777063) (lf 3293453)) (node (node (lf 106113677893785) (lf 136355549151352) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695949) (lf 120958090969136) (lf 1695949) (lf 1695949)) (lf 139104396091597) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622121) (lf 1135039060378615872) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 7305703371390492999706) (lf 6241869851) (lf 6241869851)) (lf 1693419988130267192)) (node (node (lf 10671546515) (lf 109964250579008) (lf 10671546515) (lf 10671546515)) (node (lf 172631513325594) (lf 6493947543058389352456) (lf 172631513325594) (lf 172631513325594)) (node (lf 8657838113) (lf 8560289157077627813956) (lf 8657838113) (lf 8657838113)) (lf 70927023841401)) (node (node (lf 121506840682637) (lf 1026907586123563038) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 108861046964236) (lf 141300197695649) (lf 141300197695649)) (lf 1621361843598311464) (lf 3326241)) (node (node (lf 12148088965) (lf 1144024266984898588) (lf 12148088965) (lf 12148088965)) (node (lf 15906480269) (lf 140750776959046) (lf 15906480269) (lf 15906480269)) (lf 132507192058031) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2e3a8875990761d62744c521146f0e3c02083a890332414488870512191fd63fa88190f8d28d621d8ba88f231a9c37b4287804608b40468791050d20560118814946328d45188705146d190e32185bd0ada184a743c9b113521c144d644fd89fa12aa410c4250c911e3e410863a8ef71ffc3bd4267857e1e3c1334747805614943a348138fe61f623b1c81310761f62030c83b0ec5017e030800100bd1f8e22784490fc51fb641887ec9d0b170c3be4e83872a007a3bec5c10c911dbe3b788390ef938a62428e288eff1edc3bf47e38b7a16ec324436f86de0b3434287428ed31da43f14e5f833e397a740c22d00b939fe00e83f29cfb0be412d4e7b8922051273cc6f109c939de374860e82f70fd40bd4e7580720262739c3950c9139c608f807a9cdf00540a34e6d8072081a3b0c7b70ec11fce41d87f29cd716fc1f94e69890a1392733c5bf04ad39961c783f90076150c1d44e6381662882730c02306fd397e24881429cbb05fc0494e5b804602321bfc3d906fd15f62be839c9cb3177c197481581161d5c3ac883910761dbc3a88135001601721edc81507b613e46054e578046017272ac0e5063a03a23b9c8190ee50f6e1ed8b3f07f22f9a722c4fb19410f6e7278e4507b62052729c03500fd1b1636286cd0c91394602983c7077d205660083f517cd187e1f283df0c36157430443db88120f6c1ec83d709d613ec40a86b10946187a713c0410415187e1f183df18122f2c60386e906f6139439f818d033e187c5de8bdd04be023c3ab88390ede04dc09a82f9015e2ea40bc8e26902b0f941f183df18121ba4272818d1796301c0cf8bbd02ae20542e9825f17ba38361368256902b204440a88390ff61dbc3af8e0c86ff3944046436f86de0dfc1664e519aba174a657cd1f09f632ba727c407180539362028e4b880e3422694c407081234a26c1c023045a360a724c55d078a0efa723c7430c061cf2722c3f717cd390e27c8cf28f271fec3c94e418dd21ce2703c02b1c0d38fe1ff80989c7b0e446a983bf0782103c00f842d08e90946128812300fd38ee01f83f508a20e9a6bdc3fb1af538e6042802902b2022a71bc07d00f60bc40954e35842a34fa719c4fb083d38c63fd881489cf01041d544e389ce0fa427145fb8c0217ec1f94e2f820211d26e6c3511b9938b617982529c570b1416081b29c53141425f4e27856a0ca2712c7c30fb1388e20c8e218ec21edc3f0475390521d4a70fc83b1025387617a8d709c3716747094e1986961c8c1c14e1781b204aa70ac13305f9211e42488469c270bcc3444e1185920e0a707ce0501193836045800502691f0e41d87c29c17357c3ab4e079c0e022a2d0c5a11b39382621284769c0f0e6c702c7610f6e1f2a701c7f910721f5a3dec7bd0f7e21123ccc8310f31380606382ac8f5b21243d64dff82ae308a6fec58b1bf7086c2b64df98f720d726fbc1af055937d61798dc69bab375415645998b321a226f9c6690bb61b6a6f0c2d51bc137c617986610b3a1a226f5c3550c191fa62ca820e8f3f19446ab867f1bd61fa23a6c74d0f3d37be34e86f298eb055463a4ded9bce04523d0c2bf0cfe1e846f5c849105508d616f82348f0f20743c34de98f7620be418882e9bcf1d2c41a4235846a379633f8787103a20ca6f1c2df0ca6378633f8ddf855606be3cb882c835706ac16481ae96b705545ad4ddd8e9a1ef26edc1531721203640e880c9bb3198c6e882c30d11375e33382e90d1137566e981128ed321043b4481f8ece044a3a7c74f103e18ea6e9c7970ed1374628c856c9b9f1ee43cbc8410f2d373635486f69b971d3c3d082be901321244044dc9843e17fc2b74dc78cc21a22610c15d18411dae0ab814f18691d2e3a5876a9b8b1aa43244dc38672370634c82fa9b7f202442487669b7b202442487829b7721243f44db98d3a1bd26dbc5b904ad36d607e812c8ecb20643b24a218916050a50fc0fd0263109423a412982620b140944a1d944228743828a1e9b670bcc332868c9b6329f455f8703158105ee0bd8451097536be0cf8dad8166050a6d5c7251b530d2c37b4da785e2094a407c177006e024a2bec7c90afa1d263a4880e9b4b0ffc6d1c03901291f1641487c49b430bbc3474d4f8076353a3c7c78f10621e921dfc391077d367e01d83f901293676179868e9b370bac17881f889b717ec1f9842b09b61a9c230c47505921bda22cc4590c8211826ccc63d0c8a115a6cbc0ff1aa5365610d856e9b270bcc3464d9181be11726c7c2f50d1d363617a868c9b17087c6c4c5190ad5361e33186869b0b041426e835708ea191437b4d83811a0a0c3c8c75910761e426c0c3870a4a009c1ce4747811a1d6c3a387c5073935fe3ae8d7d90321fd26bdc5b907e535e624686489aef0c0c0ce81409aeb12441f9408d810a02326b9c04900b935c6330868a9adf093c03e4d6d85da0e0a233c4670c761fac6b5c84110411f3641c87cc9ad30aac6b3c2bf0f2a21243d04d65821a071a6b1c24b00f935561ab869d1aa9358608e82cc9abf20e43b74d5d902a1fec3af4d5b893e195c35e47fd8ffe1ff26acc33105f5355e21184669aab136438b86f69aa7086c1664d518406007a6a7c3f90751353617681e9025d352e3038d49843e15c26a3c21b0ad5351616882aa9a8703f423a4d4185a20d7a69fc5150aa9) (q (ReplayFast.packedGroup 6 0x37843e8c7d110513dd60ae8f5b1ec51f3e27c84168edf16a435885e88ea301243a887cf00b601741da82dd0edd3dce3c3879a9e673ccc6d6478584621e142944f7187e2179a3c2c7f90f093dbe1f884ba9e1f37a41af4185806e061404c4455804a3c3a226c455089905ae248816b1b593db60ae808a9ed73d8420c4f698916051a6d7c1651b5d3d9e1c082a69ecb1e943eb4f6389f610627b0c7550fc135ce6b983b49ebf0124745c0231d153d7636784b89d3f152474f47d18fa21f6a7adce2101153d6640984ac9eaf38840464f5588fe0f727a9c029011935ce2bb8d729ea30e4428c801f07820efc2078dd89e9f140c25f4f4d8ac20b327a5c40f077d3d262d9860e9e8f02c41664f45878a39927a1c3ff01293d063aa805c9e7f0f9412b4f31891e3cc2781c3cb1e053cf61f7825a9e730b5433d40cd9e72033279dc4bf097619ac34f86489e73002c02d4f37815e3c6279ac6a906a21bd2799c34f028d3b7e0168ede8a6714cc2a286489e63170c1f94f2f82e60262796c3f91ce93cae01d83f91e53027404a4f27878e38ea792c3fb0bcd3c8e2d585d09e431d6471c4f1f890a35ea78ec42d08ed3b5e2788ed69e3705bc05981468f6b11b4218463b8f6a18ea78cc193090604d2745c1591d163c3a789c3f71e2537862058de08f531f9c3d4476f842a36f471a41c78ede071a091c12306d91eae3d587f09dd30e447744f17806601ec03f8243014d3c5602b82cc9e27152476c4f118056149477ccef901153c3e086805a9e1b095c12d8f0b84323c261a68276849b104412644ef89de129a783c3ff1ce938167028eb29e0b15841e04eeb8cce3baa781c3f70a7638ba780c0b3003d3bfe071867301c93bf6214845a9df7142425f4a4d8aa229321d8c40b0aa20ec277cce0507393bde2db85b50c913bc61fd8ef0819f02b410382a9019d3a6601a85491d313bd674686490b6e0fca779c52107393bc62f385eb0d9e18c2777cdd10c193bb6112805c81db0fdc07648418b66104430a88409dd70ba43454ee98b663a8a076c549146d039e076801501cd124e24986489dcf202c3fc85289d173a2c0454ee582be10ec4184ecf8b723b3a771c3ff005e026c04a4ecb806a3b2a365c6cb0c913b861fb83c70a9238ba76fc43b07353b76020854907591bee1a886a90df53b6e1ef83eb0bcd3b662d986190bcd0df62d986150bcd04e623f8138854b00cc30c80a104860a8415282a704de35841be4ed788fa12a26b0c1251ac13b5623881089da71d840454ed18f9a0ed2767c3f70c4614ec2f34ecd8dd2187a765c3c700a601ea764c0af02aa04d2763c2cd1d8b03fc081801e9d8715741dd4d75882635d2760ca1f07793afe01c80909d7b027c6cf4ebb86da01e23d7c7af0f713ae623f8136889b11343244eb78f6a213a75ac5370a961922759c43b073d3ac6374873e9d5f047411e4ea9807a3aa273cc03500a60f1c03e400f9abe11fc00781349cc3357c23f8139001f003c3d24e4988fe381e05781389bc315441da4d918066090c03c4d418046022a424c3f5007e11441d648418aba183241fc26905990df61be80788243097c72d411982320484166455988220ef2298c5310ab2147a41dc487091214dc324455f8abe088a126c55d077d08f611e824d059920e61fa8e2e9037014c1c8881a8afb0e1c2be44db8c02136a418c0851c0d1ede20287b69053101420d4747870e1d1a413c25f1cc120963298de084a300c41284823882639e23b5c1530ed520763398d9087370e1c1cd439f870e0e7a1ccc38707310e761c3839c8277021c09d4139810e04e209bc087026d0ec61c483b0876b0e241da48178aea2a8209ac08702690ece1c483b28fff0cc46a0408b810a022a047c085011d1efe2088e488f6b1efc3da47898f7e1e223b6c7bf0ed91e9e41887a68f0320c43c047e590621f921eec83b07b91fbe3ff87ee8fcf1ffc3f347758ffe1dd2402c81d10091e3e420878e9007210441f47f99082200a3d7c8410f5d07f642481fc8eef21243bb47d190521f423d2c8390f49004641c80108fab20e440b47d390721fe231dc8270c751ea6412863a8f4f208c31d43dd8faa0f723d2c7d307b90afe3d482be8f471e9c15f47818f4a0afa3a2c7a3057d07f63c081fc80231d140084e2f806a0ea26ecc42d1c5d1666179859889cf0e3c27345838b0637621e1c39107850eee1c883ba88630e4c21843a7871e0e9a6a2c65d1a890f061c883c0877b0e441de451f872a147a1d2c38f07490eb61c783ac87570e3c1d543a9871e0ea2752c38f1d4938ee1c78e3a9be31c9c6f84d4f871e353a756c43309753aae2b382229d530b3409082b301c53a9e122820a9d4b01041fa844f0a960eb2751c41107e53a362448e8c9d431484105481b8066007a3fdc3df07d212ea29fc7fb103514be297853f0c913a7e1fa838f07a60ea21bec37d06d93a7601e820a9d2f1a8c12d436d809e3a5a152c36d04e20a9274dc0331d33090c10547b7810a1eda74ac09b1d293a5e02882cc9cbb0ff472e45f78b5617da6decdbd04613a561fe817f005e024a041c02b01051ede01180828eab1edc3aa40838106106a510c1691441020e3ec875901150206040801301053a4e2df8e0c9d23012472b4d6b857e18ec6b587a29d1f09241664e8d890e19223d5c2bf0f7e1eaa3b8c83b0ee1) (ReplayFast.packedGroup 6 0x139a756d0191d5a3e7a418c3871061398e08680ca82df05bc73150c9878e38ba7edc0491fb50ed620283b49d5f122c0ba84c09aef059c6bb423d847a01ec757807c847b01440278d61047a0202248c19f0921431e180826b04a912462488167028543162dc830104b139c60188e70a03f16e480f8db6a18700cc12590c18a7a082a85fc2f50d1541be7b18e2120dd35be01a83cb1add42f62dc8ef093bb15444ee47739e821dcc79b50bb8c22133a85cc0d3003d12be25783f2a16f04041e14f258b723c927a0c4071e8142d623e84aa8e8f097c3a34e73872639ca75bc22d1d6e36020c2c3fd03093cde0a68f36a1670f5c20c50b18cca1a1a305c60d0c160d5c2de90af89b21bda6d7c4911b5d1f7625484071afa1f7276ec3f71db942b601a83c7074d42ae76f81129e8313d420c4eb79e821f2a258c40f082615a21d0c4b107421162308c33d0d360bec75b86e28c1718441f5860a835f42540d78f38828302cc0a050a98722015c00f50a7813e3692852c0fd0255428e37c8dcd06960caa3dec6930f7a3c3a850c6990d792e560a981551729402e264900aa13f173435d509d8c9e15ec84dc2df0cf50ab632c82aca1330b6c326869906c21ef63de86baa12f16746ce50958ca60aaa395c72b05de35c2804c6532011424e3308686a1231a6417e508f8e06423634986e4a1170d343074de98c9a37a2844c6d3097d3c8679087d8a10f18647c150858a423be2841c66705d21a32840d08118ee055c6565081829e0574646507fa0fe053c0a98c32a0ff309c0ac8c76a0fb2f2c0c98c02a0f71b642f4507982aa2d82434c869003d41de3328d8ca0eb087c13b50738dda068c2725071859211d2837c15d011d41b601982b1048e081a835c02f01364102186c30d1cf506260c48e74a0d301ec2cf8078a0cf1b5c3245065891a137a7cec16d1f39418e15a803d040d4186416867ea0bf1b4c81f505d897e12ec1f986d70d92112c739505b856209241034d6582b6359282cc359065d3d860248f611051415e1ec841aa0ab0f9412d4813902612aa829c3ef003d414677f845701c9413e3848a6ea09b004c105504b8066082a824c053077d411e28c85689ec33d8402e4e5788363d8472b504590523d8474850438eb23e9a0cdc0b70336050a820c17d012140fe0bc837b065d40f611c8206a077090c05082a6a07316e47d450378a8e14d432450359c463e9a819c4ed080e1072818c41b07b6107a7b8c3e31ee140be01a83aaa05b102476f8e250f9d40ae17380df025940a610a90278a2a155a6b9c0270fb21f5c3ed87c30f9a1d4c6b9839ca04b102420e50239b4a07947835021860e096273fc495061639fa80fc34d04b540767e28fcc86fb14f41ff837c826b11fc0a88134a037009c1cd501980560e6a80bc3cb1c5d40561fd83f10bae13021dac0490769404e12f808c9d5b052c756501184be0dfa807c53d0bc940362c08d8a9da703f471b47f789563b4c3fb4f5d892211ac05d8430946f1b442f24637890a140c7ae4447878a28da220c4470c6e1102513c2d3144d402e07a8d568dc31a4c370500985aa19f2782c0571e093c5602a8f14a00f0fe41d350058052022c801ce211051400603882f1024d3ffe07c84e09ffb07a403981289ed73dac02d4ffb88160eca7fccde504613fde01e820e8887108c22147dd8fba10627fac5bf1d470e447514d6b8a2a35aa761c4111d853fce1de840f0a213fc63fc882c9cff39fc0a34fef802608321d6c3f507593fb61fa803507593fae0c380e69fd3194433e4fe7896619ac36d4fe589b20d5c37c4fe38536029c2898fe187fa062404c4f4b88ee3d2c23a40dd85c203c43c040d581ba035400f4fdf9d6a01041d640fb83020caa07bc0fb01ee007a7eec36d003d3f6e013805a9fb300ac0464fd784e609d41664fd583021b4c25e4fd3830212f23b9c7730fb93f463ac8fcf8fb2106a7e6c52507393f2e30b8f829df300ac77c4fc98202007a7e3c03304193f16712841a9f8700b41cd4fa3883600b47d14f398ca63ce2422c74d10893f063d6883c9f7f00ac707839a9f7b0fc412d4fbb80aa0efa7dcc03d01c53d1e01e8f4701c93ede1b6807e9f6b28a454a857b15413ece2d584090f493ec612f85d29aff057c7d38d7f09513ebe7b187d90f863b7a261c47d080e0f7225ec4bd07c6130a081c10301f201ea7b6c02b1ed93ca60178f289d9311fc7644fad8b72096a3fac39b0fea12a27d5c3e51f530c1c12d4fa78052057c0454fa580920eca7d1ce2507353e860ab8f9f8056022a7cec0b31f370c1c0a34f2987fe3ca27ccc2150aee08ca2f6c207041616446eb45e58bca0f942f64f97843e15aa34fc69f0d420fca7cac1d103613e4e1a086e29f2315d469f4f8f8026083a126c3c900a609327c6c38f07ea0fca6c9c7410e7e19846c94f8b8d3a1c5c36d4f898ca619fa6dcc71506aa180c6dc4de78ca2044c6f3867c9e1f1c0c19b836088c318f432084d308c12a762fe86f8952f0cd41b04a939e1e19f2515c0f1144f031c0894a25952628ac513857514492a4e54b857b0af22a4a54bca9d0aee2a5a7c3c3351bd31c3416d867d1bd20d827c2c7db08353e0e2d985e89f031a7437b4f7f80260efa3a8c75b0eb21f143a8839c9efb121420983f29d4f01042a18ea69d3f010474f4f7b8812106a7bcc0491eef))) (q (ReplayFast.packedGroup 6 0x47167498c0894df1bfc53750cb869a432a8b5d1c915be09140428387238a18743d28ba918123dec2d5840906ee06043ec83dd053a431c3ac87c308f609a46a0916b059a054c0cd8bbca393091483151afa35e30228e2c37723893f367bd8c0887033f3405091c907020e5c121829d239609ac1348d60a39702841218d910102471e02983cca36307ec07c81f6a24f42a41664fcda3920e040158fcd0a12449c74991c70f961f143b087db0116437480e8f7b080e472c60a86d3051612148d851279f9a0e040158e93238e1f2c3e287610eaa1f6c8938f7b15cd449e2848d411ef6052c89391caa1bb3dec60c4fcda3923a4c7e687cb0f8a1d843ed91cf21ba3b947d0903317662f146d78c149f9b00ac7e68c0d1dbe0e748d58baea39f3dec60851c98c4e0e0481d91c8a39b067c8ca51c9a3922b7a75dcd611d754726749824523921e963d28c111dca418c5d947a5805602141c38f7b0b5610243ec87d70f4a1d643e18d410736127460051c99d2609148e450fb9ef6102487d51c9870200ac8e48d4123963dec3ec87c3238d472e369906301f62ecc183815317894726015875b0f8a471e8e3839a8ea300ac3a851c788663f52756c7590f863ab28e2c245054d13f635b84fca387122c0ba84bea29f0ad48a751c182a6022a8dfc02b2335033e00a80cea37b10247ab51bb8496082a85ac24b00660f2440d80d300fd13c627890b4a3730ad482f51b79d9a12e28dad1ab0739452e0b4914aa3670dec0b381f4a363060412b83e5097d12062d884810f49380e2048e02a35f102489751ad805640723a8c4050ea146ae290910ca353181c26f51a78b86095a8d2c2e30599468e2c5862ca343149486f4d3d880e34f28cfcea121d1467627f841e9ac700cc6b1519ba00602328ccc0b508ad465e28284851045461e8c38e48a32b3ea4183816707e205128c9c6030c0e168a8c8c2b301cd463e23b84e8a1f743ec2fb50ab89f2107a6dfce351b7e42aa8c6c3930852007a8c5cdd90785462635884bca30f16a473e4467887210d42335185856a060c073810b00be460e1129062a3030d2c37c517f804e40726dec7d91c65044671a8215022236f28bec567078545ee1ea83bea2e314848b851798a9e0efa30fc61f1ce945de37f8a80a2eb089c2aa5159807245628afc08722bd3d3e2428f4e8f53108c3d48442a2e714848b75171844a45be01c820aa2db1bbc357510b8072442a773c5210731155628a8ee70aa945ae12482b120b608240108ef2a2d30f544dd51678f1e202c71a51659d420e728b1c809105619fa8b0c2250415457e23f8fb2a2bb02dc00f515b89f6336a8acc1830121455e1238239059945560b68146a2a303e41664ed18fae00047684feb823602c40844f4d89ea32ba128c3c904a23d341df4f2f8066091c8a844f7856a3faa254c47f02a212a21adc3fd1e5d07261ad84f703913a3e043847f1ec63ecc3eb423b84763a3a8a9c30704a9454615982069cdf0c1c0b88fab1f7a39bc04c4ed782b63b5a8a7c0b302da3ee276bc43b1dad45360b9914b891605128a4c1831ce9451e79d83f2a28b0b9c1034f1b805e0252408c54d0ce2081a3eac7d5102131e62458f1a98431dac610815902be31e2610c76b184230a28a1c205003d4506104831f054d44fe00a820aa27b090415982089ddb010c776904ca2770ad40bc9136a2730e441e88864a26f0ddc197513587c60fc42f4501587f6179480a85eaa267109422b513189da13e45985127a24e07ea897c02b1eaf3d5c20d4cc189da13e46604cb99972057c61b512d879a01f277ac3fb1de943c61ef90f0a257102c7d25129809235ca893c10b044a017a6f0c0491bc1120e1209106826f120c0c98136a24b42cc255512381fe03e47dc512189ea13fc69a511f89163e7288ec0b302da00f415a80eaa23712542495119841e0c642f5511787da007a88ac39b1c4b389420f50e187f64382889c3e322230fc42f5510f8fb240ca886c03d22170ad41075109802e081a883c2b1041144161ef83eb0bd5440e08282cca2030c9c09e832ea1ff1b447c050fd87f61b640c08e28a1f71f543eb50e9805643a441450f9873a43de7129032a1eb03e409545f187b217c286ac10121a908f6050823c8f7b1c0c3de4f01807a3c02730c0871cc1003e043800ea14737bc851509f8caa427a84cc70d213143ce2028f629bcf0b846f34a2b85a628aa7c3c64d1f0d06be16a81aea0e7141c8394f9586a63e5276ac0551da93b961c38ee49d6700b4759509585aa425281ec0332079423e19b908ea083027c82050298aee40a27eac5091fa93e2616a8f889c9305547244e358aee38d20c4c3fd0311401e01d90069c13170428f45bb81fa3822298c5bb0a6116663318598a1e30fac2f449e98c92279e15b820e9363279c4d8870d13d143be874841aa0f70fec83d50ed814243ae1bb82a6a1d338941ce4e1d80fe38742d350e781f206c278fc40f07223c7a872c48b02d212fa871c34704ed43862dc86d90bd5088e1348222a1bf0e7486ece251ef5436e1fd86d921b316e42f44e038b5617d22f8c47d09da17c48198e03099d435e7ce83071f79433601e90cca1ab03f423790509f8b3f141cd4deb9bd61822869c36d00f5434628c85851a8d433e2428505097538160158e051f4d433615a90a9219704647dc50198a86) (q (ReplayFast.packedGroup 6 0xc2c8aa51a18d8a46828d7cf9d098146863a1873f0d0a1bb41665183886644728bbc3c521954506286873ea197150c865513782b62de2898d15f0fad44960c384c0a2433654823820aa21f1f6c3a98e90a1f70fa42604e91a3063a42876c4c3221d437636c8d80a19701041fa83a8a18b1f643ed87590f861d4c6a0901b018a3f6a7e6c3fb1f990e9629d83a489fb11fc0a884fca10b1adc8b5506785be08c282dc4091eae00047bb47638ec63c8a24dc49b073140865a98edf170d405619791010315360601587590f86022c1ce839b02963602134c26921e53fde2508c5a9f9b1b648e14f9d8d92419a790c4fb2241112e22580b501c928a65508a9b0af228a2788c43b1a453bce8d8812c9c4b090411b82cc9c4300ac7e8808a9b5b0e741cd8d818a4210cc80a424f849e3012661c40508312f3605d8146849f093c5828ee516663002596c3fb0bca44d45e684be849f093c5d4477d8916060418380fb028e1b2436b80bb0efa096a593d131164e13cc5964cbd8eda044a63dc3f1098130de3b48112979b052c8424165816605940714ad7891a13a23aec31901d51ca61e483bc8927047c0188081238e01e2192c26b2189093e19280bf011a124c394824f160a14f474e4493864a124c60246239c4a0e72249c08d0926093c046802b1df2022c290875d0eb235f43ec8c070c462b5c87685e5179a1ac4368912509f22f5a249c24f180e188c876849297a314841128e9c864b472419280bf011a1ca660b802b0b721ca477c808b0a421d645db87d91c663032394c14f02ba1ca2192d1c917a230dc15a808d02f244ec1bb8325182e1a8c7fb85db206e0a9c15180b5046e432a61bc2b5011a0224051817922760ddc19286a3182e1b6404480a3007a30347fb90370a4202d477c8fb901d6055c0e884271b5a2f025dbc6d9161b0fec2f544938b7241ec5868bcd1ee244d40ab852d0a721b1c2498bb69667188c86d4b0d979a055c7ce8bb6960b02346034add82ae2f0a56bc6231e49048e018807d024602024ebceeb0d16198c10647c98696183a372c26f15ad02de0b68dac811b02344eb8adc811b275c372808d048600cc0158525073a1f2471885730b8a0e5c74d8207056e153428d80b704ad2be625a84588dcb275c3728add811a00ac7498e9b0a420e7477c87c502b21f6c7bd8bb28dcb275c1bf8bd1011a0dfc5d08e9b1dca14845e686e51df12b5e13882cc93af02343a8c24320c509a67108f6c816f3c440a5852506fe2e8477281531d2609a41358bcd176e2f54183848b22d6051c35880b70656469419647299782303488f8bae8dcb431c0a58153176e454c183848b04d2051c00a80b720b60b32046c08d0dca0dfc01583870e523a4c292802b21be2b9a394c085161a3a4c59985ab0812106c3ec875907ba022c71c847b029e2be47ce8b048dcb023474987290ea200ac56b85251e22437c4eb814f0dca2f1256bce930e521d440158ad721ba09b6886826d0fb11d461bf802b1d26095c2d483e507e21d442928d811e22437c3e487c5029638c43ed85cf083e1ac425184eb097e32f23a8c02b19863dec8a987d918f61d643e18d41073a054c290910d186d1ca61bf802b0e523a4c3a88ad793ae2ebc79090dc93af00ac2928f1121be056463147519d2600ac88682b520c61484144839d1df21f140a5815d0fb60cbc8e78f7b233a1b4c60f47299d262f548d08bd08dcb3e741f890208c4f211c37242a18a4243a214ec7291dd50236044837f014602342b982450c4e0a8414e861d06ce095c2e182550dea0c4418a82090b2616444df89c1133a26f437f81ae84db1f0c779408d93ae023456e8245080a0dfc56b8085010643a40ac85211d3a2b4a046c08906fe028c31389d70ae60dfc13c802b04da46f404687590ea21f645e4919d17fd09b64eb808906fe028c1cb83cf04d9275e044837f0146275c313c3790c4d275e56f90fb01120dfc051898b21f602241bf80a304db09b4122837f13ae0a444d38bcb226e1f647e6513780561d643e18d41073a0704290895d1d3a04a287dd0fb01120dfc051826d235e275e122802b13ae14841ce87c50fb63f324ebc9d7228217344f050fb8c3a0a3414885930b12166c605808906fe028c826826306fe09ac1348c0921f63a1c288840f078611c424182cc9d0f1b7474387070e122742313c2450c4e0a9a7fcc2df1ff1105e27984169bf31e5c6fc47659bae0832068c7c70eca03421e0c05307810e0618c825a86ff0e0401591d10a4a0e743e287db06fe3a4c7bd8c1ea0af3c5423883c286ff0e041bf91d10a4a00ac1ce87c91c621f143ed83770b8a3a4c86390570c521ac435b91cf030203ec89b83091bae1bd46d8870d22ed474e11b8269053947461bf8c04a2d716ac2e75057a0ae173a3d2c47d094d0dfe1bf840923890dfe1bb91d3048a0dfc8b58381005602141c38e930f4a060420d87d90fbe1f0c29f839d073614842e4843304120f74775847b23a20a4c604829f0b46098c2a78e02a3a709148b580a1070200ac042838715d23a4c8318ae715a616ac204902d08362b843ec81810eb21f0c1ee808b073a11ec0a9852115aa44fc7cd51d184ae09541f2831909810dfe015808d0eb21f641c091bd1816302430e83771eae107c51d870f06fd45ae8b5824f006643b410590c70b2608f28e5ce931765) (ReplayFast.packedGroup 6 0x1f9422181591d3632720a0d23723c20c741888cbb0b4a053c0ac8349191e0504635483d80de048c4de831f00de04bc4c5923723c220f44df85cd13761cdc69d483d80de04bc4c581ed063a0c7c4df89690b9a1bfc2d2834b138104be037898b063a0c7c4e1812300de48dc8f0831d06220c7c4da8969137e04bc0e983490b4a17344ec89c5134a1c2c32686992142210c41e882f0f5a3bd47f445a5a46e47841888cbb234a056463580db245d04be18e8311025e17342d28fbd0289169604482b50b4904be4ec89a512fe1c2c32686991c2a3f04850412380de04bc09145a598d62e5464741239a9a048a097c06f025e08fe0f48122825f199c03782e721061a2c091812b06d61ccc38f807100c6445c2d241238cce0b9c841868b06f60dac095812f234a08fc091421d843a4692917c0d30439264e1738992a0a70b9c91d421da0a6087412a406f85ce01bc4c9c2b5025901be03b806f0415260e4ca89931386260c4c7521d85ce48ba829d05304b5445e15c80d301b60c4418f91a5222e414c3578e73243948de1739237247707b49175239994e05646255237863a0c7c1888fbd20aa12fa91ac2390415486e019904d00f901ae035820a9387270c90d52338876309a918d23102ae05545ac5231972e054c636522f856a04aa83ccb5320f22e1a888c3e107de17aa882d10512fa444427251e186223eb270ac33b1c29471e417867c8997132c1a1908c9133226400f50fb92ea25dc37f89729ff3165c841423385be084c1194a9584f63fe2508c70b0e022842512c5730ada2892501ca07140615ec4f84817902e2a527a6c3df21f527367a68cac938f00e48e349c38296270c4e349838e16349a4bec3df07c613924bdc97d139a260c263897a939b132426589cc9efb47847be517d80ae10448be522d8e16283a915cbf3049e2d225a1cb43049e2fb2833c3e107da12ea7fcc2131ff13796109906705be19446f24c7b87ca31ea4bec9d5139213344be52298a7a169a913d0a90ad548962608512902f205c54d5221a4422542911c2e7025548862bd88bea43f12942518924a43b088485c49c3894a128c4e1521b938e25b424f896a938f25d44e384a113a542e606d90b8a3f708648fd47af86661eba90cc15f0f6d481e23e84ed1afd47be8f792068ec71d8c7bd52179bd63e022f1c6871b0e19842f14d598c9e19f23d7c27d1ab21ebc1af46a58d4a1bca418c3fb090a1b3c31b84bf0866052c4184d7f887635fa90ac21904ed3f7e75a8fdf0c9219cc1074f5989f63d647b14f6f87ca3dba83ed07d177903fe6e68357035606c43c880ff028d09662dc8258a42703e48f9c4d90359479e0c191f29d6f009c75b4fb383063cb27b5c0270c4538862028e209e7306840d191568a6700fc29983a89e473ecc79142fb8f5a0bea6fbc0491ed51b062148427028d1afe109827b04610d9635f86350d810d8e19d8dc085770d9415d83629b63194c6fb8f389503479c6d891f71501481e02983c7006a3b2c03e8a1f21a20f028fcc035078e014c03f41c78326071a8f3c6dd23f129e63838a78a38300a48e0455f84e6157a7a6c1b51e99330627d8cc0a1330cc484c45b58a6a16d28f1c2ef23cd3cce0598f32867b197c8f142fb867a0bea8cbc625146d43360d191969fd7013c7f54f9581f23e5278ec105240d04060808f1ca0bb061c82e4fe382f2433271ecf151c7920560438814819b00940664f3b83de3f8a1f8c3f11e75484635283f2a41717f426f4d6f814235ba79bc09f2415071e79b84f5029a04340e3425180a60942760c7590fb2107a732c3c700a6092c2a18e53219240bc1ef8ec09ac7014c6b1453987963992296c52d0a7116d62b185b49b7b1d646de4efb8c4a1b3c89a8efaa41f0ff40bf8e74a41b02d475a520b82ee3afa7b5c4051ed548263048deb0f2112b60a584ac9f6316ac7d8500d8c8e18fc22d4fbb8bfe403223ac475077904c67dd8130a40f1354098449b8a4a16ac1c38e1f0f860f7424d916aa40b3bac07145f58aa216ac20585f4a4070c4c12d52019dca31828ffc60306aa1bd28fec0c7188d47e66d891f723f147ee1a98276a3ef1c1c8fb51f98dfe29fa8fbc70d158547d63808a7694f31bfc3828a789c57349c679843b18c912567158d9a86171254185475d8eba3aba77dc6cf1df547ce01b8e3ea3e305dc71f51ef881e47b602983bf21a201f2510c19f14413ac6011875923b532e62838eb08fc71f8c65c51eb8da23f2a8f4c1571a8131e60b88e748c6f0fec31b475d830e02cc3ae8c78a3cf1ccc2c886888e6b0bbc33187350d1547960f682ed2149478e1698e00a2cf14548b351e189e613b469349af8dfe26ba7becd2b09f2347a2dac5b50a3d35ce02484051ae6106a65cc38f07ea3df226bc4d719722dba26bc4d71726056463444d782b605745ab42fb8d360bea268c4d709a20fca8efc5491c4d4776019820b05ca455c1b6915ca3b7055c04551d9885a040405e51d78cca1a2a3e8c7d1076947560be8f06a3a3091429e82089f5f16cc1fd8f7c80db1f64414406780da019c00f47f589f600b47d7843b07ae1fd28e7c4051f5d471e82a8094a38708b47b051bd8152367a8aac0231ead3c8e3eb9024874b0fdc1e283a49e370fec7744ef585760bea6aec3ff1e3514e629c8ef4801b35747914009801200347d9430b8166)))) (q (q (ReplayFast.packedGroup 6 0x1c448048aa714e6194c16d8dde8aaf198c8f1440b85ae145410a865d05561e543cd8809100a1e1c71a85570a5208c451585ab08160a042fb87d50ba5328e24284be993f3f440474161a12205843ba87b298533c541e14b6398522aec5b1416382c22aec0b14a55a0f22aec52a41978266065a64ec2d3055930ee0998c3a90fb0324062887c991f41fc5bb4c8d818a316a63ac1e91ad931063cb9094987703c40cb4c398b260f3210fc609043e183a61ac3f70a92179a081c05300fa040c71e453387ee14ca618ce830ad930be35b84f9186129062d986150c1128f651e8a4090771b44617417b909205ec752883a986340445b94c2f856a40fa613cab3156a1c3453a4bd58a1242225e4c3f5215a112422790c900a60f1c01a84891ea219225cac40709e62dca5bcc25f1ead0eb66c390b107592dce711901296d70dec65c4b67a22612fa55ece8d228d14b62dc8d7b0a5a2eda55dc153177929ee55d8abd0e1a29ea5aec15302be323252acc5b02ae309a529c2c5058206c2528c5d90bc20fca51fc2c1058a073c09e81ac947b294451f86ff14792946383870314a1290652a8a410e1a294a3aec03f07ea11443ae452d890e0fa42964b5ba40602625a7c345068e09725a6c31704b52d2e5569110968f0b546d84aad8d8e1b5473944ef88fa1adc2774a3182e23cb23bdc2c70582094a17ec2570516418a032c065080635420cbc33b05fa065c3bd87b29457084c13f82308f8f0ccc6f444a78f8e1f146be87db2166129a3b7c7f307ba1dbc25547dd89da11f43ee4a2789da40d2506c053079201fa4f4c03523dd25de8b0904492e71c7c37a496f8d3238524b0c219141a094a310c0411d6a27a22e1c1071fd502b612f80ad1965100e83180b122ad0c262e1830904b502b60568549178e14f42dc802b0a4209e486f90e9073a3be43e287db0836100c2038757072618845e4881b17aa2f3c7d48a271f5e3082418c46b07851d5e7d68309206d188600e80bb085e02d46bd8c20846710ac81b40ada1c216e4044827904ae44347d6903918420be463b818b015a08241078021002e00cc31086d1062a20c42ef8db91be208cc04480ab0c62022c4bb896712e6181473587570e0e11ec6af8e07187520c60448279015625c2119c573011236e46f880ab12ca25dc4b3823312e5188610c85e5065e0bac353862104a502b6044825f21c2443481c818b143a31dc7d683090b72095c1a68c2104f20ac418c83112222179405680ab12de25d44b386550502258410c82530c4218542ce86f512e625dc16d87bc815b3eb417c80331062328c61880ad1c164702418cf9f0eae1d646af87d9015a30d420d83d71c0d02b609c80ad1fb9140e2818830944f3eb41848db7221a418c15a8521206e086477c80b51b4e052c7dc4a1d8b720fdc7d6854900824462506c2c104ed015e02b8567077d280607b812a93b70f2c86549d98496418a4e5c6c70c9127162d9850d0a26104c30b8e7693870cd425bcd6712c512be25b84ae934b1ec43cc90948e271c4c7c0499585b619440dd8a2b1ba6380215ec1c1018a1c346f482bd1bcd264e1778688931b0d2c3c849838ca2108c3c7497f86a63b1a4b4c35322a1258e32c82aa9017199485f433d867a374c51347f781e6045a083c1071f911efe07b8050837b03c40de8a26822b03cc08a4789884a3d2a352c6a51bde17a2322c409168d12ce25984568b7b01bc4b844bd88fa13b43fb42338e0e06ba10eca1d14621c0c386870f157500360068e5a829b193411986ff0f1220dc84d41418a2a202c3fc852a81b721e4383887481a71d7c1cf8e31086646242ea40d189ba0d5c08286f70c8a11e204bc7bf00260f1476183e50b7a0e9c1d484250a5d0146028899280d727444e986ff13a901a61b4805106220b9c09680db01a60872028d05300d60c7418f82e7243a07a41b4811f04020814028809700d225a204bc4bd040a0804338807d074611741c9842922850146035921d023e081410081e9012e05044b1805100f9025e18e921d023e01ac829837706f641ac18f80970a42042c1548cd718822dcc0af80d1198e3b742a186330299025e04b9053243a07a41bd906b063a0c4418f898313862e1c12f8fad1a4525a61b6807c92c70e8c22c4843993e13b464e439f8056383c1cf483d940a48b450647e58d5e39ca3b5c347051e0e0a353c34705220e0a11fc6510c9a2ab204bc23f01a6036c18880971dd516961a5871f070503460168eb3087603420a6ca01140a127c507412382462d9c89b8b4e80df30840378b6316aa05345b5436b8d4e35e217fcb5d16f205545a7423f80d63fe4173823f025501ae035902b00d6037c173812f025605061b48d60825f00cc91a4127824e31d4618412782a2056c611406b856a01aa04bc36b043901ae173806b025501be0378b5b169901be0ad8151169501ae037831d063e07b44e1806f00d648dc18e8311170e415404b402f805e0242091c12318920564651412382ba057c618406f83d2488a035c06f03d20b9c15a900100d6049a037c31f063a048c17f812f03da01bc8f08141056a25a40ae815f185e097c61c42ff932a258c252898c828307b491b83790a25048e09781ed024601bc91b831d06220c7c173898b107a25bc4ec89c5134a276c32686990282097c15a91e5024e1dac4e582ff0f62) (q (ReplayFast.packedGroup 6 0x25026ffc7050e16256a6f8c95712b21c0449f4ded8622096a61dc8ab113a23dc61d88849bd30e3c1c883ce9bcf038c647889e812b02640f180949a930e541c885ff1a91378647f8de10b2e27fa6eacdd51bc3164c2c88abc9bbf377c4ad87091281377e3878703128537564ff8597123934ee69d89570e2225026e9c59f11fd12ce33584b29b63256438189569afb020c69d870d0e063f944ac4d758106243c48686ff0e1624447f289049acf0fbc6afc31504b5356645f82eb1215353638589049a771c34387893e9a73222c386887e9a670fbc12b45698bfa15a2661c4d308e532ee0f7887299730fbc1f085e898df15dc45f4c6d8d3a39ca4b1c2d112c531a61f783e718cf1f5417586a70c252e265c48918985715e448f4c1f893e227260ec6031b6d2f5e1c7839100ea0f42469c91f12421bfc49147698ed2234a45cc8b911852ed600b85ec9733005c1054b898aea247a5aecdd7129f1664103494d92a2252c2bc88be918325344a748b991721c34460494d929a1c344844b4b87a22af647f891f0e1a248254fc95512a21c1c48549ff92a62544386890a8a3724f44a9870b12a106be4aa870312a5020e1c88d11035e32d454f8b8f07de0fb41f083e70106146c015826916962af482e843309d627fc1cd4b4b8a3609a46934083871e33cc134802b010a10141f683e1072a0e4c7e280830866052c0ac91af18d9174e17585d29693005c00d801d10d12ba61f0839507263e747574abd87da0f841ca83931a4e3e748924aa98636096a553cb4d040d2a7e1f08e7502962a7c1c7914903122fcc60987f517692a9618b8206953f06bc5eb4a9985022322533ce7d1c9115961f08017013106be0d785650722146c5ff809b15d2009c2028a619ec245c487745658aca2d22407c53d1695159604481af071e0e442b280a11d262ba49158bff1ef2307a2b2c51b072215947ec87590fb220a45ff456599b2097c60e835186120fbc12d8393206e0fbc1f08017223106be28d8351035e33641c7801700360e442b2824322590d462b981af19b2093c00b83511e862e3a1a8c3e1002e02541a8444f8ce611721a8c1af19b20e3c1a841af87c20e3c00b81af1cba203c22741af835e2e3a522c43b1f4506be0d78a2d871e0e441e78864835f0e44688872910ca005c516812500ee06bc4eb8874835f2194394851b145a01dc42c811d0ae646fc14081af10c601a442f4a2d802e006c83488728e53219437ac391071e0f322b2c38f227114be334854c889f1164227451b871e33ca227ce2b10cd0eae1c780170726007408f905086a333cc5828b8e861b03cc1708ded0cf905a61628e108207014c3944101823e040428281e103aa298453383e507c60f7c18691d906a213a2080c11f023a00d408183df081e38bc1d38a67020210a405e819f2296138c3548eb48207047c08e8035071e040c71783a714ce113c21484851f1a02f428d81691579040e1f28103034625f41a8c3511459040e1fb83e30032047c09280351ac208f40818a4503ba07440f484e10202476421683bf00ae158473d85650c5a1aa46e286f50a5e0eac83b866b0e8514be29786690e85291600c811d006a2912081c3e3024a25f426f81d102060402533c0351c5e0e9c3378efc94c3047401a801903d629168ab807c945b0d5412e49ff8f8a1f6c66147c181ce46640714761816a1d5a2f1c02721f102ee05d9036846714f42a489ff0465105e20384168bb331b42798c66897b2d746ff8c48894f087c6e88608846708cc36c803d0072008400a85490a7a14842538b89097a33b47028ef909ae055c2488c2a897b33dc5c98c691df2052c26b8e5f16b9129e35884a719ee34cc203839d0f8a1f6c20c86d109e634e2253c4bd16ae2dec5cc843b1d6613b425344bd8bb233fc25e8c4a8bb338141ce90f718dd12f60af84bc8adf2e9c258cde1176508ce29e85d90bc2176c11986d10bc508ce01e85490db2116410185db1452153c544856f188e33a40198039002e008400985350a9214f42ec85e10d622c545bb815f243212f466f8ceb09620fcc11983bc8adf00cc36c803d0072005c01085d90bc214841ce87cb0f8a1d843ed856f0f82316a515c48f206d1f065a98af323d23dec919903318c635d462e456f887600cc2908021073a1f143ed87cb0ec21f043e686d9007217642f08b87163e3dec1da8d411a4a341c0a58b5d0ade104473f903693ff00cc1ea46a1814a26ea2b7c01308220ef42158ee884671a84119451d8ada15bc28e86f10826183a297c6630a5e1a324b4c3c51d85237e0638c9c8fab0bac14b8e188c73173432a857b213a20cc4168805100614a431c909e8f5f198c2a6476991c21c3446f4081848e00cc8a280808d7f013c8ae468181fa03e4274463585da0d1c4b482cd01fa13a2222c0f1066a372a08ac423022a1da422245f78c9a1c2c33e45d3868e0a241c142ab8cb20aac7b986be85a70b4c06186591ba90d965228aa70ba629842fb88371bba20b4401882b0f5a29cc548871105b618d4554836513fe0c5c53383311b810d960e184a305760d9414085cd145a080454c4635864627fc0e1836106620c6453345f794e62a4438885f7145a291484e8a9905b619f434086350c9a15e45528aa9153e0c647dd8a670f5e296a2fbca7305b61c441008d591531174e5538a9114e6) (ReplayFast.packedGroup 6 0x116449542fb90fa239c0618882855324a406488ea82470e3c22c409582460bec154814b0d46194c1a8809506520c1c32e42fb969e0bec09146a386a2048c154814b002e0074075880b01c5194e1f683e1071e0e4c260866508b914ae4a9870f12790d4677581239e7a0aa40a5809506a2020c00b801d024612ec295887b0d460c647f380eb0e9914ae04180950246243448589110dfe243c351831911c6194c5a78df3121112ee4a18818824702540418395072637146e6852b024634ec4868d4d121d048e154814b07da0f841c78017003a0c6433580eb0976026417f8491024514ae1c983951b8a1aa4154814b06a20f841c78017003a229455383191fce1b5c075852a954f0fbc354809501062a9c4ff49478d522a9a15cc39507260ae46e248a587da00740a3862b028521ee6d8870d0e0e256a227c44f09811fe60f588628f5f19ac1c7839308ad1d365a782a902960f841c780170a560aa40a583ed003a3e6a32ec38f02960f8400b852b81320bfa21fc66d041d0aa6041809505521ebc452843f169a19745a78d3b096a44244ff8573072a0e442ca8dfd118214ac40387f90e9a20b443d88ed12c6255a43dc70d1f1223ba295c87b0e1a24b44a485150ca214aa43dc94712ae19545a5465d887e229404a835101060fbc1ca838f0cba153431e866913fe21ec6d88aa7a3fe095a43dc351071e020c21f865d072a153433488a50e1a31da32ecb4d0ad910fe4528083154e197421f9097035d19760418aa7012a0d441ca838f002e082c3318dd50a9910fe6818599114a020c1548aa7169a21ec38787af093223ac49e89450cba258c25a8cc30f3a24a449787e7084610fa4a7c017129e083a5a6c2a907de2d326afc93d0e2225424a1cd5f12861c1c49f4d5f8e221c244ac4aa7969e1eba463c38f0722166c1e648a5954e0aa44528017041602544838351071e33bc46388e30cba24244868d038b223672463c323121e17344634909920e0e5400b839111c6083484a8dfd0f3624244028575169714542954aa99dd60832452c2a9012a0fbc4498b4d121e020c1f78017040e166448689ff0dfe2294488489387de2aa23d7c2a911260fbc04a87af1552243a3d7c0830d62025400b87af13fe2d2c6e98de104152d2e0418351071e1ac404a89ff19de1adc48686ff122233dc2b489090af222e45a586328f5f0e3c1a88395154e16443d78aa7002e425c1054591802e16442ce820a954f0254485489385522a9c4494cc387260e446614aa787de005c55383ef002e340c2cc8b4d041d340e041870d0d62025465dc3ef13fe22946d8489387de224c55482a89127224c63bc08312ae1c1c4ad809513fe31261f788a496970e3c1c8824504862d2a452c257112b0fbc8ff86a904b5224e17d887a911f199422b487b86a20e541c7887b0cc615342c8895290f70e3c00b801d1dd623bc10682f323ae24b443d888d01d247f243dcd8f0b3a254a17dc35107de198474b86da855302541a88083112e31dc44788a105521c3c38488a3114a198434e86da85530aa4449888f1dd62282154c89d111e228463b8095112e0d441c780170726007415482d1197621ec0718c491146198422f86db1f16226c35188a50cbe380444a82fb0f293126154888f114231dc04a889706a2020c1ca838f07261ac438188a5065233bc6e286b70cca3124063889a9977223c45080171b1e42fc331889f0b3a0832447cc77012a225c1a880830e1a1c4438388a3113a22947c58d550cd619b4447889b1126265443d8513113a07ac42a4c77812a225c5748b4f872a0e4c7ce4ae981060fb41f0838f002e0e4c00e88a309821c34450880b1dd619943e4c0e308b9054e4a889550dfe254a04ac7c902a60fbc5748ded01292ba60f18872812b2ba400b801d01c60252574c1e910e502561f78d5f012a0fb400e8ae90286075c4394ae9913e0fb41f0838f05fe32ec25f47c987de095c0a98ae9051e21ca1a3c3470f912ba61f78ae9169e0e0a574c01705c60bb40a983ef07c22d6c1f7838f002e007412d8313060e379a4a6c133036e31da408c1e900fd054e0a987e987de005c12d83110fd2081a3b5c2e3040d02561f0801701290cf6078833c8c5713646e6456d802e083a0a9c1530ada0a461f7829104ad15a61ca83910ad115b61a8863302a721cc1f792030c56054c1a883ed07c20e3c00b801d01322ba42b6829b06e20a543b588111bae264c6e3866501d613040914811a44225123b5c395071e005c408456d8c56054c1f78d031c1e15b43b582568adb0e541c882c305d615b44a64e0f86a218ca681cdd705de371c666c32d068a0e0a5bdc08307de095c12d876b0c060c541778df095d32ba414d889e95d30d44319889e8c570ddc0f181d703d207bc1a8808316f62ba444f889d0c560fbc12b825b0c060c54452870111452ba61f08017013200741f68143071e2ba417fc4bd05fd2dee00b83ef003a37b40714ae987c20fb41f78d5f097d054e1a883ef07da0f841c7801707ce00746818ae906ee078c0eb81ef199a050c642809916f6097c448815302ae312c82e8cf695d30e3c1a88d031c0e0fbc1f0838f002e02645bd8ae91122097c6668e0b851e095a574c38f194e48e40a7815d190a33dc1858ae908a639ca703c3131e7937fe1c7801700360e4489691389be337c46ff89430dfe))) (q (q (ReplayFast.packedGroup 6 0x1bfc486811305f615a60f7887485f7020c37f82fb1e7a0d1400b844f87060bac10341138422025404180510dfe243436e81531be20fbc17181130d4e0c4412e42fb853621d2089c0830dfe06d40ed81ed03ce22c444588a101e2044c18888fa82271a4c1c98391032e131426684731261014604182110dba37c404a890f12ae0bec227892d00a222341708569036a076c0f388b3114603c4062811306221d9c47e87ad0d3638522b4c095121e0bec18e808304221b746f8844f07da0f84912405187da0f9c0f680510d021442227c211012a243c04186dd02a6113c14d8876889f1b740418211012a243c17d86730ad237c4171844f070515a61f783ed068a1f92229c38f07262072227c1ef10ed0cf60f7838285f7020c10886dd02a60e3c1c882fb1242167c1e642fb8106084436e8153071e0e4417d8c3911a50846775808304220cf40d780170e6a24742d0820c867b254c380893c842306bc17780170d4506be04a890b118e23fa04ac083012a1b74381887b035e231c490409586b2020c04a895b067a27fc4ab844f129208442b985750ad22302108c09512b6020c19e835912ae0b6c22789490c9e08448b18576842302544ad8083067a34ec1ac895705b6113c4a48abd198624cc3278fe511660cd407a87a1010627fc1ca83910422114c2b888b91182167c10b8631051a1da22bbc9ff0bde180c2fe87691182085c69f444f81060d6419e844f157914ae2c0856888a727fc10a8213118235243b4444f867a020c1ac89ff071e0e4461c433d812a0cf41ae8952867b025419e895285730e3c00b8393003a202c33291d705720ba43e4433d812a0cf41aac59b12410cf604a8dd71242168417dc017041906ee2cd90b0837316446eb409581061c3c0dc81bb012a377c29591ff0c7a386c17d4095837602540dc844f067a0d544638d491246330c8ff863d0d221aa485f8e1b1176244c48c8881122a23cc48d82d7042a195c0798423066235aa1aac33d01060e541c881af125225146618d4b0cae2474497894b0b42108c63785151dd623ac4b187950f361d3c40286b30a510cf60418359072a0e4c1c885990cc6160c85f835d035e24a445f88891296330c6e2865705ae085449788f901e60cc46e587951c0223ac6ea8dd6837702540dc808303760cf4227835508a606bc463892288a70fbc1f3839119863f9409186910aee114c2c1835d0c1915de1f386f5118e163430544538bde247445d8913123224542fe86570846459c48d43558b42248c091863d1c36247219ec0830e1e0d5217dc33d05f506ee0dc80830e1e06ec1aac52b212e0d5417dc2fb06ba24d21aac0830a560cf62cd891685f7148400b8764837706e41aa909703720d5417d835d118e06ec2b98587067a236445e82d705563bac474433d8caa173419e444f871e0e4c33282b915d2115a19ec8bb11aa246c13e82d7042614543c241bb86aa0bec0dc835d118e363c6eb90b10376248c45d88d511ca15a416b82ab0aee246a0ddc927115a221c47481bb06790d762cc8bb486ab06e404181af11ba22bc661892f01ea24742d088bf1dd60b5c10989c311d50bee0dc88c711910ae61c78393096a223a154c3950722246c6fe88ba8373020c38683591975066635491ff1a65037e06f85fd0c06230410b876881bf084404189ff072a0e442b888c1042e08543b488b906aa0a3413b409581061c341ac8017003a052c04a80bf06ba27fc69d887b01be038c4458eff01ca0ae40e088fb06620664458835709b22a741544199871e0e4c09981610932115a06fc14b01060d7469d887b114a02fc386839105a622c40dc844f066a037c2dd88ed05f624c416882ad11f603d43ca8dcd0eee13140cc444f837202fc0a58017003a03ac49582b9094a23ec198813302c10d760a58017003a0d744058eeb01d50d760a58017003a4812154c8c10552052c0418d3b10f622941ac89ff017e1c341ca83930932114c6e288fb06620bec06f888b05b207040b08133116235f478e860312621da407982170f021ec46e142fb817e052c00b801d11da038c16882ad0f2a1eb44b788b105a70d5c0ea92128553020c43d8d3b06b227fc386838f0726115c6cc867308c247fc47689310ed20b441568333042e1e546e580f51162048e1ab90ae812b020c1ac838f07220aa43298123012a0f3455e412381061c3409182d3089e23b2169c14b010634ec43d88a506b227fc3868395071e0e4c1c882d1055a1e541698d390b7624c422e863d23fe1da419982fb117237f417888c106ba085c6e542d381061c3469d887b071e0e4c0e0845d08c224c407982d2812b052c0418d3b10f62294386809507da0f84260892b094a15945aa806f101e31ac1bf8c4304be2332329ceeb02964162154c2a91dd6052c041870d06b234ec43d88a5089e194c49580c51a7234ec0a583e11cea01bc0f588748ca70e3c1c984b78ce6117a227c14b07da0f841c78393089d0aa60a580830e1a0d641f683e1072a0e3c1c98391055212fc260865313fe21ec47688a505a2030c69c85bb1262117431e91ff0ed20ccc17d88b91bfa0bc44608217096e0d7607780f50256075445842fb86660b44109827f12c61e543cb8dcb0f7203bc07a835d116206d41ab91f28553020c00b865d02460aa417d82f50d47425c4eb465d8e1a0e3c47680c906a3) (ReplayFast.packedGroup 6 0x11e20e9c2e10cf906de0db8728837b0d347d641bb8be63e4a0dcc21921c506de3f485950b3a15cc1ca83911bfa025437e887710da21d4435886310b6193416d85cd0a2a19ec7f88528812b0254049890e80a3024c028895a835f0e541c88213042a21746a5886c83330cc41af419783022f520b4c3ff0bd5058e015839c82c31c0426541538a86111a0a4c2ef0b4904ce14591fa80af104402b40938d62024a091c2c520ad045e39b8f3a82270f941f840ff87f63bea078c15b0fe903960128e6281c3103424040d180a642d2061c8770127020c07080c30a3637c4068809307de03945bd8f3504b5039604180e10186005c00d801d10ea1c2c43440c3818603440498051002e03940788f3d068a0c4422740f1853621e2072cc4901870344049805112aa030c4758311063a23e444f88a50aca0394444894d115e136407f40e587da0f8422982d3098222bc840813316c1030e072838f07220f3c061888901ca01cc43940c381e20b5407280c30f2e20b47c485730de9030e1c782ad11be02fc061892915f2227a078c0e112a1039648e80d1012601441f6839307ce00741c880e505d60a5c3ea816907060d241a288b50292463c83e40e581c2034404980e501e222ec295891f12360b7c61588650536386444a88c905c6235415588e481e30384469808281cb014449180f1002e006c068809301c20394176807f015203941ca8391058628941718875104a217a078c29101a10386068809300a20bbc07088c71246039670c829b10c9038606882ef012601441f7868b0c7a25541a585a51c1a25ca06fcdc51e7903460d7809501a2020c486870b120a024c28840dd8fce1e72068c09501062434385890501a2238c16a80511222024c26284d309b2240c45380f501be23c434c80dd01c2355c48084b50a25038604a890d18821faa06fc0f5012a243404189ff00a224441ca83930d52371479a91ff0bde17f43b488c1067e085c3d182bf101a1fbc7c88d57120e19bc48040dd812a229c48680d111c6225c4d28e1481a3014404a891101060e541c98eeb121a1934385890501be225c0708e731b8a1a4447880d11206039426284d9114e037470a80f5036e1ec443f87ed08a6355c48040e5812a014448880931dd6243432680830e16241406f88a501ca06ac45340e587260e540288095122203846e280931dd6243432680830e16241406f889707da0f840c680dd036e21fc22984c10a1d03461c9839500a2025448880e11b8a3bac486864d01061c2c48280df112e0e4426980d11a86229c06e81b710fd038604a80931dd6243432680830e16241406f83ed07c219cc91240df812a020c0288911071e0e4406f8901157a330c48180e10c7a19c40918907114e03d41e68095121a020c4ff8051122215cc2cf88b905be19fc3cf882b098a20242bb86f281c3243455e8cc3120627fc73986910dea15cc6f0859f0b12241c45c88c10a2a0b7c4c1906081bf0e3c1c980e1096a12da049c09507da0f8404980f101be24144858113022e12fc77580e4822f02540788093121606e404a809301e2037c482890b02260604072411385ea23fc2cd868e81cb238c4858017003a21fc072890101d2127c0638c5a81cb06ec47f40df812a03c406f80f1012a024c15c890107da0f8444b84c1094a1fe444b8901002e007443f80e5191903c61f78ded129e024e041811301e2045c049870b00a2054c5a44117853607bc28d40f18226020c049870b00a202541ca838f13fe2444482816310fe0b8407888f1022e35d40e7835709b2048c2f786030bfa187430c88a5036618f43b488c10a9a03bc19c8217120e1e8c4068f90822f025404980830e1624140b1887f02c203c602880951222020c4ff81b50d523cd431591ff0bfa229c3b48197118203c419f8217022d058e04180930e16025448280511222044c0da83ef03aa078406e8e0d1e69044e04180930e1606d40288095022627fc488890502c61aa46e68f350c5647fc26985fd114e1da448188c1067e03d410b8197022e1fe443f411785c2045c6e58766832f0e3c1c88059079e2af20b1c08301261c2c04a8113120a058c0ec886282c70254089808301261c2c4828161836a037406fc1e510c5037600e83ed0292025445388f10d320e3c44b8e1502661ec43d987990eea058c24c84a51202037443f845311c6116416a80bf0559037619d8051012a244404189ff01be0372089c08301261c2c0da8051002e006c00e81130296054c6f8851b10d20d2c0eb8c75115622140cc88f70d320cec4b78c3b0f62131406e9181153a180c49b821711ad054e041870b022606d40ed81ef03da21cc42b887910a6054c0cc886082a703c41a588730d320cec70a81970f62131406e9181153a180c436821710b9044e08981e703de2152089c0170036007444e81e310d1024e04a83ef121a37b404a890d11da15a408980931116327406188a103c621d2049c0830a3624fc04a890d00a225640da83ed07c2005c00e81e903a6077c4588143114212fc04984a3033223ec19d813316c602fc0b0411381060254486805112b215a428d83ef0f2a1eb4089888b03a6077c45888a112de251c47d411382161e743a58095121a23b42b4893f07da0f841c78017003a21d40eb81e3116212fc07181bd06a1014604a80830dba08446f8815300a2)) (q (ReplayFast.packedGroup 6 0x3d43618eea837f04140e99067003619ac11a81bf01061b0c73941bf8976419c0e1866b071e005c1c9801d08ba0c7c07141058036030c1c78391037e074c11a82d500360fb41c783e707220f3c1d587af020a137c7be8925113a22140628ba883bf0c6410341d383a60a740e9801b063e08d41088a9f03bd084600b866d0422082c154c0c30b3e2f5a108c395071e0cea0e9c01b071e0e441e780c3003601d488441cd8cc239ca0e2cde90035070e061838f072206fe03983ce833319644b188450d7505861f78e968193232c46688c5112203245a3413d85a61d04041413386f6014207cc0c3067a025207ac39507260bea06dc27d1bf2351200dc0db122e03d447f891d038a058448f871105b6020c10881330e2a248400d82bb0f7620bc2fb401b924223fc48f82db0e22005c00d801d036a070c0df889911520d5c07c85f7106e37740cc813c82c323fc0e681611245071648e80f501b608440e281cd8e360ae404a41c581b603d448e821111fe245c48f871105b6020c38a8921026607142fb88371bba074c0e68a971151073606d891701ea23fc48e8211123e1c440418715124204cc0e282db072217dc0e988350ffa20b4401864d10a2030c1f683e1070a005c00d801d03a2073425f889909461af42808ca90d2a1a5c2038f651051073607c80c303a203640e641d38186005c00d801d036a070c0df88991152036407c81cda0022a6445d41c5923e248432688ff05b6245c38883ed07c2005c00d801d122612e424f8fe9105620b441a8dbb10061ff40e281b5038606fc44c88a921420d5c07c813d91e604f40d441c59226245c0618393072214042628473122a402c65681d1115104ce48f88ff122e1c4404187151242193406183ed07c2005c1c9801b003a0e4444081c503a620d43fe8133122612e424f82bd0a0232b444c84c5039a11cc45484c9122904ce48b891f11fe1c4404187151242193444081d3106e37740e282db01860e541c98f870f8e0d8445488d50662391c47981331b8a19bc5cc421191fe245c49187090106058439e891712461c240efc2d50105058638480830e4e24840b0884f1bba212c4018693002e006c00e8d5b1226077c78781b5038606fc0e288991152220417a80f91c2d077e16b82d9117622042ce907682c3423c0b084c5098e22a40ef891481eb03d41088235802e31b4334843e842303d406d89171246247439780830e0a1cac48f41bb8132029a0d7c0c3051e34ca07ac921012603d4391891c81eb248404986fd01b6030c1f6801700360f9c4918693035e22ec08284df122a084448d8235123e1ce4615864d053619e44158847037603d446a88a903ae3e5403f80a8842304144908093042208d6399891c8423248c48b8915098e248434980930dfa247c39c82df1a9217dc46a882b0682189a0d7c9211246024c06d8917044a247439982a9020a247c32680930dfa245426381af109a20bc33c90091712080447241af8d26024c37e80c3037603d437088d5115217bc09940db81b6247208bc28b04ad03d61a184cd2119036e06d88bb05520aac48f80f50dfa1cdc396872111fe248449182db0d2608d40dd81af11a903d606d88bb0556247c154808301262484108811712322e2447f864f05b61c1c4918d551b7231b445488d508c20cd410b891501ea1e82155c731212d08d604986fd0c9a471c42641af866e1a4c04986fd01860e4c1c8908f0dc613142f784730266245426688a8822f1cb41ca83911bfa030c14c81ef0a2631a436c862e81b7030c00b80db123e06bc11a82ab12421cb404182ad022e23fa156c70704fe248c6dc88d48557036c48f89190c9e0e4c1c880930dfa1cdc390909d11fe248c415827f0d26202442388d5211e3524262891b08e61454814891508ca1d3a11ac2111242024c39b8a9911fd06be06d891f05be06bc10889210126193437e87370e4223fc49183371525084606183e10e5a19a40418c6d12461c1c47f829b03de0c840dbce75014d06be06d891f123206bc0db82ab124106de16f80930dfa1cdc390909d11fe248c41b83371bba0d7a0d7c0db123e24640d7892101261bf431c88c8835f036c48f8913123215ec3968083035e23fc38389231b72379446a41af8e5a030c1ca839303de3e7428940db844a005c398835d1551030e439821101b6030c43240db855a0afa061c873071e0e441e683cf00b2167c2b981b710ea219c06d88590ca2030c0d7827f0469030e061887318da19b46dc86dd071e0e441e685890b3e15cc61c81b70d62234446d88d9081622da06dc1b705da036c041433b8bb6164c2a642fb8cda1922169cd5f121506de0db8862857f007400b801b10d20afc169808305db030c16ac39507261b12169c1b710c6030c3848c6d10f10afe0db886301861b3433080830e2221d215cc66118d90ab606182ab871e0e4c25942919b76355a108c8c710c906de6b380c3818621cc0db8017003628b403e82110b3621d2061c1b7002e006c516807d10e60e3c1c88c39079a15cc2c4829101861bf443b864d213620cc3c382df145a01644358f9910d90a5e1c783930ce6115a148c1b710b107b60f68d6c842306dc6ff40c792a224bc44488eb018e24a20dbc1b710e5079e16282cb04a504161f6839307ce0e442398477020a1392063c0c70619077e1c98391020a) (ReplayFast.packedGroup 6 0x1740888c170b663c1c2a48edd070a05a202ecbcb037e00e42f78111182e2fb48e7805d175e0884571411186fa301a02ed0f30fb61d4c3eb87cd0fb21f0c27d80490222009c80d83b5073a017421c9174837f303c1be8c0c803706fc59f8bcb003610141c48c19181a3a3c7378bc080372f2c1f08c0107560fb4125840507123a3c00d840507123a3c8e783efa0c639bc5cf43ed880a13ec81287db0ea60e2474783ed07de2b6c024845523922e921f7c24509f640943ec87c30072473c8e48ad3004e45921f6c0a9072b0e5456d804908aa45645d24395a39e45641ca8b9e87572fc48e78bb30756276457343e7813a45621d5d0f30fb61d4c3ec87c3239e2ecc80d8433230906fe59f8bcb037e0eac1f08c17080a3c1c2a48edd029610cc7ac86b10b7205a21f0c5391d4e46f21d5c1bf1a42348c29c8da51d9e02a20dfc3ab037e305c5e58bed239e479c5d741bf837e301a1d5cc0d1a4606fe8618da5037e02a21cac1711d7d06ee01384051ec208540dd41c987ea07221c9c3fd0393121416f4149804e05247b041378712101427d841d0fb211f43f0877f0fae1f4c3b8815122be064c09b81c921750e3e20982d7071d0e467378ad4822301240138df7076a0174088839c870b052c2198384871f104c6bc82b8870b1ac47ac4363821a37da1b0c63b06c50d7e0548f4286bb021c7aa435588260b5a1a8c6190d8e3e0a00bc0170d7d0d0e00b852c8683005c528433f802e12ba19ec0171d890cee00b897e866f005c3df4107802e041a198c0171401019e00b806681ef005c07b430d802e42e217dc01709a10bbe00b91dc85db005c8a140d5802e035216fc0171cd50b7600b869e85af005c79842d5802e3c02169c0171af50afe00b85fa857b005c26d42bb802e354215cc01707e5007e00b801e855f00d42a191ba855b1ba428642ab8db201b2154ccc1197d0a8612182a11d390a767978ccd065d01b66c0806c853702e481b42978f8a1f6c20b4295802e3eba017c02f0486271c18b8e6c852344c47bd4065802e399c831910d04ea019211ac3091d69088600b8db71e5e09cc7eb897f0b85086e01d8fe0842310bc81b41cda42e29020e2c3d3200d050e0138142838710148778fc5105235cc3e88f610a2a196c3ed82150ea61e1416e8fda837f00e412290c082c3009c0b040e181c21ea20ddd0ef1f8a196c2aa41b19b7e43ba0d7c02714c105862028829225210144148f6121de3f143e887d70fb6196c21d85150f9a1d4c2948fa51fb6201c07982dd19790526202882921de3f143e887d70fb6196c28a82150f9a1d4c294855522563f6c40080f3052104f6886813d20c5050e8b990ee827b086c2c28dd0822f1b3c596403fa26610941fb83a9007e116a056c0ad1fb103e6215842d1dd2489a07ac66f1041037e00b80b3006e050c7998ec503610376381870713c9032632f82af01ba1102063c0170442007a061c0170f22484437b409985b2111440f4095822e082a049cfb51ba228a2041c37b0e8501464148ed12335006e7378bb8802f030c00b81c500ea006a00bcb990376005c2c9801a802f06ec1c7839300a219bc22e8099017e024c0418953002e025437e838f0722006c3a189510386330c1e7864d111224bc02c830c813306ec0418017012a1cec049c597003501461ca8083002e02540dd801b0b2e1cec1c980510ce2037a028c083002e02540dd801b0b2e1d0c39d81c3198601441ca83931b8a192c37e838f07220f3c02c80c680a3020c00b8326803b060c5d740178106005c028866f02c200742b640518106005c0b083ed07c20e3c1c9845708ba061c25f401d87da0f8418e84bf052d005e1ac8083018601441a581bb0ae603d407c81af002e1c9419e809305c635644ab8de311dd005e07c80f5037615cc041851b1c0e073400b801d125a24ac3268679105a200c850831111e9007607a808307da0f8425c801d027a381c0e68c5b113e03144444017837603d407c81af01060fb41f084b90a36381c2b9808307de0f8400b85e9013203245c38d2304be335a00ec3ef002e00740a48e071bda03aa0a4c01b1ffa030a07cc0510106030c1f78e0b0e3e024c49682ef0696030c0a480f918ea078c7e9813d037d03d60dd80510106030c391829b01260d54049857301060fbc1f0801b12ae167c2c985eb0c5e180c07a41d3843218320e6c1cd125a228c2508940839b487c60f889a837f22344518941018a3fda0ddc6f5003506de26b8ef917262dbc0788b5680a301440b0c0c303de06bc05383ef07c2005c5ad41339e22318207ac8c3125a238446786511529014600d8051010604ca028c08307da03d4028873905520fbc0b08e730d5e0c4488441618186020c02883e101ea1ce414d801702c20c740dd4161810603d41c7839100a21ce461c867481eb020c028838f072203d434183cc81eb020c0288de90e66030c03a8161002e32e407a820c82c30fbc1f686671ce60c44357413d802e007472a410580ea0a5412940f5872a0e3c2cb854c8107224c0e9823501860fbc0418105027a382c07a83e1036e030a082c1610399020e55682350036030c1f38391010619842cd8727039a1a24314863305860a4c321408381ea074c11a80c307c2005c16a808309760a6c0dd40f583a6006c1c780170726007408290670cd6070c0df845d01c6))))) (q (q (q (ReplayFast.packedGroup 6 0x105c5f488290fb21d647d3840d1749105e12c88291c4243a43ec85210eb21f0c20b8301088f40e455d8baa882f3e847728db704ea111c08f8416888f00cc10782ef173d11165f3825904d23002221c3e107a511062d98bb68807121c81b4301856a00f42df825b20da095c81e83011fae0cec1b6840301ee041c084443f86124434906801e8873149c21c8398886f13b43d24417856a05e407384331dce4432206c0330441102e74c8e9e87e714f487043f1a3a20fbe18c8fac87db005410640918b6e02421f0c0ed008214f42dc820b0b3e30d21dac0c71861099613286df0bf10ece5d490d717790eae2848fcc86c70ddc3be43618c2e28da1aec71114bd0a4e81c8aba84b3000c59f41c5880a04ee0118b78824f1b648434003831230047378002813f11f427688132065013e13c91bc80371f6c41440038112013c09382591796006c795809f000604ec1b18ad482772bac7bc91ca813f013c0938259080a0ebc5e58f630fb21fcc044801b0ae613ec795809e824f071409d800304b22f2c0938bb9080a3d8c3ec87710fe613ec001838908fe0d7425484ab0d2a195c5d28bef1d92392421b85ad06c1096609b804e838b013c09d8003038a096475e8bcb05260d8c5cf42939e522b5212ccf290006308c5808363214e2f2a0e2c04f1e520ffc0018089080a0e241d7808708fe071475e8d9f1e5a2f2c00d814b09f63d8c3ec87d70ee21dbc3e6861905260eac72482f904b10eae2b78ad2838b013c794813b0006429c5e58ba506c62b6a027c1c507660ed42b9803902760ebc41487df0a7e0f841d58bb90452367c8de8bc3009e18b48908bc50aa217d45268a9b04f601d4519404fa0da0c241fc8e75007216fc7338fd704b609cc19d804f01ee041c084831701723ad410743e78172455a1f0c13b075628745dc43ab90521f640e2840507120eaa1dac1c5027602241da801a87670ecc64043b5876608a45dc43b3880a0e247e783ab8ee2461c1ae4363804a13ec1b1439b82fa38fa0e2c1c50276000c5cf8003174a20a43ec87f3071210141ca8bcb09f612a4219900706ba16a41fc80391e5a368c12d807515490e5604d8d9e838b04ec0e28391a37a08a61fc817d1ce907160018ba4830b16cc2f581778646083a017c09d005d04ee6008405148a000c5d441378072410209ac43b1f8902661e8898480070614001401d9dbe2ea2001c099000600741f38fb315b63de47498bf081333ecc04c800317d10266001801d1f662f6404c8065a292456415a83e5207a095c12d80651e11026604c81b5035d026641487db0ea61f5c3e687df0f261f643b880bf080a2b6c11691c31f4a0ed402f80050aa6042c0798385229211fc1f2825704b6098c17c8285013204ea04fc4a90866071200ec003003a022400d81771e5a2fb2001c01d080a000c04f91e7181e3034414901d0fae00043e68f770766304423180371cce09d41398f2f059a0cec7f5409f80060f9c09a8003080a027c5e58f630fb21f0c1148525073210cc09b81838306456415a807101cd08a68f38c06826b000c044801b013f05dc04f400381121014001801b045204d41c8917f203a00047bb8e9316550e4609a80890006006c8f38d73165104d611480890006006c5e591e7080a3d8c8948135203a00047bb8e9315cd04d6044801b1796101409a4229800606ba09acf6322522b92001c003026a35cc5704135803a3034001c13523ce10146b9817715ca106c292901d0fb2000c3e1849b07322b9c0d8c4331cce09cc13a811923223d1a09acf37036a479c1cb801d182e2b8c5f08135036104462768c02803b02242b9801b02ee027c00e405d87c60f7c37881a309d1007600e8e9317ba2b7c0448573003606d400e85ef022206c402e8be68363101420d87d70f9a3e943e887db0ea61f643e180271fb63d8407982290361044602e81108123123c15c401d811215cc00d8177013e0e44048801d15c90e460448573003602441c88177013e2b9a1c8c091072a0e2414889d907210e5604880890ae6006c0bb8ae1013f026c75f4091811215cc00d8177006e02442b9809f00ba04d441487d90f862fc4013839d17a23d821c2d14f177104d605f8089003606d409a8389052206fe7378bbc826b10147bd87d70f9a3e943ed87530fb21f0c5ef8be9004e0e6c1ce8fdb1ec2196c22180f3045230da04fc01d00ba02242b9801b036a04d2048c09f012104d65f78161181d01760448573003605dc796401d806e02242b991f10037006c59f8e931796300402e83f9080a3d8c3ec8771237a14e42df825b1cea0be400e81711c922f0202ecc0100ba2f2c0df838517da0e5409a85bf1f522f021c2cbed239e02a400e8ebe837f30045e5805d070a06fa1cac039239e2e8c7338f2f04e63f5c19d81071fd50e1612584051ec604dc12587d90ee210141c49063070a0d742d48a6717490e165dc818f8b7e3ea209bd1cf026e418c5d14137a39e0fbc09ac4051ec61f5c3e687d90f861dc43f984fb0712054423f835d095204dc25585ad0b5e171c1ce8001000a0ecc09a818f08cd06fe6008bcb00ba10147b187db0ea61f5c3e687d90ee21fcc27d8389035e16fc12d80a905f23afc1ca8e4902963ae41ae84a9174a2b4c0c785ad0b5e3e942338137174506be054915882232fa420281af15c101762028bcb037e) (q (ReplayFast.packedGroup 6 0x57c0a481c50b8a010400183af009a2aec245819707a60eb431990450fa22a842bc8be0830f09640af8149038a2e8a0b0c25902be05240e28f5f1745049e00d81611d4e09640af8149038a049c66b4161824e303412c815f024e05240b08f791d2630420b0c1c517bd053e2dc8c34829309640af801b208a08948ef8c06824f0524093404d809a057a0a4c25902be1014887841a824f057c12c9219175103862a1825902be01044bb40c984c63cfa05fc0b300820ad41858e830a6e3e3a00dd003080a053c0a48259017e03840938d410192006c1bb8e91174a1df455d414984b202fc0708bcb1ebe3a445d24127a006052409380e119dd049e00d83fb1666049c05f80e119da3de46784149880a05240a7c7531f0905260708bef198e02fc12c8d411d22008c8e180e10036096414983f31895038612c80e1011a02fc0e28bdc81c3006c05f849901c102fe0a78259000610140a48b05005602fc572414984b20aac00dcbe7003609e412c802b011a070c0a4800315c1052600d8259011a05240afc00315bd05661b584e2829f000c58a414984b209a40b040bf96f22b6200dc00304b2006c05f8adb0193071466340bf80360964202802b16f22f7c772829d02922e8a00dc00304b202fc00d80c9029e33e46648b170046470c00b8cf6829f000c12c815d17962b6c5f78259080a20ec74887530fb6390c20c40c984b212f4064903919f1032612c815f2072313200dc259005603248da87c50035052612c802b000609a40ab8bcb236a1f2c3e287550fb63a448198b031b5e2c82064c0bf0192303c0a780e1809209640158085080a0e2420d8fc521d21f446b987d7218a196c0dd85150f9a05240708ffa829f000c12c829315e9032612c826900063b940ab816115f640e458140bf80060a7458a804d8f6e096200bc53d2219000e05f804d002e3a9c0014017817e01340648259048600cc00b8bcb01420ddc863906d23a63aea00bc03302b2053c5cf90c720da454c00b883e819302fc602804d04b2401415091ca817f1d44026400384b2000c026808d174a40140af8abb02b22fa41b18bca809b01341259063017d013605f8187009a000c12c840502f2065406441879796063c02680bf04b208ac0ae818717bd08ae026822b05422f82115c0bf009a0c045f1418f809a000c12c840501932f848d68bd880a30ad40bc8fb8809b02fc4ec8c05017e01340c780c904b2000c12f91bf00a215440a5811f056a039c115845106022fc2115c14b023e0ad47dc80b5045608d4886418f817e0324026818f04b22f2c0a78187177e02cc8a7806720c5063e12c800304be46fc5f6905b1796053c115911f031d08ae1808cfa819302fc20282590006097c8378bcb009a052c0648195823e0ad4886830901ce14dc22640c9880a0964001825f20de2f2c0ab80c8831f0c0464440c9823e0964001825f237e0e1205fc0bf17b9014612c840500a102fe12c8003080a2ea4036c02916f10136001840504b2097c64f40038006301a025c04b055e0134001825900da02fc69b815702ba32542068bca817f013400180c90bde18b401983af0aa244844ee8a9b00ea418a036c00301920a8460b404d8006032412c804d08ba2ec2026c25905424014639404b800633bc025824b089d012e001804b017e305c00180c904b20a8420b818e8097000c06482590096063c12c802b080a04cc7e2404b84b24014026400380961d44001404b800603242f78db71f5a3c2c83140038192012c03681951d320ebc2f790c3048600cc12c800302b22aec5e5848b014244b400c8a21082a0b4a0cac3af00da430c025826d08162e92001c2a1000501b60368f030a92012c06485ef217901b612c84450526430c02580c9174a17bc12c806d0d9e18c412c90e90a423c92026c2a104b23884625404b943a114c12c82930096430c5d7404b88a603245d5825908ae012c81c84bc809709640ab84051ef61f5c3e683b10fbe1d2429f87930fb21f0c7bb80011eae012c0268551010a0e247e281630872127421a852307ba16c4233878f0e9e1de43c5826104ca06543a285f104560a1416d857e88af06d481c8c208007430c0018b4288a7032412c84451e0640141508bae888b0324150829d21862fb2150c2591eee3dec0008f5a853b388412c418f853a33e2064c0c9031e34bc74980c8831f090c8ef818f1d2611145f8418f831e3a4c5f8845305420962229c25904da33ec0af8c4e84db090c227418f9d2609647108bf0830f114471d84f700ee418a064c26d143a306c1368a1d08a60964064818f176211443ae84f7023e2f2c0a78bc2819312641cb8457017e114471d8187056a13dc0398965019225aa22bc259200a2ec2229c26d143a0964229845708bb057c607445384da2874229845786022ec2185c30b089a4472229d00504b1113e0198452853b05740af8157179631342068c8684db113c677844f04da20a43ec875904b20a745e586d90302115c5d2811f056a418c7dc832f01620da48ab445784b20a4c802429d9c7206d45f886d907f63f2c5d282b5030e0a72229d19f04b1113e1368259088a306c20b8e21031f063c55d444585560962206c11f229d09b62228bcb081a2fc412c802b18223b94414826d1765103612c840d181e20a43ec87591f4e2fbc20bc25921d246ac5d8440d84b2) (ReplayFast.packedGroup 6 0x5430c85dd07fe0cbc1048167016d105e818841b080e31c469a8ee5173504e620b8139080e2c1c72b8b64846b1d643b8808b172e2d947248b58825313e409440b7814a125200ac01523c202da094c4f319b502de2f28015040a080415885210b6600f41fb83ff07c604a405b823505e71b9c37590371e2a007c05c842d03f908d62d983e307fe0fdc01e85e50a4200541588201025202dc6e68dd70656052c285823484f7262413d8990846b14841d88f7d184d02de208821f0c1e02dc8a08dd7150233640d6c2a9046902de05b816da1061cea05bcdd7150202dc0a5923106560d34166819b05fe2d8c58385e3192504a62f28015040a080415883f7053e0f540b640e387620bfc9188b6316ca381461640158bca148420885b3007a0fdc1ff8e93002a131c3bd81d3065e0c9c17982f1029602dc6e68743147e07b43a181e507aa11644bc89a7133a26f44ae8995136502de39d8474802b0ffc01e8e930bca10442d983f7002a02dc23b834701c606b41ba86e7206e0f54094427b84f6266a1afc84309ea456a094cf1500ae0d7c1668129099506b6290850f1b9a0cb40a583890359038e23b83ff1d2602dc071850d06ea17942a3868d0e71038e055850f01c60aa44e7447787fe02dc01e85b3065e07b67d4818a816f005474985b307ee02dc1b4837306f60134208821f059a13dc0ed81ed08ed13de1ea84e281c7038c4e744e593be278c37f89e089c73df454540b787ee0f5419785e50a8e10442e280b709c636dc10386071efd138e0da873f0e76079434682cf137e27044d3899d0cb21ef205bc3ff007a0fdc05b447595020ec205bc50b065e052c2f28521016d102e55b8ab50e0629d20b6c41104e21b9478a81070779038e4f1870113c102de7be8d87184e0ec201ec0e302da0fdc1ea85e5082216cc01e8179081602dc2639062835b02ac4e740b787fe00f40bc83e307ee02dc2f2840b0156015c15a8411064e418c0f3877b1c5a06b42718019016a11d2271c4110b660aec28687431b9a18241dc84a288170ffc153840b075e418a01ec03d01c71774886403d856a05b419683e307ee02dc01e85b5082216cc2f280e30a8e087c85480b51b8905b62f0910c81c710442d982b5065e038c26384d081c70ad4197832d068a00f420880e306e206ac20240b7856a00f4059816d016e3ccc85483d522460d7c7548a52896f180c25b421180a600cc00f82111dd1006e176801b1dd1136e019820689b3014c019807f0ab2041c8ab44d78a8e16d42d9838e855b1d0c156873a89a30054266c03d07aa3ee402b8da7040d132e2378108802b005410344c9840e131e3bd82eb03a50d0605a80eb084e0d02262c6ff156d0af602984110bfa0af41e144c19356277c38389e2897b27844ef870d1355128e4bd84a289770d4c6cb44b98b66185c4e2850d06761ba420a435f80ae0d7a25bca6b04fa295a25ac5590967476400f448f896629c4537848e896709f4247870714b112c64fd89f304fe27e2257ce9301490d76532835d14c5128e7be806b1a55085e10b855481bb26c406e89af135912860f88481062211e4324449b80a6126a0a6c9f11412281c5058a03029a27da24dc4110bfa36141e1448f94b609f45394481882211ac24683c30bfa13a223cc48f22d911de76a850a84b310442fe825888cf26f437f89c088cb25d4508896c88c7142c0fb446194f629e455c870314ed117612982191b6d08d628780ab046a26a4140898e88af3a1c4d844539352266413e898e889f1d0c37386ca889b0b341ea805683a7079c0e9825286c710441a986f108290d4e1ab83530c1d074e6a981d2854f10441b1411981460a9a071c03d0816038c1ea80570231111637485070e8110e60f28a8a886f2adc559870714e9105e6498b3123d22e6a20ac4110c120edc274440b807a00640588e25040e0acc16686e51d550d8e1b1836b0486028a202c2cd1e2a43541de8feb07a90fce1ea83bc87630ec477c8d0119fa31442038a2687772e741278d0487632e6c5be8b970bc62b421d7c2411e2a0aea1c4c38909e613b467e8ef9172d0e261c48b911df233d21c4c4f918e22e6c7028d0086d71864138836a870b2db477c8ca486d73d241a5829e86c718641388f4906960a8a1afd10306173c542ac42a99e420aa2155cb1115fe2bbc3b98b08838f312c67f8c85038e329a150c6d50c910a761ea83ba8527334c61f877318fd070e0e19032850b068c37884e284db32bc27689cc84d3446c77442659d1a3c6a131d1eb0a15096626e83c2846b02ac287898684630f4c2858a22845736f47b6421589f630020fed17d059907162798d0883871f643f98436837719543de4187882609c40c3418f867a0b320c3c51d1bd505861b680b9003d057e1bd850a8293185c3688b6a824f068c411410f87360d7a070cdd7040d030651e8281150647d4542405b816a02cc24b404d9b9a3eb2024c7171f01006e21780bc80230b1c6e88dea800709640af9045044a418c00d80e1009a049c0b08e93075e057c024814904b23a2c5e5801b07ea07142e280230082000c0428405071241143db841b0fa2089455d87d70fb6153c10a848b0ea60f4c02d810f018200440cb851703fa0eb43148783145208c20b0c40502c2106c3eb87cd175e12c40af41619d26013609381611796061c00d83f504b2))) (q (q (ReplayFast.packedGroup 6 0x6dc08d820105760c9c197813f0442062a08dc1b70a8e015c000868d0bba17843a183ff082216cc74981bb038e0ad408d903d064e0b346e6908a838f00cc19841bb8002014c01980a700f106de2a3805700021a342ee85e10e863df46138053082216cc1528cd900ba0aec6ec83bd078601d403b84bb03f1017653a8a4b050228ba02bd06d0001015629081b719d900062da85b3000206ec0e981bb06c2017402b81ad00a9015e0dd836100ba071c02ac5130b6a06ec74983ff0002017410c82590bbe0fdc2d983d5014a015c129805504123a74826847109aa0adc09684a10c92098e18b847884b3179410ec6d513950866208846b22fa094c74e8218838f06ec1b0805d0a260ac40e385df064e39640dd8f8f1d260fdc1b0820500ba00042da8411221a07940e783d508b212041df86751b8a17fc06e8cd91316269c13e8996838f06ec1588f8f07ee00042da84110bca1b54363864908d60fca0ddc5b3000206ec2a4805d000210442d985dd0bc2071c1a38259043a098a12cc05d06e60dd428941c7882216cc2ee85e107c6152402e8001038e087412c82639e2a0fca12cc3530de213a210ec4110b661524269846b043a183c81b834d08f1071e2d98fa905623a4c16185e1038e09642ee82ad1c5a0cbc1ff9063031509660e3851300b9071e2f082b1065e0c9c2ee83e30a8e152402e80010b6a10442d9814902ce07840e781791b0e0f5417b8459038e13a42ac8dc5003210c20e3c41109a6476430483b90575017600085b50b6601740e381d38bd61b543638649091a3a8a0e3c05d09ae00020ddcea3031f1234515405d9d2600041f1805d06c206ec0c781ad07060d2441141ad85d6441a0c7c1bb00ba3a4c1ff800107ee0f8c0c785df035a09643bd88231d3a069c1a7818b065506b620882c505820ac47c7917b0bfa25f40d4d1010351063e1ff8e93037602ac02e800107c616d420885b30bca1b54363864908d645f42708353035a074c1668e9d034a063a0d6c001082201742f286d50b6a1b1c324846b07ee06b20ddce9300ba0d8410283ff00020fdc1f181c70bbe0294093825906e606ea12cc4111e2a0874270825909bd0876238844c837706d42e282cf220e0ac46cd8f8f04b20f541b289bf136e06ec4d342059bae367410441c780ba00041fb83e30b6a10442f286d50d8e1924235917d09c20a140d082cd035b0ac47c783f2831f01bc0c5897082530ac4102818e80bb000402d86ef206e11ac20883f71b6e181c14e405b87c6104426f846b0ead015602e83d50615004e18a8fac800300048f5850b00250056013802d00562b1a009c05505f2004a002c41f0fb21dc400a805b0c460014013802d15d62bdc78c8aec80b7016c0948af116021dcc58c4129845a071a02dcca7045a2c2a00ac2ab1ed6325c61e8c7d0ee6332a009c055002600048f584110b6600542f586c7063e36a41318208802b015400984110b66005411985db063e132200ac00123d6004c2a389930a92015409484110b66029400a81ad1dd2263402d821d00de0ad4268826385d604e210ec4650551016e4c689930bde25b4035806f06221ab402d84cc80d727544d1806b0c21005602a80a5000247ac0098547132615242908129082216cc1b48373035a030c09c821d01c6119400a806a843b0ad426841ad802603a61898fac80ab004c00091eb0b6a10442d9861906a23b6484383771b52151c1198321063e09a4324860f1e0e0a3c1a085bc8027004c00082628027000474981290b66004c749800123d604a402a84110b6614842a4821d04f61b1c11985db092e482421784270ace043c66c80e3056a133407481791b4e06b213dce9304f60be601c810e84f70004749812900aa08748f585490a42029407182b5065e0c9c0a581790d5a37340d58497085625ec1c28d35173608ac680421d80023ba2094c5b31f51015674980010b6604a4009c5eb0d8e3ba424b842b084e3b741ea855900263e3c02a904d05621dec71e41299d2600048f584110b6608742ed8ee92412176c119810f16ba02942608f810c0e1dec13d8129139d08762a48e93043a479c15a832f02f202ac17c421d8a923a4c10e91d5014a0be61ea8235937e26d438789a6843b02a46d2818b00de25d44b6870f12cd00f627f8cc109e632da000c0010da2013400086d10a1600f210cc3e3227e413421883a10779079e6eb8e13041102de21b81ed140900f600085df0da200f47be89ce807b00f41ff80a4807b16cc00085df0822183c10f85e10d8e1b541fb85b5090609c478a82cd0c9211bc1f9401583da13e42798b631bb61762000c00123c2005460e80150c2e142c00a85b30822186400082b10272185c6eb83ff018233640d680150c32185c0008dd70b6610441588139007a0fdc1ff80b7014a079a0f6d23116ca2aec61640c1947a118410e812901820a0453c870b150d079e77981fa816f052c05284570762105c3ec8759016e2c9c6a08b9709da2e6a05bc987131e274c31c89d0800300542ee861904120004175845c800300542ee82090c2e0cbc19382f91b9a02dc000850e816f16cc20880150c3217741048617064e373409c832f007a0ffc05b81ec82731dec0f382531aa60864309400182ce052c00a86171b3a089401e83ff09d6079406e841f0fb21d643b882350002001409c8c12816f) (ReplayFast.packedGroup 6 0x464c2278249047611bc6144079800201de30a900e80d7078c0f784be80371b3c86c40018036000202ac0a51342269c4df9099137900062208000803700042a385b504c900062da84110b660004019805300360d8405880550a2601ac0d6820b04860e0c1a58349068e05148828481054101ae1b08513082216d403586f1028a01dc324846b20c901de15b86d5064e0d3c882406b86c2144c0358247025e10442da82cd08e2048c03b86d50d8e04a43244077a226482c2f2406b8066104402985b5220e082474e82b700d601dc0538079025643d4238815902bd01de1ff81851e0d01ae30c8f291ee2046a02ac0b100360d8400080590a1e03e402a806b0ba636da035c1ad06c20824035831f0d4e1792035c1ad06c216cc1048e9d227e375c18f8311063a05a488985e5028e186470c806f0299015600d8361016203e428780010066104402980590b6a000c0358055048603044d489d105b6041403b895f02920f0c4e4807b01e61b543638649084211a43f587f10f2e1db484a87f7133e0704191896c82933764434410580360d8405880f90a1e000402a89b50183090c029807500e21564082842b018205242ef8ee88293014c2d985e707fe3c5a082c5b5043a03062d98169014d01ee2f2807b0bfe114c66c40b1800200cc00d812f06c210440298ee10b6a16cc88680b108b2081402d81250292358416680c1034211c476a83bd227e02e4082820f04b20c7c18e84a08293104437881a3028a19242358ad6828b16cc363830508f10306019812f0822014c2da85b31ac20b340d084711daa0ef489f80b9041e01d432481f10d8e098a058c001003604bc1b0841100aa02c41b48d6122ae142c060805300660c74083833d077a01d40f940b180360d8428580b0824b0adc36a8674816316d4000801b024a44341b08f7d016104960b38125056e446c1778303033a0512092c033041d02c600d8361181601ac02a801b06c20004060812500ea01dc0fc81fb064602c2092c053006612d2060c0010066006c10740b18bca126c230407b8bca17f4230406b800200cc00d836100af375c1074055800200cc105801b80aa135c02a91eb00ae03e42a3801b1326143c2da800104d23b8420885b30bde01ec1b3834506960d241a385db0162479c053806a816303e428780b120fa030207cc03d055103be5f58bc703262ee2060ca19142e1bfc50a407b800201548f5801b00ae01ec836838280f701548f5800100663df42a3801b00ae143c2da826908223b842d986191e520dc41a89087035636a4190821f080a01bc502401b80aa000400d807b01dd006e02a800100f61044000805500ae47ac2da854704d2361c092836b0592143c0298f83057a030407c801b064d03e6208836b00aa47ac0008f83057a361c01980570a1e3b842da85b3069a0c141a78613206e03e405891e7014e128a092d06d082216cc09286c70bb643fc81b821f059a04a605c881a824b00cc8f5850f1dc2421c7c18207057a0ad406080b1996a349c67980f118c9015e02a84d700ad01ee363821080af01548f585470002015c344807b0a1604948f5807f057a47ac7be8201024a176c2f780b1065a078c03541258b66004c2f4407fa3c2136a03dc05523d6142c03d80550002176c03f80ef84020c9c058cee90d5a084203fc5db00aa47ac0008f7d0a8e015c34482bd08c201fa00dc2b5003501fe8f58ee908f600cc8358ee1040e0ad46328b8f1a4e35fc679407b80aa16cc2f486c70422000202bcd8700b501562a38411000200cc2d983e30bba178402a805700f6271428986e9043e01fc34682ad068e18d425c84d880ff0154000805707c617742f0807b0a261ba42d982c505820ac41ba82ad05ea13640d4841480f7151c2088053006616d42d981491b0e016c03f834700d207bc0ed807b00f2105415d91570dde0a6a03fc053006601fc10082bb064e0cbc0f081cf03ca01ec20a836307ce371203fc053006601fc03e807906c607546b0841509a645f203fc053006607940f581d9065e0cac03f841505da37141b184d3017207f202dc24705620dcc09282f680af000402a85e10bba151c20885b300b6015c34680b1068e3a4c72083828163014c2f085dd07fe0f8c2a38ee10b6a046c094818b04020aec19380ef016a02c481b830522ad062e2088053006601e40af90630255057e2388ffe82530ffc053411b8822090c14f82a70dca11c48d4812281df0cbc1938459202a062c4be8f5d1b89016e1f184110292049c02d8d870dde40dc235917d09c2358409481a122ae0b341b982f680ab046c02a815f0a1901562a3805700021a342d984110bba046c1a380330bc206dc02a838305e61ce202ac0010486418c0008057036e00cc19880011dc2015c22c811b06f23df412181b70a8e1a342d984110bba0d1c019805307fe000c6c8807f051e18347a480550ace0edc6e682cd01de302c5558ab3145e2abc5348a5d0cee108c234833904261eaa0dbc54700ae000434685b30822177408d834700a61784770837b1efa01a406282bb22ae02e43ab40c5a0c60312034c11d00d240f46b040c588b20dec019807903c606dc55589ef140a031463241b788b22aac41e8ab513de1294646413f9566131455a411b800200cc2f085dd0a8e015c346811b0a160bcc39d411b800200cc02985e107fe)) (q (ReplayFast.packedGroup 6 0x46c21c806f8e1229b202bc50f01f22a2a008c15909f213cc6894005800216cc0028413013216cc00885eb016200461fb8001079a000400284130022042401981230bca04a402b800307fe0fec1fb85b300f6029c0af81ad24360e0c70c8c67068a0d24107813d063a43ec73d806e80f7048c0848001000a004401985e5025e0f8c02b800307f60fdc09c82470186344403d86f11ac2434a061c5b303ae07bc88281270bfa1bbc061851f024a192209cc033209a204490d412387ee042400880050002052437886ef206e020426d808100660cdc1e6818a821316cc09181090bd504a630c85e4824704241ff800107a600446d080050826000c2e285ef02461a8405289bd136e04e432786030bfa265c0d489b8824703b430c807902463ed2084ce930002001429a85490a8e0f440b081090d41048e2d984c7051208dc77785e48023001420980010b66004404cc6170dd2129c2f240118b6600442f5809900020fdc1e640998b6600442f580ed028e000c00085b3002205a40918619013200141fd814d014e04a40af414d8b6636dc6e482750a3e067418480c30c91049688684590249015e0198056828f004482580988253144c11a41238bca00460008549079a058400840b1800a104c2d981288023151c29a8099000a104c00085b3094e004437790370212020405841098b660ffc1c740b18162001420980010b66004404c8109014e01f2084c0010a92000c14f826f1b0e036e04980788163001420985b30002129c3779037002202640618ee30161030e123823922ae3ce41b68d6108da02e408440b18006000404c8005082616cc25386ef206e063c00885490a423e0c26d807d07f6375c05882c30566024c0a640b180660db47db82ed03d6074421684e0813300040a385b30132048c30c816102d202944db898b000a000414a89bf134e18640768413000616cc2e280c30162036c30181b5132e09f40c240c39bae030c4de86030e1a265c13e8cd881b7269c4ce80b105a2180c4cb833301b5058600284130b66058204cc0ed0002000c2d981b702d2179430c80a5013206ee4d389b70412262c6eb8281137a15ec66a41b7800a104c2d9812302c31774094c18f0571048e7c183ff1d261a8204dc03300fa024c0f582c31f6d001600286170bca3f2c2d990f1000200440a486e7206e026c040812280932e0c68a8d1900923392040c033048e05848ab407d806601f4040836c8247026c01980050c2e16cc87885e500023f2c0a486e7206e004410382b106da007c05c82cd04e636da074cb3d1df233846718c451c96289a04dc0051d26000430b85b3186a0f447e583ff0d41001604d8189000903761498c98800b026c1fd800300023a4c5ff800501ba16cc2f58f830aae152400083cd025103761fd85b30bd6029c0f785470a6a0fec0c08e8d097d00162d980011d26026c1fd85eb0a92001406e83cd009a16cc001800107f617ac5ed8bff0a8e14d47c18a3d091e181474682b881bb16cc1fd81230bd5026e000800301ba3c1c5ff80e901ba00146d2809b01f216cc0b48549028a000409183cd151e29ac3868a8c824700cc5ae410587da3ee206ec105000a048c02680dc835315d410b40dd806603748f0820e83332e045a8815516bd037600180010b6617ac1fb80330352015c06e4123809a000c0008e93000a04142d985eb07ee029c0d48033033207bc1058075041e375c7be81228353345c5c28ce71a3613b423e8d7f221a31620ccc0050066041402b8198833b00cc4f341998a163df42304105809a000c00081050a92361c5ff83cd00f5064e1888206820b0134082418b80661dac7db418596e23344662822b193104160008549079a04120afcd17170a339c1158caa820b3a4c0538001000a361c2a385490a4200cc001815f040201c408281e303de3df43e0812302b10416197817903ca04140ac415f9d26029c002803309b6057c0f482e306d23eda0afc0011b0e000c290854920c60564285810482b3345c5c28ce71c0a31620a6cb831a2a33947028c56829316cc1ef85dd094d00162d9800503122c342a385350002001474f83d107f63a4c00185c502923a3415f86a08293029409c8dd7132602c2002c001000a051e50e83d080ab13e468a4005809a01540028001000604e603d8bfe81870b9409c4005800a0812058c9bf133a27044d386930e06066202ace930b6600140b480a4800b3a4c02a8da51e0e00140f180a8800b01540a283ff1f063c1c0a580390006000474985210a92046c05883d10a8e14d40828601057e030c88d877b1efa08c48f3839b00090516811850e820b0d940918a79209d015600180010a42152408d80b107a204142ee84af00aa04a603d898d057d01ee23389be80ab12bc05880010a920f4474985c50252373402a81b500f504a62578003000214842a4811b01620372091ca91151e1bfc546411b9a2e2c7467385e31a3504160008e9301e71524060c3d10d4102c66eb85991cda3a4c2a38689059e264c6eb80010a920f442e280a5137e269c4ce807b064e19640da8dcd0f7a270203dc50f01f226d203ccb83049e3392024c02b21f10006000807908221574520869d0c2a16cc6f5853d0b6a012409186e90476168c77586611fde20c432440498c2a10442d9855d1bd6290429e88410b6a3e0402487130e32) (ReplayFast.packedGroup 6 0xef41ef83eb07520e9c28c854b21a2362c6c484290c9247e412e82cb061e047c05e40c580a6287c8ec82bb23f1030e760812081630f1c053805b07ea02c441c40c1806a014c1e38ecb1e4e3b4c2ac40bb943e40ba05bc3c50aba10440988968815702ac4c840b5a02e0934058c0552159026e0158b7880b71434136805a81331b4c02083f506f6065c7ea85090912121c3a18eb5210636cc1064093814a2642040c25f132101fe54081ef09c9012e37e8ab5009601fc37f8da11565012e37e8ab7230237bc025407f8dfa102c025c04b184d01f601390ee80d30f246b1404980023022008d1d500920004008806900663eb46db834d242a077a037c003038901a60088001009237bc0528fad1b6e0d3490a827705860c5403784c121b6418c7d69039063601a2037cfad1b8e14f418c820880bb059c5e6401180220fc4024401180921b640a7805d00920ddc81d8fad0b7236dc81c838106360044104910d051601a60f6897080233eb418d90391b6e09ac2dc83770a4208cc071801105fa118a02ec001009237bc1bb8db70b720e0402e84c10516081c119820880bb16e41c086d51bea079c11982068093403c02440519b6e01360de921480971be437982c10c7a1a22024c04d23aa17942a385490002012c1fd907b030231ec3528ef721620f34028836906ee01a4040804880a317942a483cd0002411c1978a8104020142025c001009601740378db680bb012c8ea804d00ba01fc034407b83263eb2025d1d5009a017403485e50002012c1008239064e3c246db404ba03e4754026805d00d217942a485210002171437c807b1502418c025815880f7475402e80690bca151c836868880d303cc2f2405d8bca000482391d50a8e1524290913b06ee40ec1e883250df20174709820115020cbc0b380e280bb1be41bb805d150228a41dd405d86ee43ac89d868905d20cbc0a581e507122a2a026d1d5226a43c416985e50a8e14d42a490f10002013402e899306e60da478a8f7d0a1601ec03480c51a8e0aec85b915680bb01342f285470a6a152487880010d0e3df42858c2719b201ec029805d1a8e462c15d407b814a0f544da404d8bca151c29a854921e200041bb903b064a1be4026829f0d0e0f547cb8a8100a328a4696404d8482351c7128203020e30a2009c19900a22aec62a40018002004c026407987d2482203bcd87040900f637e803c80df0a240dc406780823f7a02bc4091d1d00160028ef080ab0e8c4f44001800a0f8400290c30001013603b800480230cf40d94001800a0df474980a50a6214f430a85b3201e2edc1b08f7104b20044026910d000a00041e786152452000c22c805504761bc42608d1080ab02e43da404d9dd635c412482088023001430a853d000600041b0837d1d2602940088bff009a1302028c19902ae2aec6124011800a1854807853d06c23b6c028858f0021014630a85b30399004600286150a7a403c1f78208800b00443688004802300140098010809301f463a818a802301240028039002205dc7834049943a012414a801100a200cc107807b0009014602880490022000c00080050b660f4405289a717fe03042ef805700aa37d44de40558e221c1c4da82fb138101460088e9b00020f4430c80110006001403c80551bea205c09e805119ce345c5c28ee518b1014600080110c320f44001807900aa00146fa88171bf618fc323813d08be01242d98237030e38947b880511376028c0f289fd03362952028c8170482104c02886070546028c0d084e11b6a041c0ff835d151229b45508a13132a27b202ac2091bae3ed2024c0050db2004403783ff1db20be40378ee301f2369402480750006000400286b11e0e052c2d9801100aa02641ff8ed900ce05146fa8093096e290a04ccd1b013e345a037c0050db201bc0018001000a3b7421986b11a0e070c684406f80de1b64002409380ea0262037c00500f6000c0008005009201bc04980330022083a04cca8d14d61c1c1b240939bea0f443bd80a51f0226f44d389c10e0e2ffa03dc5b3070101be000804904860f4430c850b09c501260088e27002245bc024406799a6027c66840498022000c00080492096015e1e880a50376261202ac3ff0bcd01260088001000a16cc30c8f131db20a7c76d8209227e41341ff82711bae3e040248609023200cc1da4011800a16cc29a85470bc20e3c00840498002000c14f82a504de0f4406d401180220124002807b0bb63a4c36c850f01f2015c03a8d5d00b501461b2806f086d00460018001000a01ec77180490a92148436c86c7012601540338d7700a2004202ac5210a9240dc05d80b50023004402a4093810240da024c0010006001474980490bc2176c36c850f01f2016c63c91e700ba037202dc0a7139d01260008549079a012202ac0e903320bfc01586228093000400180050466176c070807b0a921b648358049058e024c68c8d1d19ca345402a8b8308fa35fc8318c568093000c00080050bb601ec835823301c2016c36386d90a9214847c08049012628a44dd809b1f6e04f406381dd002202ec05b407b8002000c00285db1d2608cc2a4852100f637d43bd8f8121b6043c08d80a5098101ee2a4800107a200142ed8e9300f602a44dd407b8002000c00282331d2603842a485db0a4201341e886a11b4a3c1c811817f06ca)))) (q (q (ReplayFast.packedGroup 6 0x2ac20780b10792040c824847108d615842ad91a08163097c3a3849908b2317c21d8a468157000c66f80030e8e314c702809f8a42027a049c01b0126336408f850702f20dec0fa81a30342455c83140938036024c605811f0a0e05e41bd81f5034606840678053081e0f1c8fc8251077a13746c94093803602ac6058507012502ae0558d310156000c08f80311a222e3c679874700b634b2055c01b015602c48dc8d22816302c48dc8b40816302c41bd81792372141c08f81f5034606842078251017502c600191b91a0d02ae00d80d11716126408f850702f20dec0fa81a31b5e026420780b10e82111426e8add0155034624c801b023e141c0bc837b03ea068c01880d100da014c20780b10e861d0422286cd09ba1f041e1831920ea0952068c4990036047c283817906f607d40d1825f019e014c20780b10e82111426e83bd078601d483a80e2819f000c5fa40bb99d21d1c69040b589660ef2058c40f0062047c0fa81a104a2420c07386650f8102ae02983bd078601d483a84b080e70dec2838491033e02ac8d980730201024e1bd80928157067c0b381f68127047c049409b862e083a00dc0071dc6006a028c3f7006a42b48648545020e116a00dc01b143a001a00dcb3f000e014404d83fb003633ca04dc0070022142408b4051800e0144675809b1a3e3b9462e409b907634aa028cbe7000e0004008883b0066026c01590df0a42014204dcc63240e3492028c0510415001e0038bdc80b33b2c02983c7006a093405a83df00b20ef2049c17903f5023e1ef83e9032d020e0018cce8053034c7ec40078052026c6778007031200a404d808f010602ac59d4083811e026c0038029014a020c5f981810a121b4c1bd81f723621cfc1ab81b2810702945f9848b0302066c284837b010603e40fd8685223e04b2047c0070312300c04d80070052024c05d80a70162023c59d825f019d023e0ba848b011d024e04d80070052024c5bb825f030227d455d8c47056a417c67940939806101c04d800700521034068841d0fb21d6404980d716fa0dec3be40d784be3d4a049c48b01263142068c4eb03023ea47d583070b823dbc87286c11f39033e203841d0fb21d647a98ba4817713d465040b1835603bc4c04071849a337a031c1f703ea36340318d6100e2157a04dcc07000e0624601809b167d027e01991bb1a15023e047816e81273eac0cb408f9e66439c8a7405b84962832003cc07000e00a45f34021849a2fc2003cc011806008400390330fb21f0c56f85e30a423b7c8858ba88043300c0038039005241ac02d802104960934506810b011e0344736408f870e40cc3ec87f3011e3b5c5d98e6f00ae2e7a047d0330fb201845d0881b087600b4067402180a613b401c83870a1a24e48768a4b0b92172c558809f156a052c2978e750a320084741405b979640cc3ec87f31dae000c0328ba680430f7c8c540078052300c003802100b601e4203800319c22c4c27681188043001c0148c0300b6008403cc00316e90086203825f00063384276903320de40d45b987d9179631140108759023e0ad40b2808f02ae320a02dcc03000e01b4203802b000602ec5b94007967e001c601840700562dcc2768c00800f00a459d8079180600a4674825f010a101c276847d206640d45b987d9000e1d64791808f02ae016c0498c4f081a3222049c301174901e601484011806024c052809b1682016c81987d70fa621bc1c390ed0b5213b420381b522d204244e7847d08221574751860900f21b7439287170e3a133c4d589e11f0e277a04dc4070135024e0148093167502660018d0c8053301c014821b0052035c6018099072a2f2c286826d1e821f643f98003127224ec0588bf681af00a40c48029013200ec1fc90ad020e4324337881b1cea035c22d40c18006341a05dc4ed1a0d02c605890ec813300a404c91bc81633cb4525814b01c102661148029817601b404c8029014e016c06080b08177097c01480a7132100a66018099023600a4036c00316fd01668f680ba8053046c157840700da10743ec8b730052097c3ac808f0296387c01a8059072e043c091811f10921144225852101ce11cc2ea90830d62291c52789eb149208fc17081148247000c629410f80da097c203841d0fb21d64047814b16e6001c01481950006021462a8013021e130a036c003080e13ac2768d0702f601b4629411b9cca02f204ccb3f013202aa08cc02316e5026604c8b8f0132300c08d8b2481d73ec4358836e813302646018003023203aa08dc407027504662a19177078a139c05280b710e221bc0408109970e2e342d590ec81d72dfc001840702762c6a04cc099180604242758119170e1a8408d817901d5046e052887108fa101c275841d0fb20294437899107ba172c2d4809f1f522952075c041221a03a415a83a3003203aa08cc407083a1f643ac825f1cb62c7c203841d0fb21d6412f808f2026001c72d808502ae130c581810f8b523ea2084cc03021e04245c3410f880e106c3ec875904be396c58f810989da02944e7410780a6463207cc50903020dec0418fd520ee07ea079c3df215903a6020843e8127097c04940838a121b4c04140e3943628e413f8a3a81c3172c27840ab84be02aa06ec0f9139d036e01a820a818f0114023833304cd02f61e38053006a206c6ec85590782) (q (ReplayFast.packedGroup 6 0x2141278f7b21be148c29387d9225e3f143ac8f9f00c210d424e83dd0b6209843d3878c80c33dec3ec87591f3e009c86f8521160a4434223403b801202345c68009011a19141c38f7b0fb61d4c5a08291004e3f1421d90ef0a423bb45a982d516c100265ee8adf00c2002401d818919d100ee01d8fe11801006680383f902e645346518f4f1ed23c7400c8ff280c33a4c0308be680e3102469e406f9e3e2d12030c0cf00122cfc6008c0900de3dec3ec8759179638e40308ba880df30241bb8f7b0fb21d646a080610efa2aec5d4405d8df6428c368832a803718b400386fd003500260048bdc804b000c58d400980122b7a005c6d10c4a05b4197400997ce471401280091d7a28c47d98bcb08123d8c3ec87f309f62ef42548433200e0f14602800b175101062dc80410a9236dc61a828d041500260128009167e10240118f7508361f6402e8061a18e4434074906300320eba02ed043174100260308b3f0b56102420d87d90fae1d6470f91e91f4e00240378bad239a2e7a004c40908fa002472b82250082081c831830904160adc5cf85371d6a0c1c88d805c80c3018450e8b8a80c3102420d87d90eb247a47d383b2804b018403880731796000c7538b3d1f6601d40128ba680eb2f2c0018a311f66322c0058c2480e7000c75e8b7e80e3000c2f78ea71ef61f643eb87590f9a47a47d38bf90ade02fc5dd406fa2761ac48d585ce80c301841e980ed013101867678098804b043427d80af02aa009423f8e330fb21f843f980610ee21dfc27e84ab019639240e589631b9e1ffa035c001180d011e2d5847f0812409479187d90fae0e341c587f31cc212ac6e086b90d6a18ea005c15b001501167bd87d91d622ee2005c10d09f63dec3ec87db0fc201843a9877f019a115402f8d65039610f40058047008a08bc19a8d6901c9018e0c190628037006c28780dc80b7004c15780130156033a014c3c700a639441e0878901e5005e2c585951ca20f7c864401397ba004c00b8063218600a4001824b006601bc317850917ca01a402d83c9023a07740358581041501be014800300e2018a014c0290066005c0098063030201cc126806900b60f2408e81eb03d201ac2c385810ac201bc6b040739d2a01b2031c0170026006c018862d0066399c836860300c501be039862f07f601ba039c6d3011e3f5439e81030dda287a035c05320920f043c487fa80630fec36781970912121c81b91128053000c0198017002601cc035824b218618bc1058fd500621484219802917f501ce2df8001000600cc00b80131cce41b412d860300c6006c126824b040e17b404c83810622097c51e8bfe80c709cc13a81810a121b4c1bd873d065e199c19d806280df1b645b3406b803618b41fd85b9000a151c29a8e8d032d00c628483c90302023c7ea837b0da6040c824842501f60cbc2c3855b0ce6371439e402984be0e7a00bd06b17ce300459f80171dca2ea200bc0130052005c41d801a805305e408f803100260c0431682b504961f042a08104803718cc00086308027006c009800100661bf46db8fad2186013479a820700ee01ec18c8a808027006c01480130dfa0f1c06880aa802702640148395005200d400d86fd00260fd44ed8ea5075a01bc5e490c9215a14dc224807303023e7425f806b00fe371407d407387ea42b486483c700a63b2c73c80550472156450f90cd1ac101be0418073003601bc3588029002600d437e89db075a0fd40c08e29016202f427284bd061236aa039c01b00de1ac40148013006a1bf44ed83ad07ea034a037c02900260fd40378073179243248568ff500a901ce037808100d901be00d8029002601bc4ed80aa80df060401a86fd13b60eb41fa80730d9201bc86784491d4a3ad4742820b0fc63c32037c0031c9a01bc20e87d916fe387c01a825f0baa148441c8075041501ce0c086fd157e38a406b807306b203048fb40d78dfa13ac3888705097e29fc4c68ac281a7060471480b1017a07bc03f80c19b9a03ea05ec6fd097e309c4c6813e81631ac437e84eb0e161c3c38084bf14fa2634560407381622ad2009c02900361bf403980130d6e000c68380ab878e014c05e881b239a103c1de80e923b1004e069801b0dfa00a400980c101ad004e001801b0dfa00a4055801280e70f2c068401381822ad4039850b03ca07bc8e6832f056a004a06bc3c71545034e00d80290dfa03044f040d18496150c2d38eeb1f8d030618486db0c8218fc31040ab89f20302014d06b17ba00a4603409f9fae399a014cbe7167e006c37e825f005602ac5ca80bb013e014c1e4824d1806103c019824b1ac6016c0ee81eb03a207a460080291cd2148479a8e1d0b4e3bac194409f80061d1c12f8d071a120604282809f005102ee3a38c04816307bc53f40ab805630ba049c18109164654183805d1f521df42e081db022501ce50781e51569006e8358c0b00e6287400d80730002024c41d8b77171a3dec3ec87c301563f0c59b40ab886618dc810409380e600045f3802b181210248778521146d01ce5ee8c0b0036024c05580cf00a6103c1e3803500e602d2055cc0718162cfc00d80ab17ce097c3a38fd90ebe38c46008485019e103c839840f00a6141c60283c9020609341df84711812158407540ab812602ac6779201171502ae6058093167e0dec00d850717ce) (ReplayFast.packedGroup 6 0x4554061875f07b20f6c7188e890ba100de01b803f807e002c00480310086097c7279154807f103c01f81c90022002c0048279014a009c11680310086097c090828722aa030c3ad835907ae13ac3a9805f021601140fc81fb031a067c0a588151779011610a8bca8087004459f403f801600240088279014a00c42e2800d0c5a009c116898912c2266c3bd840f007e09f412b91a713560f942e082eb00ce351c2358c28807f002c0048031002209e405285c5001a18b44c84027801a3012008c011004d003601f800d167d00fe01f8f45004d00461148010807f003401bc06d0016000c66f82290016000c5f280118016013c004400d819e009c1e2800d0022406405b8c08802300340058009004e00c409087590fb240948bb81111801003600580090062009c0069177004630242ae8c01012e30bc0088c0a801b00c400580090ae6054c064825f001a04843af8e311f62195429f87930006380c14182270282409a018c031013200dc0768031088500de005803100062f92018c031164628740058b148063002c004827900620e440058cef0062002c004827905f100c66038a1d006e00c401cc00b16ed00c6005800117e2002c0008023001209e401c8f7b0fb2436c81c87591b6e0134318808b20c600c4647403997d240e4022403780d6301c005800904f216e401383c50a760e941fb90e10bd636dc12d86d5069a00fc7828276804f002c5f34011882601ba005cadf006e004401c800b00fa00960c48b3e801700dc00880cf0006002c03f8043007212140058037000601fc0128011181201ec242802717962cfc0908b7904be1d644138fbf0fb21ac4219919d083e302c27591b68073009401c805d979601d4600401d88361f643e1801d180100e601b8279004a00440d78038804b009401b801100ba483c59f807d804e393c5bc405d804a000c005807f18120e4c02e407b87fa0b7a02ecb3f006e00440128505004e2de412f90111f7e1ac42198fd2804b01740058c09180200dc0088027004a04446018b3f222a101c0be843b00f62ea202ecc010016009c01b801118120174001807f17ea05f4021807d175210ec88a84f918161ba430f4043804e0e5c60283d51d6e1494116804322f215f203ec02700ba05f40018bf50016302473a91b50f861f648558ecd181501ee0d88fc480bb004401c8036804b009c0124039804e2cfc600802582422de412f875920223efc3ec849f083d00460088c0680172b7c005803704f2004401280a9081201f429080391d7e026c4e34025980e483c737802708123f140128c01070e0a449194025804e1024040400b95be002c2048011006e3dec3ec87590f862cfc0138b79015a38e48da8bb080170044005802515be024c7bd87d90eb2102403e8521167e009c2048d4116f22aec8868bb0804b00440058adf004e3dec3ec875908123f140128b3f202604ca012cf7b0fb20e1c0138759004a10248c18fc4804b00948098d4115ba303a012cb41168a0a4459c401195be00440c4805d00221024012807c80ef16e41a180048023004401b827900ee0be403d4077980210240138fc5087601dc0088b3e80ef479c5d4405d80f6004600880730091009629090e0802b0b4c184840280230124204807d0a423004772910d1751002e01b8025010604dc041803700120054055808500161b641d590fd0129002e564816701460ddc02e8d29049e15cc1cb83d500162c9c285808f136a1f643e18163002201dc14c8a8d0af6288a051cdaf163e3b945794015801200dc0418015014602ae0008084814702140c086d921fa03fc04acd29011e1f646c08ac4811f3dec20c8b2f09e62cd200ac0831d26020c01b8009002a023c1c38b0516062b3c1488acc802b020c01b8009012a00545678b2b1dca2bf200acb03002a3dec86f87d90a421d648cb80a315962b1c8168ad08147476c8e08af4812b0c9488687611fc5023e565837f165102165828ac8810700dc587406f8dd2186c304403797ba01bc0c4803680ff104c2078bfc80df00dc004806f00fe2cfa039c0731ef501fe58280011a52106c039d0dd0fb101be01b800900de2c141278003000201fc05180730ae6140c1fd8001090a009c1cb90df1ef61f647568d8121260f548b489bd0bae15ec2ba833f130a26e42078d9480ff0fec0008003090a141475687d91ef601ce78f8bfc80df01cc01b806f00d901ee0008b8c80e700240468b3e807732c40788c5e806f3a4c039803b001200dc694807b182a40cc3ec87c31dbe2ecc03f91e7183501fe3e18edf1766009c80e91c9183101ee694802700fe429c04187d90f8601ec1ce4083a0663d8c5e7407f9a52009c03f808501062eb4122917321f1021601380819ef63f143ed84330ea6461203fc027026900de6048081006e2f2c03ac0f1175100de03f80371e8601d471f407f88120214013807e810b02140478521227a301c01b84090006009c1c3901d05222fe45e0816b016606940d39126811f102403e4085848a00dc2048ea100f9020e2048027026a2ebc80e8bb081033cdc013840900ff28d47e240759b6e3eb41458aa480e7002401d802700ea01cc6078c1121be01ee29080391b4a16e404a407380e6009c80e8c0c80eb01cc122814280e71024608403b9d2600ea030d1b5184100ee6048409007600240138387167e))) (q (q (ReplayFast.packedGroup 5 0x3674980078022000c68780070012276c006805b07ea00d41e380531e4e2f2485690c900aa005c22490d1014e3ad41ad83c1001e031200bc3f51e4e43248fc8537002d004600180110032002478180070a9216e400240198082004200bc3c7006a005c85280fd058615ac0144017878200dc6c44011801a00446868007031200340088017199e1d8c12f8b7e802f00340088521000e00247f6844913b60fd401a820b0612365470480668023002402d800707ea42b486480550312029a007c3f5081e0b7405a82b90d560062006c00d001e002474d8243006a44848368309218e0db475a801f0172088c166400f8012001c1fa90ad219201540508026801b00244ed800780062fd40068011000e003c6074007800e0034008800f17a5001e003800d9dc20022003c00d0022003c03884fb006200241e3801b083a029c3ec9007002e1fcc219800709521bf4287802307d200e40a5815b1762037c5e140398fba28140b88c9080470f1c8038d4f00a639441de90d100450036008800f0072348c01c8011001e32cc01e815d007200240088031001a00241e38053081e0ef423880351ca2029c7658e7923da38dc8d1902f01b225c201ec03d007300241e38053081e0ef42358038807b0044004800d001e2e2a018c011006100e61fb8051012214ca01bc2c30661004600483c700a600d402d8d6f014208f47388e7905920b1c0148d891a8e4034817400f801e34a400885c500620d7c20e87d90fe6387c00d80a717be171400b800700120f1c8038433006e13bc66e401b8036002201bc5c500120f1c6a780170a42421400340318012009e01883c700a63c5c1218053006a081c07b82e7004d00c61e3809d1a9e0154803400f80620024006800e806300241e38053081e0ef42388e51001a00d41218f1701b614642a1856b040e0b0c013c30d025500462e2800904f200440188279004e004469485c500120f1c6a780170a42001c37e803d0a1e10743ec8e1f22d61ac429c804a804f004413c85c50012009c018c0a70037016400d4027802234a413c85c500120f1c8038433002e001c01e8c110d6e1f3c3ec8f2d0fe612b200bc009078e401c6a780530c5a005c2c08e53143e0f02011ca1f1ca50046004800d04f2003e0538009006a0f1c2078053077a11c476591ed1c6e0354817400d878e014c20783bd08d639441fc8d4f200e146433782d70c91002e0a8800a8013002456f400b881216ac04380470322003a004c00b001200c4006825f004604843ad87590ea61f64013822d050e360c7408f7b00be0b64063400d801a004401c400d807e0034005800900620f4c01b825f0242) (ReplayFast.packedGroup 4 0x2f7400384090016085400c90250fb21f0c00b816323560072005c00900063ca400c8073167d001e00d8019001a2f2c00480030142090c005800718022ea48168c0a801b2f2c00480031e5202841218007167e302c01590fd03021b6460182971b59001e3128f668007301c004800301120064003800d04f2029c0078069019d003e006800301760062006c003003202345ee4007800e00241bf80128017001c24980088007005c012801f00060e1c004800b001a003c067824d1812015c0df400f802e007c004805b014e01a4036400d804a3002005c0170012016c5e540038022002402d800f000e00345e58003004240943eb80071cde002c5dc400d8012016c05380690019007e00b8019004a007c0118b3f0012016c01380650075009e71987d90f86002429283990866018c02e4023804a005c00c80231a42002402d8525008a188c01680651755008e0128b40803f007c004805b196200242928045083e188c3ec802d0f860e64619843300c5007e004805b16d1006e004805b193500660038be6802f2cfc01780088023001c674400f800e3912001c003000e337a006c079000f002406783c7001a016c0298007001e029c2ac8f1701fa39e4178809e801f1044728856300a60f1c2ac803507f2353c80380f5020e0d5450f907109b1)) (q (ReplayFast.packedGroup 2 0x6000804900050006004800704f2016c00c8001000a3dec3ec87590f863e7c015800320720182000c00704f20024019800300023eb46db804d040e2cfc18b8f06800b001c00c82791ef61f643e180090066000c00085b91f5a36dc0268005040e14841cc800b08660c6418b8f4c8017000c00a8076800f) (ReplayFast.packedGroup 0 0x400190c30011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h71 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6141 u7 7) u44 44) u71 71) u108 108)
  have u89 := (R (R (R (R Z6142 u7 7) u44 44) u71 71) u108 108)
  have u59 := (R (R (R (R Z6143 u7 7) u44 44) u71 71) u108 108)
  have u123 := (R (R (R (R Z6144 u7 7) u44 44) u71 71) u108 108)
  have u40 := (R (R (R (R (R Z7145 u7 7) u44 44) u71 71) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z924 82),(R Z5161 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1957 u104 104),(R (R (R (R Z7152 u7 7) u44 44) u71 71) u108 108),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2840⟩,⟨⟨Z192,(R Z4084 u36 36),Z192,Z192⟩,⟨Z1212,(R Z5749 u56 56),Z1212,Z1212⟩,⟨(R u37 Z2290 37),(R (R Z7336 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R u91 Z554 91),Z4520,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6769,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2458 u44 44),Z7762,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3267⟩,⟨⟨(R u94 Z713 94),(R (R Z4780 u8 8) u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1652,Z7003,Z1652,Z1652⟩,Z2674,Z3477⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u91 Z982 91),Z5372,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2064,Z7173,Z2064,Z2064⟩,Z2896⟩,⟨⟨Z396,Z4180,Z396,Z396⟩,⟨(R Z1250 u86 86),(R (R Z5783 u36 36) u56 56),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2342,(R (R Z7446 u44 44) u108 108),Z2342,Z2342⟩,(R u121 Z3137 121)⟩,⟨⟨Z603,(R Z4584 u36 36),Z603,Z603⟩,⟨(R u94 Z1542 94),(R (R Z6864 u44 44) u108 108),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,(R (R Z7819 u44 44) u108 108),Z2541,Z2541⟩,Z3298⟩,⟨⟨Z757,(R (R Z4839 u8 8) u36 36),Z757,Z757⟩,⟨Z1749,(R (R Z7038 u7 7) u71 71),Z1749,Z1749⟩,Z2693,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3875,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1026 82),(R Z5463 u86 86),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z2139 u44 44),(R (R Z7231 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z460,Z4304,Z460,Z460⟩,⟨(R u91 Z1379 91),(R Z5870 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,Z7482,Z2380,Z2380⟩,(R Z3184 u30 30)⟩,⟨⟨(R Z665 u69 69),Z4668,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1571 27),(R (R Z6895 u7 7) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u82 Z2582 82),Z3315⟩,⟨⟨Z789,(R (R Z4867 u8 8) u36 36),Z789,Z789⟩,⟨Z1815,(R (R Z7064 u7 7) u71 71),Z1815,Z1815⟩,(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4004 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z5616 u36 36),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R Z2169 u108 108),(R (R Z7275 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z504,Z4416,Z504,Z504⟩,⟨(R u27 Z1404 27),(R (R Z6742 u7 7) u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,Z7735,Z2430,Z2430⟩,(R Z3232 u59 59)⟩,⟨⟨(R Z694 u30 30),(R Z4752 u8 8),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1629 u30 30),(R (R Z6925 u44 44) u108 108),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2630,Z3380⟩,⟨⟨Z816,(R (R Z4899 u8 8) u56 56),Z816,Z816⟩,⟨(R u101 Z1890 101),(R (R Z7114 u7 7) u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2796,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z5176,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R (R (R Z7156 u7 7) u44 44) u71 71) u108 108),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2853⟩,⟨⟨Z247,(R Z4108 u56 56),Z247,Z247⟩,⟨Z1232,(R (R Z5757 u36 36) u56 56),Z1232,Z1232⟩,⟨(R u101 Z2310 101),Z7360,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3100 u123 123)⟩,⟨⟨Z560,Z4536,Z560,Z560⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6781,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2477,(R (R Z7777 u44 44) u108 108),Z2477,Z2477⟩,Z3274⟩,⟨⟨(R u94 Z717 94),(R (R Z4795 u8 8) u56 56),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7018 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2679,Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R (R Z5378 u36 36) u56 56),Z1006,Z1006⟩,⟨(R u121 Z2100 121),Z7182,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2906 u104 104)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4216 u36 36),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1307,(R Z5788 u36 36),Z1307,Z1307⟩,⟨(R Z2351 u38 38),Z7455,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z613 u108 108),(R Z4608 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1549 94),Z6871,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2563 u18 18),(R (R Z7825 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3302⟩,⟨⟨(R Z771 u71 71),(R Z4852 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1761,(R (R (R (R Z7046 u7 7) u44 44) u71 71) u108 108),Z1761,Z1761⟩,Z2700,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1030 82),(R (R Z5484 u56 56) u86 86),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2148,Z7251,Z2148,Z2148⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z478,(R (R Z4332 u36 36) u86 86),Z478,Z478⟩,⟨(R u91 Z1388 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z7646,Z2389,Z2389⟩,(R u94 Z3194 94)⟩,⟨⟨(R Z670 u69 69),Z4688,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z6900 u7 7) u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u82 Z2586 82),Z3326⟩,⟨⟨(R Z801 u8 8),(R Z4876 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1854,(R (R Z7073 u7 7) u71 71),Z1854,Z1854⟩,Z2760,Z3639⟩⟩,⟨⟨⟨Z176,(R Z4024 u8 8),Z176,Z176⟩,⟨(R u85 Z1175 85),(R Z5689 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7279,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2977 121)⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨(R u91 Z1424 91),(R (R Z6747 u7 7) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,(R (R Z7748 u44 44) u108 108),Z2434,Z2434⟩,Z3245⟩,⟨⟨Z701,(R (R Z4758 u8 8) u36 36),Z701,Z701⟩,⟨(R u94 Z1635 94),(R (R Z6939 u44 44) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R Z2641 u123 123),Z3433⟩,⟨⟨Z820,(R Z4903 u8 8),Z820,Z820⟩,⟨(R u101 Z1895 101),(R (R Z7131 u7 7) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2803 u86 86),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z5191,Z936,Z936⟩,⟨(R u101 Z1996 101),(R (R Z7161 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2857⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4132 u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1236,(R Z5773 u36 36),Z1236,Z1236⟩,⟨(R u101 Z2317 101),Z7389,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3105⟩,⟨⟨Z582,Z4552,Z582,Z582⟩,⟨(R u94 Z1527 94),Z6824,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7781 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3283⟩,⟨⟨Z727,(R (R (R Z4809 u8 8) u56 56) u86 86),Z727,Z727⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7022,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2684,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u18 18),Z5401,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2112,Z7192,Z2112,Z2112⟩,(R Z2910 u104 104)⟩,⟨⟨(R u65 Z434 65),Z4244,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z5839 u56 56),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2366,(R (R Z7470 u44 44) u108 108),Z2366,Z2366⟩,Z3158⟩,⟨⟨(R Z617 u108 108),Z4640,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1554 27),Z6877,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2571 82),(R (R Z7831 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3307⟩,⟨⟨(R Z775 u71 71),(R Z4858 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1786 u36 36),(R (R Z7050 u7 7) u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u37 Z2714 37),Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3934 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R Z5506 u86 86),Z1035,Z1035⟩,⟨Z2161,Z7256,Z2161,Z2161⟩,(R u57 Z2949 57)⟩,⟨⟨Z485,Z4372,Z485,Z485⟩,⟨(R u27 Z1395 27),Z6730,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,Z7654,Z2411,Z2411⟩,(R u94 Z3199 94)⟩,⟨⟨Z675,(R Z4712 u56 56),Z675,Z675⟩,⟨(R u91 Z1592 91),Z6908,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2600,Z3352⟩,⟨⟨Z808,(R Z4886 u8 8),Z808,Z808⟩,⟨(R Z1867 u104 104),(R (R Z7078 u7 7) u71 71),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2776 u38 38) u56 56),Z3645⟩⟩,⟨⟨⟨Z184,(R (R Z4035 u8 8) u56 56),Z184,Z184⟩,⟨Z1183,(R Z5715 u36 36),Z1183,Z1183⟩,⟨Z2214,Z7286,Z2214,Z2214⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z518 27),Z4472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z6754,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,(R (R Z7752 u44 44) u108 108),Z2439,Z2439⟩,Z3257⟩,⟨⟨(R u94 Z705 94),(R (R Z4764 u8 8) u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1643 94),Z6973,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2646 u123 123),Z3443⟩,⟨⟨Z824,Z5081,Z824,Z824⟩,⟨(R u101 Z1901 101),(R (R Z7135 u7 7) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2821,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5297,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z7168 u7 7) u71 71),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,Z2889⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4152 u36 36),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1246,(R Z5778 u36 36),Z1246,Z1246⟩,⟨Z2329,Z7425,Z2329,Z2329⟩,(R u57 Z3112 57)⟩,⟨⟨Z592,(R Z4568 u36 36),Z592,Z592⟩,⟨(R u94 Z1533 94),Z6843,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2516 121),Z7787,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3294⟩,⟨⟨(R Z749 u7 7),(R Z4819 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7027,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2688,Z3566⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3866,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1018 82),(R (R Z5427 u56 56) u86 86),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2134,Z7199,Z2134,Z2134⟩,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z447 65),Z4272,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1352 94),Z5850,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2376,Z7475,Z2376,Z2376⟩,Z3175⟩,⟨⟨Z643,(R Z4657 u56 56),Z643,Z643⟩,⟨(R u27 Z1564 27),(R (R Z6885 u7 7) u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,Z7839,Z2578,Z2578⟩,Z3311⟩,⟨⟨Z780,(R (R Z4863 u8 8) u36 36),Z780,Z780⟩,⟨Z1811,(R (R Z7058 u7 7) u71 71),Z1811,Z1811⟩,(R u101 (R u85 Z2736 85) 101),Z3615⟩⟩,⟨⟨⟨Z141,(R Z3988 u8 8),Z141,Z141⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z5548 u36 36),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R Z2165 u108 108),Z7264,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z498,Z4400,Z498,Z498⟩,⟨(R u27 Z1400 27),(R (R Z6736 u7 7) u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z7672 u44 44) u108 108),Z2418,Z2418⟩,(R u94 Z3204 94)⟩,⟨⟨Z682,Z4728,Z682,Z682⟩,⟨Z1606,Z6916,Z1606,Z1606⟩,Z2621,Z3373⟩,⟨⟨Z812,(R Z4891 u8 8),Z812,Z812⟩,⟨(R u37 Z1880 37),(R (R Z7108 u7 7) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2784,Z3690⟩⟩,⟨⟨⟨Z188,(R Z4048 u8 8),Z188,Z188⟩,⟨Z1201,Z5736,Z1201,Z1201⟩,⟨(R Z2222 u123 123),Z7301,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R u91 Z544 91),(R Z4500 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,Z6760,Z1447,Z1447⟩,⟨(R u40 Z2449 40),Z7756,(R u40 Z2449 40),(R u40 Z2449 40)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u94 Z709 94),(R (R Z4774 u8 8) u36 36),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1647 94),Z6995,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2656,Z3462⟩,⟨⟨Z828,(R Z5111 u56 56),Z828,Z828⟩,⟨(R u101 Z1938 101),(R (R Z7141 u7 7) u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2831 u56 56),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z925 82),Z5172,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1958,(R (R (R (R Z7153 u7 7) u44 44) u71 71) u108 108),Z1958,Z1958⟩,Z2841⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨(R (R Z1224 u8 8) u56 56),Z5750,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),Z7353,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3089⟩,⟨⟨(R u91 Z555 91),Z4524,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1476 94),(R (R Z6772 u44 44) u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2464,Z7763,Z2464,Z2464⟩,Z3268⟩,⟨⟨(R u94 Z714 94),(R Z4783 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1657,Z7005,Z1657,Z1657⟩,Z2675,Z3508⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u81 81),(R Z5375 u36 36),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 Z2067 57),Z7178,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2898⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4184,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R Z1251 u86 86),(R (R Z5784 u36 36) u56 56),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2345,Z7447,Z2345,Z2345⟩,(R u121 Z3138 121)⟩,⟨⟨Z605,(R Z4588 u36 36),Z605,Z605⟩,⟨(R u94 Z1545 94),(R (R Z6866 u44 44) u108 108),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2544,(R (R Z7820 u44 44) u108 108),Z2544,Z2544⟩,Z3299⟩,⟨⟨Z760,(R Z4842 u8 8),Z760,Z760⟩,⟨Z1752,(R (R Z7041 u7 7) u71 71),Z1752,Z1752⟩,Z2695,Z3574⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R u82 Z1027 82),(R (R Z5466 u36 36) u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2140 u44 44),Z7232,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z471,Z4308,Z471,Z471⟩,⟨(R u91 Z1380 91),(R Z5871 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,Z7484,Z2381,Z2381⟩,Z3187⟩,⟨⟨(R Z666 u69 69),Z4672,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1572 27),(R (R Z6897 u7 7) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u82 Z2583 82),Z3316⟩,⟨⟨Z793,(R Z4869 u8 8),Z793,Z793⟩,⟨Z1817,(R (R Z7065 u7 7) u71 71),Z1817,Z1817⟩,(R u101 (R u85 Z2746 85) 101),Z3633⟩⟩,⟨⟨⟨Z172,(R Z4008 u8 8),Z172,Z172⟩,⟨Z1148,(R Z5634 u56 56),Z1148,Z1148⟩,⟨Z2170,(R (R Z7276 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨(R u91 Z1421 91),(R (R Z6744 u7 7) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,Z7736,Z2431,Z2431⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z695 u30 30),(R (R Z4753 u8 8) u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1630 u30 30),Z6926,(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2632,Z3413⟩,⟨⟨Z817,(R (R Z4900 u8 8) u56 56),Z817,Z817⟩,⟨(R u101 Z1891 101),(R (R Z7116 u7 7) u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2800,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),Z5177,(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7157 u7 7) u44 44) u71 71) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2854⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4112,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1233,(R (R Z5770 u36 36) u56 56),Z1233,Z1233⟩,⟨(R u101 Z2311 101),Z7366,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z565,(R Z4540 u56 56),Z565,Z565⟩,⟨(R u94 Z1483 94),Z6783,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7778 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z719,(R (R (R Z4803 u8 8) u36 36) u86 86),Z719,Z719⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7019 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2680,Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R Z5379 u36 36),Z1007,Z1007⟩,⟨(R u121 Z2102 121),Z7184,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2907⟩,⟨⟨(R Z405 u104 104),Z4228,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),(R Z5798 u56 56),(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,⟨(R Z2353 u38 38),Z7460,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z614 u108 108),Z4612,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6872,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2565 u18 18),(R (R Z7826 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3303⟩,⟨⟨(R Z772 u71 71),(R (R Z4855 u8 8) u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1762,(R (R Z7047 u7 7) u71 71),Z1762,Z1762⟩,(R u37 Z2703 37),Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1031 82),(R (R Z5490 u56 56) u86 86),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2150,Z7253,Z2150,Z2150⟩,Z2946⟩,⟨⟨Z480,(R Z4336 u86 86),Z480,Z480⟩,⟨(R u91 Z1390 91),Z6725,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z7647,Z2392,Z2392⟩,Z3195⟩,⟨⟨Z671,(R Z4696 u56 56),Z671,Z671⟩,⟨(R u91 Z1586 91),Z6901,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u82 Z2587 82),Z3337⟩,⟨⟨(R Z803 u8 8),(R Z4877 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1860,(R (R (R (R Z7075 u7 7) u44 44) u71 71) u108 108),Z1860,Z1860⟩,Z2762,Z3641⟩⟩,⟨⟨⟨Z178,(R Z4028 u8 8),Z178,Z178⟩,⟨(R u85 Z1176 85),(R Z5710 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2207,Z7280,Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨Z510,(R Z4456 u56 56),Z510,Z510⟩,⟨(R u91 Z1425 91),Z6748,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R (R Z7749 u44 44) u108 108),Z2435,Z2435⟩,Z3246⟩,⟨⟨Z702,(R Z4759 u8 8),Z702,Z702⟩,⟨(R u94 Z1636 94),Z6940,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R Z2642 u123 123),Z3437⟩,⟨⟨Z821,(R (R Z4962 u56 56) u86 86),Z821,Z821⟩,⟨(R u101 Z1896 101),(R (R Z7132 u7 7) u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2804 u86 86),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R (R Z5273 u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1998 101),(R (R Z7162 u7 7) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2858⟩,⟨⟨(R Z295 u69 69),Z4140,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1237,(R Z5774 u36 36),Z1237,Z1237⟩,⟨(R u101 Z2320 101),Z7391,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z588 u44 44),(R Z4556 u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1529 94),Z6839,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7782,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3291⟩,⟨⟨Z728,(R (R Z4810 u8 8) u86 86),Z728,Z728⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7023,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2685,Z3550⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3862,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1013 u18 18),(R Z5408 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2117,(R (R Z7195 u44 44) u108 108),Z2117,Z2117⟩,(R Z2911 u104 104)⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1347 82),(R Z5847 u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2367,(R (R Z7471 u44 44) u108 108),Z2367,Z2367⟩,Z3160⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u27 Z1558 27),Z6879,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z7833,Z2573,Z2573⟩,Z3308⟩,⟨⟨(R Z776 u71 71),(R (R Z4859 u8 8) u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1787 u36 36),(R (R Z7051 u7 7) u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2729 101),Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,(R Z5507 u86 86),Z1040,Z1040⟩,⟨Z2162,(R (R Z7258 u44 44) u108 108),Z2162,Z2162⟩,(R u57 Z2950 57)⟩,⟨⟨Z488,Z4380,Z488,Z488⟩,⟨(R u27 Z1397 27),(R (R Z6731 u7 7) u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z7655,Z2414,Z2414⟩,(R u94 Z3200 94)⟩,⟨⟨Z676,(R Z4716 u56 56),Z676,Z676⟩,⟨(R u91 Z1596 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2604,Z3353⟩,⟨⟨Z809,(R Z4887 u8 8),Z809,Z809⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7079 u7 7) u71 71),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z2777 u38 38) u56 56),Z3661⟩⟩,⟨⟨⟨Z185,(R (R Z4036 u8 8) u56 56),Z185,Z185⟩,⟨(R u85 Z1187 85),(R Z5716 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7287,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z522 27),(R Z4476 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u40 Z2443 40),(R (R Z7753 u44 44) u108 108),(R u40 Z2443 40),(R u40 Z2443 40)⟩,(R Z3258 u123 123)⟩,⟨⟨Z706,(R Z4765 u8 8),Z706,Z706⟩,⟨(R u94 Z1644 94),(R (R Z6975 u44 44) u108 108),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2647,Z3446⟩,⟨⟨Z825,(R Z5084 u56 56),Z825,Z825⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7136 u7 7) u71 71),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2824,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R (R Z5323 u56 56) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z7170 u7 7) u71 71),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,Z2890⟩,⟨⟨Z390,Z4156,Z390,Z390⟩,⟨Z1247,(R (R Z5779 u36 36) u56 56),Z1247,Z1247⟩,⟨Z2335,(R (R Z7427 u44 44) u108 108),Z2335,Z2335⟩,(R u57 Z3118 57)⟩,⟨⟨Z593,(R Z4572 u36 36),Z593,Z593⟩,⟨(R u94 Z1536 94),(R (R Z6849 u44 44) u108 108),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2519 121),Z7790,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3295⟩,⟨⟨Z751,(R (R Z4822 u8 8) u56 56),Z751,Z751⟩,⟨(R (R Z1734 u36 36) u38 38),Z7030,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2690,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1019 82),(R (R Z5460 u56 56) u86 86),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2135,Z7201,Z2135,Z2135⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u65 Z450 65),(R Z4276 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1363 27),Z5851,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2377,Z7476,Z2377,Z2377⟩,(R Z3180 u30 30)⟩,⟨⟨Z644,(R Z4659 u56 56),Z644,Z644⟩,⟨(R u27 Z1565 27),(R (R Z6891 u7 7) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2579,Z7841,Z2579,Z2579⟩,Z3312⟩,⟨⟨Z783,(R (R (R Z4864 u8 8) u36 36) u56 56),Z783,Z783⟩,⟨Z1812,(R (R Z7059 u7 7) u71 71),Z1812,Z1812⟩,(R u101 Z2738 101),Z3616⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3992 u8 8) u86 86),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R Z5550 u36 36),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z2166 u108 108),(R (R Z7272 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z499,Z4404,Z499,Z499⟩,⟨(R u27 Z1401 27),(R (R Z6738 u7 7) u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,Z7673,Z2420,Z2420⟩,Z3205⟩,⟨⟨Z684,Z4732,Z684,Z684⟩,⟨Z1626,Z6917,Z1626,Z1626⟩,Z2623,Z3375⟩,⟨⟨Z813,(R Z4892 u8 8),Z813,Z813⟩,⟨(R u37 Z1881 37),(R (R Z7109 u7 7) u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2790,Z3691⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,⟨Z1202,Z5737,Z1202,Z1202⟩,⟨Z2276,Z7303,Z2276,Z2276⟩,(R Z3074 u59 59)⟩,⟨⟨(R u91 Z546 91),Z4504,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z6761,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨(R u40 Z2450 40),Z7757,(R u40 Z2450 40),(R u40 Z2450 40)⟩,(R Z3263 u123 123)⟩,⟨⟨Z710,(R Z4776 u8 8),Z710,Z710⟩,⟨(R u94 Z1648 94),Z6997,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2662,Z3465⟩,⟨⟨Z829,(R Z5144 u56 56),Z829,Z829⟩,⟨(R u101 Z1939 101),(R (R Z7142 u7 7) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2834,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z929 82),(R Z5174 u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R (R (R Z7154 u7 7) u44 44) u71 71) u108 108),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2842⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4096,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5751,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z7358,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3096⟩,⟨⟨(R u91 Z557 91),Z4528,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1477 94),Z6775,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2465,Z7765,Z2465,Z2465⟩,Z3270⟩,⟨⟨Z715,(R (R Z4789 u8 8) u36 36),Z715,Z715⟩,⟨Z1659,Z7008,Z1659,Z1659⟩,Z2677,Z3509⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5376 u36 36),Z989,Z989⟩,⟨(R u121 Z2093 121),Z7179,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2900⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4188,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1252,(R (R Z5785 u36 36) u56 56),Z1252,Z1252⟩,⟨Z2348,Z7448,Z2348,Z2348⟩,(R u121 Z3142 121)⟩,⟨⟨Z608,Z4596,Z608,Z608⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z6868 u44 44) u108 108),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2553,(R (R Z7821 u44 44) u108 108),Z2553,Z2553⟩,Z3300⟩,⟨⟨Z763,(R Z4843 u8 8),Z763,Z763⟩,⟨Z1759,(R (R Z7043 u7 7) u71 71),Z1759,Z1759⟩,Z2696,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1028 82),(R (R Z5472 u36 36) u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2141 u44 44),Z7248,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z472,(R Z4320 u86 86),Z472,Z472⟩,⟨(R u91 Z1381 91),(R (R Z6713 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z7643,Z2382,Z2382⟩,(R u94 Z3188 94)⟩,⟨⟨(R Z668 u69 69),(R Z4680 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z6898 u7 7) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2584,Z3317⟩,⟨⟨Z796,(R Z4870 u8 8),Z796,Z796⟩,⟨Z1847,(R (R Z7066 u7 7) u71 71),Z1847,Z1847⟩,Z2753,Z3635⟩⟩,⟨⟨⟨Z173,(R (R Z4012 u8 8) u36 36),Z173,Z173⟩,⟨Z1157,(R Z5647 u56 56),Z1157,Z1157⟩,⟨Z2181,(R (R Z7277 u44 44) u108 108),Z2181,Z2181⟩,(R u121 Z2975 121)⟩,⟨⟨Z507,(R Z4432 u36 36),Z507,Z507⟩,⟨(R u91 Z1422 91),(R (R Z6745 u7 7) u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,Z7737,Z2432,Z2432⟩,(R Z3234 u59 59)⟩,⟨⟨Z698,(R Z4755 u8 8),Z698,Z698⟩,⟨(R Z1632 u30 30),Z6931,(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2636,Z3417⟩,⟨⟨Z818,(R Z4901 u8 8),Z818,Z818⟩,⟨(R u101 Z1892 101),(R (R Z7128 u7 7) u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2801 u86 86),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z5187 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u37 Z1972 37),(R (R Z7159 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2855⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4116,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1234,(R Z5771 u36 36),Z1234,Z1234⟩,⟨(R u101 Z2313 101),(R (R Z7377 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z576,Z4544,Z576,Z576⟩,⟨(R u85 Z1487 85),Z6789,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7779 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3277⟩,⟨⟨Z724,(R (R Z4804 u8 8) u86 86),Z724,Z724⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7020 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2681,Z3530⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,(R Z5381 u36 36),Z1008,Z1008⟩,⟨(R u121 Z2106 121),Z7187,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2908 u104 104)⟩,⟨⟨Z406,Z4232,Z406,Z406⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z5812 u56 56),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R Z2355 u38 38),(R (R Z7468 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z615 u108 108),Z4616,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6873,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2568,(R (R Z7829 u44 44) u108 108),Z2568,Z2568⟩,Z3304⟩,⟨⟨Z773,(R Z4856 u8 8),Z773,Z773⟩,⟨Z1763,(R (R Z7048 u7 7) u71 71),Z1763,Z1763⟩,(R u37 Z2706 37),Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1032,(R (R Z5499 u56 56) u86 86),Z1032,Z1032⟩,⟨Z2152,Z7254,Z2152,Z2152⟩,(R u57 Z2947 57)⟩,⟨⟨Z481,(R Z4360 u86 86),Z481,Z481⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6728,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2401,Z7648,Z2401,Z2401⟩,(R u94 Z3197 94)⟩,⟨⟨Z672,Z4700,Z672,Z672⟩,⟨(R u91 Z1590 91),Z6902,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2588,Z3339⟩,⟨⟨Z805,(R Z4882 u8 8),Z805,Z805⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7076 u7 7) u71 71),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2771,Z3642⟩⟩,⟨⟨⟨Z181,(R Z4032 u8 8),Z181,Z181⟩,⟨(R u85 Z1178 85),(R (R Z5713 u36 36) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2209,Z7282,Z2209,Z2209⟩,(R u121 Z2979 121)⟩,⟨⟨Z511,Z4460,Z511,Z511⟩,⟨(R u91 Z1426 91),Z6749,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u40 Z2437 40),(R (R Z7750 u44 44) u108 108),(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3247⟩,⟨⟨(R u94 Z703 94),(R Z4761 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1640,Z6941,Z1640,Z1640⟩,(R Z2644 u123 123),Z3439⟩,⟨⟨Z822,(R (R Z5017 u36 36) u56 56),Z822,Z822⟩,⟨(R u101 Z1898 101),(R (R Z7133 u7 7) u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2805 u86 86),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z5295,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7165 u7 7) u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,Z2886⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4144,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1244,(R (R Z5775 u36 36) u56 56),Z1244,Z1244⟩,⟨(R u101 Z2322 101),Z7392,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z589 u44 44),(R Z4560 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1530 94),(R (R Z6841 u44 44) u108 108),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u57 Z2490 57),Z7783,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3292⟩,⟨⟨(R Z745 u7 7),(R (R Z4811 u8 8) u86 86),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7024,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2686,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1014,Z5415,Z1014,Z1014⟩,⟨Z2122,Z7196,Z2122,Z2122⟩,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R Z5848 u56 56),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2368,(R (R Z7473 u44 44) u108 108),Z2368,Z2368⟩,Z3166⟩,⟨⟨Z640,Z4652,Z640,Z640⟩,⟨(R u27 Z1559 27),Z6883,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2574 82),Z7836,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3309⟩,⟨⟨Z777,(R (R Z4861 u8 8) u36 36),Z777,Z777⟩,⟨(R Z1788 u36 36),(R (R Z7052 u7 7) u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 Z2732 101),Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R Z5508 u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨Z2163,Z7259,Z2163,Z2163⟩,(R u57 Z2951 57)⟩,⟨⟨Z489,(R Z4384 u36 36),Z489,Z489⟩,⟨(R u27 Z1398 27),(R (R Z6732 u7 7) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z7656,Z2415,Z2415⟩,(R u94 Z3202 94)⟩,⟨⟨Z678,(R Z4720 u56 56),Z678,Z678⟩,⟨(R u91 Z1597 91),Z6911,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2616 u59 59),Z3359⟩,⟨⟨Z810,(R Z4888 u8 8),Z810,Z810⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7080 u7 7) u71 71),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2779 u38 38) u56 56),Z3663⟩⟩,⟨⟨⟨Z186,(R Z4040 u8 8),Z186,Z186⟩,⟨(R u85 Z1189 85),(R Z5734 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7297,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2998⟩,⟨⟨(R u27 Z531 27),Z4480,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z6758,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u40 Z2444 40),Z7754,(R u40 Z2444 40),(R u40 Z2444 40)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u94 Z707 94),(R Z4766 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1645 94),Z6992,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2649,Z3456⟩,⟨⟨Z826,(R (R Z5098 u56 56) u86 86),Z826,Z826⟩,⟨(R u101 Z1936 101),(R (R (R (R Z7138 u7 7) u44 44) u71 71) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2829 u56 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z5366,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z7171 u7 7) u71 71),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,Z2892⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,⟨(R Z1248 u86 86),(R Z5780 u36 36),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2336,Z7428,Z2336,Z2336⟩,(R u121 Z3132 121)⟩,⟨⟨Z596,(R (R Z4576 u36 36) u56 56),Z596,Z596⟩,⟨(R u94 Z1538 94),Z6855,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2525 121),Z7793,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3296⟩,⟨⟨Z753,(R (R Z4828 u8 8) u36 36),Z753,Z753⟩,⟨(R (R Z1735 u36 36) u38 38),Z7033,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2691,Z3569⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3873,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1021,(R Z5461 u86 86),Z1021,Z1021⟩,⟨Z2136,Z7228,Z2136,Z2136⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z455 u89 89),Z4292,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1372 27),Z5852,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2378,Z7477,Z2378,Z2378⟩,(R Z3181 u30 30)⟩,⟨⟨Z647,(R Z4660 u56 56),Z647,Z647⟩,⟨(R u27 Z1566 27),(R (R Z6892 u7 7) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2580 82),Z7846,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3313⟩,⟨⟨Z784,(R (R Z4865 u8 8) u36 36),Z784,Z784⟩,⟨Z1813,(R (R (R (R Z7061 u7 7) u44 44) u71 71) u108 108),Z1813,Z1813⟩,(R u101 Z2740 101),Z3619⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3996 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5568 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z2167 u108 108),(R (R Z7273 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z500,(R Z4408 u56 56),Z500,Z500⟩,⟨(R u27 Z1402 27),(R (R Z6739 u7 7) u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z7680,Z2427,Z2427⟩,Z3211⟩,⟨⟨Z686,(R (R Z4741 u8 8) u36 36),Z686,Z686⟩,⟨(R Z1627 u30 30),Z6922,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2626,Z3376⟩,⟨⟨Z814,(R (R Z4894 u8 8) u56 56),Z814,Z814⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7111 u7 7) u44 44) u71 71) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2791,Z3692⟩⟩,⟨⟨⟨Z190,Z4072,Z190,Z190⟩,⟨Z1203,(R Z5747 u56 56),Z1203,Z1203⟩,⟨(R u37 Z2278 37),Z7333,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u91 Z548 91),Z4508,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1470 u25 25) u30 30),Z6762,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2451,Z7758,Z2451,Z2451⟩,Z3264⟩,⟨⟨(R u94 Z711 94),(R Z4777 u8 8),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1649,Z7000,Z1649,Z1649⟩,(R (R Z2670 u36 36) u56 56),Z3469⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R (R Z5153 u36 36) u56 56),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨(R u101 Z1940 101),(R (R Z7143 u7 7) u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2837,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u82 (R Z930 u81 81) 82) u86 86),Z5175,(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R (R (R Z7155 u7 7) u44 44) u71 71) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2850⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4100,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5752,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z7359,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u91 Z558 91),Z4532,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6778,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2471,(R (R Z7776 u44 44) u108 108),Z2471,Z2471⟩,Z3271⟩,⟨⟨(R u94 Z716 94),(R Z4792 u8 8),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7016 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2678,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R Z5377 u36 36),Z995,Z995⟩,⟨(R u121 Z2096 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2903⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4212,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R Z1253 u86 86),(R Z5787 u36 36),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2350 u38 38),Z7449,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z612,Z4600,Z612,Z612⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6869,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2555,(R (R Z7822 u44 44) u108 108),Z2555,Z2555⟩,Z3301⟩,⟨⟨Z766,(R (R Z4849 u8 8) u36 36),Z766,Z766⟩,⟨Z1760,(R (R Z7044 u7 7) u71 71),Z1760,Z1760⟩,Z2699,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1029 82),(R (R Z5477 u56 56) u86 86),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2143 u44 44),(R (R Z7250 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z475,(R Z4328 u86 86),Z475,Z475⟩,⟨(R u91 Z1387 91),Z6714,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z7645 u44 44) u108 108),Z2388,Z2388⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z669 u69 69),Z4684,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1584 91),(R (R Z6899 u7 7) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u82 Z2585 82),Z3322⟩,⟨⟨(R Z799 u8 8),(R Z4874 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1848,(R (R Z7072 u7 7) u71 71),Z1848,Z1848⟩,Z2758,Z3637⟩⟩,⟨⟨⟨Z175,(R Z4016 u8 8),Z175,Z175⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z5671 u36 36),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7278,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2976 121)⟩,⟨⟨Z508,Z4436,Z508,Z508⟩,⟨(R u91 Z1423 91),(R (R Z6746 u7 7) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z7740,Z2433,Z2433⟩,Z3239⟩,⟨⟨(R u94 Z700 94),(R Z4757 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1634 94),Z6936,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2639,Z3432⟩,⟨⟨Z819,(R Z4902 u8 8),Z819,Z819⟩,⟨(R u101 Z1894 101),(R (R (R (R Z7130 u7 7) u44 44) u71 71) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2802 u86 86),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u86 86),(R Z5188 u56 56),(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R u101 Z1995 101),(R (R Z7160 u7 7) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2856⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4124,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1235,(R Z5772 u36 36),Z1235,Z1235⟩,⟨(R u101 Z2316 101),Z7385,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨(R u85 Z1493 85),(R (R Z6822 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2485 u104 104),(R (R Z7780 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3280⟩,⟨⟨Z725,(R (R Z4806 u8 8) u86 86),Z725,Z725⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7021 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2682,Z3539⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,(R Z5399 u56 56),Z1009,Z1009⟩,⟨(R u121 Z2109 121),Z7190,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u1 Z411 1),(R Z4240 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1332 u18 18) u25 25) u30 30),(R Z5819 u56 56),(R (R (R Z1332 u18 18) u25 25) u30 30),(R (R (R Z1332 u18 18) u25 25) u30 30)⟩,⟨Z2358,(R (R Z7469 u44 44) u108 108),Z2358,Z2358⟩,Z3155⟩,⟨⟨(R Z616 u108 108),(R Z4636 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6876,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2570,(R (R Z7830 u44 44) u108 108),Z2570,Z2570⟩,Z3305⟩,⟨⟨(R Z774 u71 71),(R Z4857 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1765,(R (R Z7049 u7 7) u71 71),Z1765,Z1765⟩,(R u37 Z2708 37),Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,(R (R Z5503 u56 56) u86 86),Z1034,Z1034⟩,⟨Z2160,Z7255,Z2160,Z2160⟩,(R u57 Z2948 57)⟩,⟨⟨Z483,(R Z4364 u86 86),Z483,Z483⟩,⟨Z1394,Z6729,Z1394,Z1394⟩,⟨Z2406,(R (R Z7653 u44 44) u108 108),Z2406,Z2406⟩,Z3198⟩,⟨⟨Z673,Z4704,Z673,Z673⟩,⟨(R u91 Z1591 91),Z6907,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2594,Z3341⟩,⟨⟨Z807,(R (R Z4885 u8 8) u56 56),Z807,Z807⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7077 u7 7) u71 71),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R Z2774 u38 38) u56 56),Z3644⟩⟩,⟨⟨⟨Z182,(R (R Z4033 u8 8) u56 56),Z182,Z182⟩,⟨Z1181,(R Z5714 u36 36),Z1181,Z1181⟩,⟨Z2211,Z7283,Z2211,Z2211⟩,(R u121 Z2980 121)⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨(R u91 Z1427 91),Z6752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R (R Z7751 u44 44) u108 108),Z2438,Z2438⟩,Z3251⟩,⟨⟨Z704,(R Z4762 u8 8),Z704,Z704⟩,⟨Z1642,Z6942,Z1642,Z1642⟩,(R Z2645 u123 123),Z3441⟩,⟨⟨Z823,(R Z5038 u56 56),Z823,Z823⟩,⟨(R u101 Z1899 101),(R (R Z7134 u7 7) u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2806,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z5296,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R Z7167 u7 7) u71 71),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,Z2887⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4148,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1245,(R Z5776 u36 36),Z1245,Z1245⟩,⟨Z2325,Z7424,Z2325,Z2325⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z590 u44 44),(R Z4564 u36 36),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1532 94),Z6842,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u57 Z2503 57),Z7786,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3293⟩,⟨⟨Z747,(R (R Z4816 u8 8) u36 36),Z747,Z747⟩,⟨Z1712,Z7026,Z1712,Z1712⟩,Z2687,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1016 82),Z5417,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2124,Z7198,Z2124,Z2124⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z443 65),Z4260,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z5849 u56 56),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2369,Z7474,Z2369,Z2369⟩,Z3172⟩,⟨⟨Z642,Z4656,Z642,Z642⟩,⟨(R u27 Z1560 27),(R (R Z6884 u7 7) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2577 82),Z7837,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3310⟩,⟨⟨Z778,(R (R Z4862 u8 8) u36 36),Z778,Z778⟩,⟨Z1799,(R (R Z7053 u7 7) u71 71),Z1799,Z1799⟩,(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R Z5544 u36 36),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z2164 u108 108),Z7261,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z492,Z4396,Z492,Z492⟩,⟨(R u27 Z1399 27),(R (R Z6733 u7 7) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,(R (R Z7667 u44 44) u108 108),Z2416,Z2416⟩,(R u94 Z3203 94)⟩,⟨⟨Z680,Z4724,Z680,Z680⟩,⟨(R u91 Z1598 91),Z6913,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2618 u59 59),Z3372⟩,⟨⟨Z811,(R (R Z4890 u8 8) u56 56),Z811,Z811⟩,⟨(R u37 Z1879 37),(R (R Z7081 u7 7) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2781,Z3689⟩⟩,⟨⟨⟨Z187,(R Z4044 u8 8),Z187,Z187⟩,⟨(R Z1199 u71 71),Z5735,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7300 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3070⟩,⟨⟨(R u91 Z541 91),Z4488,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,Z6759,Z1446,Z1446⟩,⟨Z2445,Z7755,Z2445,Z2445⟩,(R Z3260 u123 123)⟩,⟨⟨Z708,(R Z4767 u8 8),Z708,Z708⟩,⟨(R u94 Z1646 94),(R (R Z6994 u44 44) u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2651,Z3460⟩,⟨⟨Z827,Z5108,Z827,Z827⟩,⟨(R u101 Z1937 101),(R (R Z7139 u7 7) u71 71),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2830 u56 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3833,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z980 91),Z5370,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z7172 u7 7) u71 71),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,Z2894⟩,⟨⟨Z393,(R Z4176 u56 56),Z393,Z393⟩,⟨(R Z1249 u86 86),(R Z5782 u36 36),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2341,Z7429,Z2341,Z2341⟩,(R u121 Z3136 121)⟩,⟨⟨Z602,(R Z4580 u36 36),Z602,Z602⟩,⟨(R u94 Z1539 94),(R (R Z6863 u44 44) u108 108),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2537 u81 81),(R (R Z7818 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3297⟩,⟨⟨Z754,(R Z4831 u8 8),Z754,Z754⟩,⟨(R Z1737 u38 38),(R (R Z7037 u7 7) u71 71),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2692,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z5462 u86 86),Z1025,Z1025⟩,⟨(R Z2138 u44 44),Z7229,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z459,(R Z4300 u56 56),Z459,Z459⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5869 u56 56),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2379,Z7478,Z2379,Z2379⟩,(R Z3182 u30 30)⟩,⟨⟨Z650,Z4664,Z650,Z650⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6894 u7 7) u44 44) u71 71) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2581,Z3314⟩,⟨⟨Z787,(R (R Z4866 u8 8) u36 36),Z787,Z787⟩,⟨Z1814,(R (R Z7062 u7 7) u71 71),Z1814,Z1814⟩,(R u101 (R u85 Z2742 85) 101),Z3620⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4000 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1111,(R Z5604 u56 56),Z1111,Z1111⟩,⟨Z2168,(R (R Z7274 u44 44) u108 108),Z2168,Z2168⟩,(R u57 Z2956 57)⟩,⟨⟨Z501,Z4412,Z501,Z501⟩,⟨(R u27 Z1403 27),(R (R (R (R Z6741 u7 7) u44 44) u71 71) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,(R (R Z7734 u44 44) u108 108),Z2429,Z2429⟩,Z3231⟩,⟨⟨Z689,(R Z4744 u8 8),Z689,Z689⟩,⟨(R Z1628 u30 30),Z6923,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2627,Z3378⟩,⟨⟨Z815,(R (R Z4898 u8 8) u56 56),Z815,Z815⟩,⟨(R u101 Z1889 101),(R (R Z7112 u7 7) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2793,Z3694⟩⟩,⟨⟨⟨Z191,Z4080,Z191,Z191⟩,⟨Z1206,(R Z5748 u56 56),Z1206,Z1206⟩,⟨(R u37 Z2285 37),Z7334,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u91 Z550 91),(R Z4516 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1472 u21 21) u25 25) u30 30),Z6767,(R (R (R Z1472 u21 21) u25 25) u30 30),(R (R (R Z1472 u21 21) u25 25) u30 30)⟩,⟨(R u40 Z2455 40),Z7759,(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3265⟩,⟨⟨Z712,(R Z4778 u8 8),Z712,Z712⟩,⟨Z1651,(R (R Z7002 u44 44) u108 108),Z1651,Z1651⟩,(R (R Z2672 u36 36) u56 56),Z3475⟩,⟨⟨(R u82 Z923 82),(R Z5156 u36 36),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z1941 101),(R (R Z7144 u7 7) u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2839,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
