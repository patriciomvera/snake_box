import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s31814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 999906876664299588) (lf 57349)) (node (lf 1351843) (lf 756690508969213980) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 12013748250) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 120955809267726) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454317793767399556) (lf 3359063) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772115117) (lf 9297861658262689251352) (lf 15772115117) (lf 15772115117)) (node (lf 7896134315035445444742) (lf 96764271419440) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958123) (lf 10738303008) (lf 1958123) (lf 1958123))) (node (node (lf 1261038684137005078) (lf 107212988088350) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751783057) (lf 9150611967044938924060) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 130851011411976) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 7231916395095520575514) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 1026927928967725100) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9372062987713613070400) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 108861046964236) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 846766897147379748) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1071965570348187718) (lf 1597587)) (node (lf 125905692598437) (lf 963857191340261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 974928) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 8191093037137563779086) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11068532865974057410596) (lf 7379454319987958022172) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490495625) (lf 108863664521286) (lf 13490495625) (lf 13490495625)) (node (lf 8523735143) (lf 11811815472) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957989897477251082) (lf 878307490654584856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 9298194927933650157598) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 792708306576998408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 999883785980477466) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 1116999922052169780) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325083) (lf 806221308240166920) (lf 12819325083) (lf 12819325083)) (node (lf 12839366271999406669852) (lf 8781370831999322030092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808609) (lf 90168544067620) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1071977664976093276) (lf 1105927)) (node (lf 11745419427) (lf 1135001673762045996) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 846775146571595802) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012120989734) (lf 891790798793261070) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 97317584773263) (lf 3244397) (lf 97317584773263) (lf 97317584773263)) (node (lf 11142112670088899641358) (lf 7822203199355556839452) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738501) (lf 16576938064) (lf 14832738501) (lf 14832738501)) (node (lf 7449976881) (lf 120959433146436) (lf 7449976881) (lf 7449976881))) (node (node (lf 33537051025421) (lf 1026927927893983260) (lf 33537051025421) (lf 33537051025421)) (node (lf 466983) (lf 9297996777246626889772) (lf 466983) (lf 466983)) (node (lf 16711868617) (lf 8117459179931387346952) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 8191147090228696973344) (lf 16712114361) (lf 16712114361))) (node (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 98415418376200) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 8781442889593360089100) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195139) (lf 891809488611885104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 1026937272937513044) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953868501719538221060) (lf 98417297195044) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369576617) (lf 90170288537626) (lf 15369576617) (lf 15369576617))) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (node (lf 131403384938639) (lf 9150449837458353291292) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 78074452492296) (lf 13893165199) (lf 13893165199)) (node (lf 2056437) (lf 122060555403356) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 878300894658461736) (lf 121508719763613) (lf 121508719763613)) (node (lf 9076653869361316282518) (lf 9150449847353957941294) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 1071931485487726600) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 990879886200242208) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938193) (lf 1144031966183538774) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138605) (lf 1112511163147206668) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8191345237617185357836) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326221) (lf 999895882890199088) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 107760730341444) (lf 548871)) (node (lf 1351717) (lf 900805697045331996) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 12013830180) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 9530507278) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 128655344107682) (lf 9298275989428408090648) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646665) (lf 107764152664132) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 103365099356196) (lf 8389501035) (lf 8389501035))) (node (node (lf 10805780631) (lf 107215269789760) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 9298275991627431346204) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531287651155091538) (lf 8191047997842755108872) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389566517) (lf 792718204060696602) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 900827139535339566) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 9298167929425630068808) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 9396125708) (lf 16846119067) (lf 16846119067)) (node (lf 140204578824383) (lf 882795694166409252) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 872488965) (lf 3375413) (lf 120953527566416) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1144001176435408926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 14899634270) (lf 35738222010401) (lf 35738222010401)) (node (lf 13134604257418382426148) (lf 7305703364793423233038) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 87420906365063) (lf 3391845) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686285) (lf 9297915703657241051164) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063621130) (lf 120958292295760) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 61030076833839) (lf 130853695766576) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073885339) (lf 1116999920173121560) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 9150359772062875484200) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967038151) (lf 8781442887394336833544) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 990876587665358874) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 900827140340645946) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 1112473779482869768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928845) (lf 738667310071709708) (lf 123709890928845) (lf 123709890928845)) (node (lf 70927023611969) (lf 999889284478255140) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3309885) (lf 122054381502558) (lf 2617368583)) (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 869299194305052832) (lf 1112511164086730778) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911015) (lf 1071934784022380558) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 3457393) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879702671) (lf 8486285986010308657180) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 122057804054622) (lf 5436465223) (lf 5436465223)) (node (lf 8657936465) (lf 13154385988) (lf 8657936465) (lf 8657936465))) (node (node (lf 51129505521677) (lf 1135014318951071772) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 8265096202707324796972) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 891787501600555016) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 8117450185926272122912) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 1026930679290298440) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919622172) (lf 74775381041160) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701911) (lf 8117450174931155845132) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 8781541988576371720240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766217) (lf 1026938372449140822) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 90167201652772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 126459139653800) (lf 108861986488346) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998018190) (lf 639585921125171208) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023651) (lf 14899052638) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853224602) (lf 1008913530189774888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639449) (lf 9371846808334429126708) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 6051171644292049518604) (lf 6376104027) (lf 6376104027)) (node (lf 68727329366109) (lf 1071944679627259936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454617) (lf 1135030264486920288) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 135799082156044) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 8781650055176219508748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 8781532987974186729532) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 108858899562566) (lf 1106053)) (node (lf 29140078370853) (lf 1026906486611935260) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 13154803780) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 8191075022739054264334) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 8264852999531353325596) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 107760730013747) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 120957285662756) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 117660831580246) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912512144) (lf 7822194193255813709854) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121510330785989) (lf 720650712538939400) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 882790196608270362) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 1116999921649516590) (lf 88521357582479) (lf 88521357582479)) (node (lf 11585104751533025091634) (lf 9372081006510169096264) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718605909) (lf 693631313797922828) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443547838) (lf 8191246171619522560036) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 1071978764487606352) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1134999474738790440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534689) (lf 2023532) (lf 70922862534689) (lf 70922862534689)) (node (lf 125909316706469) (lf 8781442890692871716878) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 927837190414786694) (lf 3359079) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915728511141) (lf 7895981168451274506268) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 135804584968272) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983758) (lf 12617121852) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 981871590655615122) (lf 878294296783290396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716797751741530148) (lf 9150449844055423057960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798001593970114710) (lf 8191201120230085984264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 1071941381092376602) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843072142) (lf 1144021520219095098) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026781) (lf 1112496869227397128) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 8781388846397831544844) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 1071946879858491428) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 900825488254632000) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 98416626499610) (lf 581699) (lf 581699)) (node (lf 16711999717) (lf 990869991937769486) (lf 16711999717) (lf 16711999717))) (node (node (lf 792721505079378056) (lf 3506547) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015240155279) (lf 7379508363183486566428) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 130849870561388) (lf 6375989319) (lf 6375989319)) (node (lf 1657395038999380016) (lf 13288439878) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 88521223397517) (lf 900827138461597726) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466535) (lf 8265105209906579554348) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 1071931485487497224) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 891800694397911072) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357598865) (lf 1144024269602144328) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187741) (lf 16577036300) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 8191246158425383026700) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 96764271657008) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001391241) (lf 3211601) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524453) (lf 1026943870007279712) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 90168544387108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 130852219371546) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 8265105201110486532124) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 90169080578056) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1048684) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 9298276008120105762874) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 8781289767206029213708) (lf 8255168603) (lf 8255168603)) (node (lf 114852565098911132447113276) (lf 7231916400593078714404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 76974404296716) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051153) (lf 1071933685718958092) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408153) (lf 891820486949388356) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 990900776921169990) (lf 1204359)) (node (lf 55528894341157) (lf 1144000076923781148) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 13288529990) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3211615) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124849165) (lf 9371657643955939688476) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 108859637760070) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 11006902308) (lf 1957999) (lf 1957999))) (node (node (lf 17044376608787) (lf 136352529252472) (lf 17044376608787) (lf 17044376608787)) (node (lf 483379) (lf 9371720695450234617886) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 738665112927502344) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 891797395863027738) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365609119) (lf 900827139937992756) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559963) (lf 9298276029010826690656) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 6051252709085342334988) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658083965) (lf 990882084149657636) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 130850474541136) (lf 13221568645)) (node (lf 6912548903) (lf 954857688666898476) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 1466496) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705543946405) (lf 8781532962685419290638) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 88520417992845) (lf 3506535) (lf 88520417992845) (lf 88520417992845)) (node (lf 846773498580074636) (lf 9297933718055750565916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 135805658841168) (lf 1794243) (lf 1794243)) (node (lf 1144045712428351662) (lf 130854501072956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 9371954888128416448552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 882780301003620360) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 738678305187987488) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 1008913531800387648) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064438813) (lf 135798813491208) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265136760400524181660) (lf 792710505600253964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926620958785) (lf 8117450194722365145136) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 1026930675867746376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 1112485875990003748) (lf 1859779) (lf 1859779)) (node (lf 16711999657) (lf 1071934784022609934) (lf 16711999657) (lf 16711999657))) (node (node (lf 10109185075051814371347) (lf 3424633) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 76974940848136) (lf 6375989263) (lf 6375989263)) (node (lf 1007699) (lf 14898937936) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230797) (lf 1116999920575774750) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023615) (lf 9150620983040286703660) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 8781641045777941495816) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 87968178634784) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454623) (lf 1135023667417153620) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 891789700019830796) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424395685918) (lf 990868890010124300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 990888682293264432) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653513) (lf 1144037460319125600) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 135801497845808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 107762877497376) (lf 7449960547) (lf 7449960547))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 8412724189696705167388) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9127460872) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 6493992588950267789338) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 878307491996762156) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 90169349013516) (lf 14967087323) (lf 14967087323)) (node (lf 139105000128700) (lf 792723701618835492) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 12013649934) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 96766553096206) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 8191345268403510935620) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8781650085962545086532) (lf 155653)) (node (lf 15235063971) (lf 774704907478728732) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 16577151002) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 122055320911886) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 106507) (lf 3408215) (lf 106507) (lf 106507)) (node (lf 102266259734690) (lf 8265006119719660945432) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486430125394151096454) (lf 1112519961656279088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 130852622024736) (lf 1925347) (lf 1925347))) (node (node (lf 1261038683667218440) (lf 107213659177000) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106114751766697) (lf 9298185919634883772444) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995625029) (lf 9127854088) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 792718202181648410) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882882575) (lf 1116999921515298860) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711688377) (lf 9372081002112122585152) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 9395896332) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747966) (lf 8781496945983028166692) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597603) (lf 3440943) (lf 108860241969222) (lf 1597603)) (node (lf 125906229469349) (lf 1008893187614048286) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 2023504) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918501) (lf 8781388847497343172622) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9961593097067773902854) (lf 3440993) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11068532865974057410572) (lf 7822176177757792567324) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1646729) (lf 135802974470214) (lf 1646729) (lf 1646729)) (node (lf 7449927727) (lf 120958090969136) (lf 7449927727) (lf 7449927727))) (node (node (lf 85232590957988797898440714) (lf 900827138058944536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 8117360100739585015816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 84669643751450) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 1135014320561684532) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845889723) (lf 1112466082901360648) (lf 16845889723) (lf 16845889723)) (node (lf 12839492374438441861148) (lf 720652914783420428) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808577) (lf 990882085223497764) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 120954869874780) (lf 1006706695)) (node (lf 11745419399) (lf 1144008873016803372) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 98416626106394) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 8781541969884674048014) (lf 16040911075) (lf 16040911075))) (node (node (lf 88520417976457) (lf 3309933) (lf 88520417976457) (lf 88520417976457)) (node (lf 11142328850567662002214) (lf 7895990175650529263644) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 999920075568562268) (lf 13758931085) (lf 13758931085)) (node (lf 8657952849) (lf 122058944790596) (lf 8657952849) (lf 8657952849))) (node (node (lf 51129237069837) (lf 1116978477548142603) (lf 51129237069837) (lf 51129237069837)) (node (lf 466967) (lf 9371783753541599313964) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 8191246156226359771144) (lf 14430052505) (lf 14430052505)) (node (lf 2039993) (lf 792721502595579936) (lf 2039993) (lf 2039993))) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 135798813720584) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 7231970430594467725324) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 8117459201921619902512) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 1117009265485086804) (lf 11342766245) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 90167940087844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711753897) (lf 96767358402586) (lf 16711753897) (lf 16711753897))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 131404458745999) (lf 9298023790048298139676) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 5682236760618164142088) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 14764834908) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730829) (lf 878307491728326696) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 74775381508104) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492573) (lf 990879887542419488) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 1026943873429831776) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138589) (lf 76973062119436) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 990868891083964428) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162383) (lf 1071953475720282160) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 1071964472044535876) (lf 286739)) (node (lf 24741763391523) (lf 954848892573876252) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341883) (lf 16577232932) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 6051225688587089690638) (lf 15101321377) (lf 15101321377))) (node (node (lf 1206980094170578948) (lf 3539287) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344124066) (lf 6346391615862070296604) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535120453701) (lf 135802840023108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 107763145932836) (lf 7315742765) (lf 7315742765))) (node (node (lf 10268893321) (lf 109960827043851) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912544936) (lf 9372062967922403770396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1531287650685304900) (lf 693629116653715464) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852564565) (lf 8781442897289941483546) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615247) (lf 954870335063883822) (lf 88521357615247) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 9371954905720602493000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 130851279847436) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 8781532974780047196196) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 1071977664975962192) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 900812294115098664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 884787) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134604257418382180388) (lf 8117360104038119899150) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992677) (lf 6420241642551826022428) (lf 12684992677) (lf 12684992677)) (node (lf 1695949) (lf 135804450734160) (lf 1695949) (lf 1695949)) (node (lf 69826438291503) (lf 11812208688) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008776339) (lf 1135014318682636312) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 9297933724652820332584) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967038103) (lf 792708309798223880) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 990876589007536154) (lf 974935) (lf 974935))) (node (node (lf 8191075032088930599054) (lf 1008913531397734458) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 806234502379896840) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 8117306059743079727116) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 8781650068370359042084) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1071978765695696990) (lf 4764852231)) (node (lf 22542605918217) (lf 1026922979286351930) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194036617376) (lf 98416626335770) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 78073916162062) (lf 15503777959) (lf 15503777959))) (node (node (lf 720655664502898824) (lf 3482023) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16040468655) (lf 9150368772665060474908) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1071978769118249054) (lf 6376005711) (lf 6376005711)) (node (lf 8657936433) (lf 13288210502) (lf 8657936433) (lf 8657936433))) (node (node (lf 51131384602653) (lf 1144021518205829148) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 9150539918246993887276) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 990866690986868744) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 882793495143153696) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 1035937878545055816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 74775381598216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690001951) (lf 8191237151226128269324) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 891809491833110576) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152082650513412) (lf 3244363) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716705222821) (lf 1117010364996714582) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 98417297424420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117019166727536808) (lf 10335420442) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 3288719405) (lf 8412670146501176623132) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 8781289765007005958152) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 130856782774366) (lf 2023603) (lf 2023603))) (node (node (lf 8117414157133615939724) (lf 1026927928699289640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120639541) (lf 9150449853951027707962) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 7305550241306580729868) (lf 6241869907) (lf 6241869907)) (node (lf 68726792364093) (lf 87969521041440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454609) (lf 1144037463741677664) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472861) (lf 1071955127001006092) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 999876091680899084) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326223) (lf 882808889648119868) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 1071965570347958342) (lf 1204357)) (node (lf 24741763391493) (lf 1035913685866692636) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575611) (lf 16577495108) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 720654012952870926) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3293533) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350157) (lf 8412426952121298173980) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 107760730431556) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 122056797306916) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393353) (lf 123158389719136) (lf 12416393353) (lf 12416393353)) (node (lf 864788446778294416) (lf 7895981169550786134046) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832804037) (lf 7305649318299359805448) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 8781532969282489057306) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 1135014320159031342) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 9298167937122211463254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 8117261023746805940236) (lf 51133398294557) (lf 51133398294557)) (node (lf 1148553160883421374) (lf 891802893421166628) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 122054381387856) (lf 4630814725)) (node (lf 8412526040113757855876) (lf 837764098355052588) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 15972810803) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547845) (lf 8117450176030667472910) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354318991) (lf 3408231) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695939) (lf 16576774224) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983726) (lf 120958896275516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 9298023796645367906344) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 8781496930589865377800) (lf 15101255893) (lf 15101255893)) (node (lf 2023639) (lf 84670986158106) (lf 2023639) (lf 2023639))) (node (node (lf 1318945) (lf 900827140743299136) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 891811141637423112) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510330736797) (lf 738667313292935180) (lf 121510330736797) (lf 121510330736797)) (node (lf 8658067521) (lf 846773494217146416) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 1008911879311720512) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1614019) (lf 98417028759584) (lf 1614019) (lf 1614019)) (node (lf 15504023753) (lf 999877189850349582) (lf 15504023753) (lf 15504023753))) (node (node (lf 792721505079361672) (lf 3252619) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131404458762415) (lf 7822257242551085383708) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 12013535340) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 130855172161606) (lf 974965) (lf 974965))) (node (node (lf 103914654638235) (lf 954870333990141982) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466519) (lf 9371909854331165917228) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 74775381278728) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 891800695740088352) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 963886881576763476) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 806234502648332300) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 891789699281633292) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227913) (lf 1071953475720052784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110511187435657) (lf 3244369) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342749833) (lf 1035951069262037088) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 891811144321777712) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 10335813658) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 3288703017) (lf 9150548916650155622428) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 96766150443016) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 15972958318) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 878300894926897196) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 8265042170506912530496) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 639588121490604044) (lf 6376087579) (lf 6376087579)) (node (lf 139105067049149) (lf 7305703376888051138596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8265006124671624773776) (lf 1117019164512288870) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905906333) (lf 98415686975500) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 84671925010446) (lf 70925010329693) (lf 70925010329693)) (node (lf 3490073) (lf 107759387934788) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 999907976175927366) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 756691608480841758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 16577511494) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 6936714440123032567822) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 918828892453732493) (lf 3277151) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59927477723173) (lf 6346436651858344083484) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 135802974240838) (lf 13490512009) (lf 13490512009)) (node (lf 7449960551) (lf 103365904662576) (lf 7449960551) (lf 7449960551))) (node (node (lf 32437673631771) (lf 138551552508028) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 9297942726354516951070) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 8781388844198808289288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 8781541976481743814682) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107355) (lf 9372063005305799114848) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057693) (lf 6936696424625011425292) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023841377) (lf 999889283538616356) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 999920070803832924) (lf 11074117765)) (node (lf 6912598055) (lf 1008900884195442732) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 2023552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 882783600880680974) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 97316511015053) (lf 3539303) (lf 97316511015053) (lf 97316511015053)) (node (lf 1433647) (lf 9371720694350722990108) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 8590590003) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 12617515068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675520925874) (lf 9150368781461153497132) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255881) (lf 8781532959386884407304) (lf 15101255881) (lf 15101255881)) (node (lf 1693419988264583224) (lf 7305703374689027883040) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860077) (lf 990890333439754248) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344028) (lf 8117360102938608271372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657838145) (lf 8191237171017337569328) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145800) (lf 1135017066924834888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 882803944261713956) (lf 1613893) (lf 1613893)) (node (lf 15503794345) (lf 78073916391438) (lf 15503794345) (lf 15503794345))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 9297996768450533867548) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 6051162634893771505672) (lf 7449731087) (lf 7449731087)) (node (lf 811091) (lf 884816) (lf 811091) (lf 811091))) (node (node (lf 121508719730843) (lf 1135014319085289502) (lf 121508719730843) (lf 121508719730843)) (node (lf 1368215) (lf 9298276000423524368428) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 990866693402886152) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816699) (lf 1071944679627030560) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223381137) (lf 1144030866671910996) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399599773) (lf 98415686582284) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 999876089399083020) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 8781641067768174051376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454313395251101828) (lf 3473749) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524425) (lf 1117018061578109028) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 990888681219186736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 108862389141536) (lf 8255299691) (lf 8255299691))) (node (node (lf 18143619768329) (lf 3309953) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526737) (lf 9150593952646429409308) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 120955406614536) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7305649328194964455450) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 900827139401121836) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 96766418878476) (lf 14832853203) (lf 14832853203)) (node (lf 139104999932092) (lf 792723702961012772) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2617548835) (lf 1144050657881211000) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401632412) (lf 16577052686) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 107761669537806) (lf 70925010329633) (lf 70925010329633)) (node (lf 3277083) (lf 990899677409542212) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 999906878006476868) (lf 155655)) (node (lf 1368227) (lf 783712106733486108) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 12013797408) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695200) (lf 9530343438) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 122891) (lf 3424599) (lf 122891) (lf 122891)) (node (lf 128654538801314) (lf 9371846792941266337816) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466154191170060422) (lf 98418102894640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056427) (lf 10738466848) (lf 2056427) (lf 2056427))) (node (node (lf 1261038684137005064) (lf 107213927612460) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 106114751766673) (lf 9371972895929856196636) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327672045637) (lf 6493947543058389352456) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 8117360110635189665818) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431759) (lf 1135014320024813612) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416524441) (lf 9371900862525073948744) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 120955675049996) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634616894) (lf 882795692287361060) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 873787397950718084) (lf 3457327) (lf 1071965571556163654) (lf 873787397950718084)) (node (lf 125906229502117) (lf 1116979578671136798) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 14765416540) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 738668412804562958) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9961593105863866925062) (lf 3490145) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686309) (lf 8264898035527627112476) (lf 11879686309) (lf 11879686309)) (node (lf 745551) (lf 1112519963132674118) (lf 745551) (lf 745551)) (node (lf 8523735087) (lf 122057602613296) (lf 8523735087) (lf 8523735087))) (node (node (lf 85232590957989897410068490) (lf 954870333587488792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466515) (lf 6862963506918730334248) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 8191147077034557440008) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 1071941381092147226) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 1144021519816441908) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001528610971) (lf 12013600776) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492372788973043740) (lf 6936714439023520940044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658083937) (lf 8781641061171104284708) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 1071977666184069212) (lf 4764803079)) (node (lf 15503581351) (lf 900815592649981998) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 135800021450778) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007367) (lf 891790800135438350) (lf 15504007367) (lf 15504007367))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702695) (lf 8264925057125391384604) (lf 11879702695) (lf 11879702695)) (node (lf 14832738445) (lf 1112511168515915868) (lf 14832738445) (lf 14832738445)) (node (lf 8657952817) (lf 13154222148) (lf 8657952817) (lf 8657952817))) (node (node (lf 51131384569883) (lf 1116978477548462108) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 9298023798844391161900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 891787500258377736) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 8781442900588476366880) (lf 2056315) (lf 2056315))) (node (node (lf 10625612834976808796184) (lf 963880284506996808) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 1071955126732570632) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 8117414146134136815628) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 8191246178216592326704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 1135023663994601556) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 135800692539428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136354878750920) (lf 103364428267546) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 9298059818845317169180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 7231763262812585050120) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 130856648556636) (lf 2007219) (lf 2007219))) (node (node (lf 846764701413228684) (lf 900827139132686376) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362543157) (lf 9371846805035894243374) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 1071931486695702536) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492541) (lf 999887085454999584) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677861009) (lf 1035951072684589152) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 98415686811660) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 990868892426141708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211535) (lf 1071953476928258096) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 990900775847329862) (lf 548883)) (node (lf 55528088969251) (lf 963856091828633628) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 12013928496) (lf 4228243487) (lf 4228243487)) (node (lf 15101304993) (lf 693632415188598798) (lf 15101304993) (lf 15101304993))) (node (node (lf 1206988890263601156) (lf 3178845) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 999906881429028932) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565189677) (lf 108862657576996) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 101715631349897) (lf 109964250185800) (lf 101715631349897) (lf 101715631349897)) (node (lf 797232803100295312) (lf 9372080982320913285148) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804051) (lf 8781343808202534502408) (lf 14832804051) (lf 14832804051)) (node (lf 7852564533) (lf 8117450182627737239578) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 1008913530592428078) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 9371972920119112007752) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 9396289548) (lf 53332555817045) (lf 53332555817045)) (node (lf 1148555360443678942) (lf 882795695508586532) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 120954869743696) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 963862688898400296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1466476) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789637) (lf 8191147080333092323342) (lf 15369789637) (lf 15369789637))) (node (node (lf 783713206245908614) (lf 3457381) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 122052099571763) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 107764756545596) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120409073901723) (lf 1144021517937393688) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337380) (lf 9371720700947792756776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 7231970428395444469768) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 999883786920116250) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 1116999922454822970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 806241099449761800) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 8191093036038052151308) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889590881) (lf 1071946878650515492) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 130850474541164) (lf 4765048839)) (node (lf 26940786663433) (lf 1116994971833925690) (lf 26940786663433) (lf 26940786663433)) (node (lf 869298094524989600) (lf 1071955127940530202) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143297191) (lf 8191345238716696985614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 792713258540826760) (lf 3391859) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 9297942725255005323292) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 122057804218462) (lf 7449747535) (lf 7449747535)) (node (lf 7315529777) (lf 120959567364166) (lf 7315529777) (lf 7315529777))) (node (node (lf 51131384569869) (lf 878300893987373086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 9298113870836938735660) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 999873890375827464) (lf 16711852233) (lf 16711852233)) (node (lf 8255266875) (lf 882793496485330976) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357631633) (lf 1117002671837872200) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187765) (lf 135798813884424) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 882782500026875916) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 990888681219424304) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121808009) (lf 1135024763506229334) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 90167940317220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878521512) (lf 120956614574106) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 3288719401) (lf 9150539909450900865052) (lf 3288719401) (lf 3288719401)) (node (lf 1513262256791076936) (lf 639585922467348488) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 14899216478) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651873420) (lf 1116999921246863400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543145) (lf 9298023806540972556346) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 8190993956846249820172) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658419772) (lf 1071944680835235872) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7084274890716363292816) (lf 1117018065000661092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103915996946589) (lf 1071933685114978316) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 1071933684510982156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391763) (lf 8117459212916736180292) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 108860241739846) (lf 1335429)) (node (lf 55528357437477) (lf 1116978479159509020) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 13288128563) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 8781370833098833657870) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 3342685) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59927477755949) (lf 9150296715071022415900) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512069) (lf 108857020432435) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 11006738468) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828750302635278472) (lf 125357412974692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 738665111048454152) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 882790197950447642) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 878304193998700596) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104750433446281242) (lf 9150621006130030886998) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605853) (lf 693631315676971020) (lf 68725718605853) (lf 68725718605853)) (node (lf 9408965512754617893054) (lf 8781541981979301953572) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 130849266565200) (lf 9463472261)) (node (lf 1368103) (lf 864785696119324716) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 15973376110) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 8191237152325639897102) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310790) (lf 3424615) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103915728511117) (lf 8412490002516081475612) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 130849266335795) (lf 1794255) (lf 1794255)) (node (lf 1076488969238724782) (lf 122058407919676) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702859460773) (lf 9371846801737359360040) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 7305793433487435923464) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 1071941382300352538) (lf 2039929) (lf 2039929))) (node (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 1112497968739041288) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053652125) (lf 6936768482219049484300) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 7305793455477668479024) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 10920724719606218145828) (lf 1135012668878323776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630403) (lf 135800424103968) (lf 1630403) (lf 1630403)) (node (lf 15504023721) (lf 8781650056275731136526) (lf 15504023721) (lf 15504023721))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221903) (lf 8264979100320919928860) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 130853897240686) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 13288603718) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682651) (lf 963877533244899358) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 9298167914032467279916) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 8191345235418162102280) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 990879885126402080) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910161) (lf 1008922877850550356) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665325) (lf 806241099718197260) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 8781541968785162420236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 96765613834288) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261177481) (lf 3342673) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716705222793) (lf 1117015862554853472) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 1112497971423395888) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742819) (lf 90170691190816) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 4362477613) (lf 9298122869240100470812) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 107761266884616) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 720660608143589402) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 878304193461829676) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639513) (lf 9298113881832055013440) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 84671790792716) (lf 6107586587) (lf 6107586587)) (node (lf 139104664395965) (lf 792723699739787300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8265006124671624741008) (lf 1135033563021803622) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7084401006900703232156) (lf 76974404853772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 87970459942926) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522841) (lf 1071964470836330564) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 8781650087062056714310) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 774706006990356510) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 655411) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 7231862345302922264590) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926403915789) (lf 6420223628153316507676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646789) (lf 990900781685899334) (lf 1646789) (lf 1646789)) (node (lf 8523735147) (lf 107763951239216) (lf 8523735147) (lf 8523735147))) (node (node (lf 50029859659795) (lf 139651064135806) (lf 50029859659795) (lf 50029859659795)) (node (lf 417811) (lf 9371846796239801221150) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 738665114269679624) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 891797397205205018) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 1008913530995081268) (lf 122606218076311) (lf 122606218076311)) (node (lf 16845873339) (lf 9372081032898448162936) (lf 16845873339) (lf 16845873339)) (node (lf 68725718556701) (lf 720652911562194956) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841345) (lf 90167201890340) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 8781650099156684619868) (lf 13221601413)) (node (lf 11745435815) (lf 1026915282704957484) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 806234503587856410) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 891790796914212878) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3178861) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026184060943) (lf 6862972507520915324956) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 12013535312) (lf 1925339) (lf 1925339)) (node (lf 8657952877) (lf 108864805060676) (lf 8657952877) (lf 8657952877))) (node (node (lf 33537319477275) (lf 963877533110681628) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098979476296319140) (lf 7822257251347178405932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950551) (lf 882780302345797640) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756623416) (lf 792721500716531744) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 999897532694511624) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 8191147079233580695564) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 116061638510497148659564608) (lf 882802291236175920) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218129416) (lf 1144024266179592264) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 55531042054213) (lf 891811143516471332) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983305) (lf 1071934785230585870) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 9371783744745506291740) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 630578721870413832) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 15972810832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638221) (lf 1144021518340046878) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023591) (lf 9372062976718496792620) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 999873891315466248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 87969520812064) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893785) (lf 1008923977362178134) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 135799081926668) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162911) (lf 76973062357004) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260685) (lf 999895881548021808) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379454317793297612932) (lf 3490133) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 1135032460087623780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768159698950) (lf 990888683031461936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943843) (lf 10738073632) (lf 16040943843) (lf 16040943843))) (node (node (lf 31338296188937) (lf 107212585435160) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783081) (lf 9298167905236374257692) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 122054918258696) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 738675006653104154) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030448159) (lf 954870334929666092) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622837) (lf 9371972915721065496640) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 103363488743436) (lf 16846135515) (lf 16846135515)) (node (lf 139104597278908) (lf 7231970443788607258660) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 6644080675) (lf 1144052856904466556) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 98415821193230) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 108861181181966) (lf 70925010313297) (lf 70925010313297)) (node (lf 3490077) (lf 8781641078763290329156) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286727) (lf 3211553) (lf 1071964470836559940) (lf 286727)) (node (lf 1859747) (lf 837755302262030364) (lf 1859747) (lf 1859747)) (node (lf 4228341807) (lf 16577200160) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 130851414065166) (lf 15101321437) (lf 15101321437))) (node (node (lf 221195) (lf 3473751) (lf 221195) (lf 221195)) (node (lf 128655344124076) (lf 9371954879332323426328) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486466157489704943750) (lf 891820490371940420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742821) (lf 96768029491236) (lf 7315742821) (lf 7315742821))) (node (node (lf 88520954929289) (lf 107214867136570) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751733905) (lf 9298194926834138529820) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879364) (lf 693629114774667272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 8191147086930162090010) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 878307492130979886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 9371909869724328706120) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 122055186694156) (lf 14698569883) (lf 14698569883)) (node (lf 140204578824415) (lf 8117450188125295378468) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1089541) (lf 3522863) (lf 999920069864292432) (lf 1089541)) (node (lf 125906229436549) (lf 1134993977180651550) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 16577691740) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 7231916388498450808846) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9961593105864873598986) (lf 3514795) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685025453) (lf 9150341751067296202780) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 108863664685126) (lf 876635) (lf 876635)) (node (lf 7449731119) (lf 11812044848) (lf 7449731119) (lf 7449731119))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 7822194198753371848744) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 792708308456046600) (lf 14430134471) (lf 14430134471)) (node (lf 1040503) (lf 84670985928730) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 878307492936286266) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845856923) (lf 806229004821676040) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441811996) (lf 7305649320498383061004) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658083905) (lf 990882086565675044) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1071978764487721054) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 963872584503050298) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869299194305118368) (lf 990890334647713818) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 999877188910710798) (lf 16040911047) (lf 16040911047))) (node (node (lf 97317584773261) (lf 3441009) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819243183) (lf 8412499009715336232988) (lf 12819243183) (lf 12819243183)) (node (lf 120960037978252) (lf 135804450865244) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449747505) (lf 130855037943876) (lf 7449747505) (lf 7449747505))) (node (node (lf 33537319477261) (lf 1116999920441557020) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 9371846803936382615596) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 8781541966586139164680) (lf 15101239497) (lf 15101239497)) (node (lf 8523849851) (lf 792721503937757216) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756950164884652056) (lf 1008916280780783688) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 1112519958971924488) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034719) (lf 7305793435686459179020) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326211) (lf 891809490490933296) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653543) (lf 1008923973939626070) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 990890335318802468) (lf 125908377247941) (lf 125908377247941)) (node (lf 136354878750888) (lf 107762474844186) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 9371846795140289593372) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 8190993954647226564616) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 14764998748) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 954870334661230632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639465) (lf 9298167915131978907694) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 78074720927756) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 999887086797176864) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863905425) (lf 1117015865977405536) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557073053) (lf 76973800783884) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 999876090338721804) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244303) (lf 8117450201319434911804) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 999907975236288582) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1008892088102420508) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341871) (lf 16577331248) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095008) (lf 6051252710184853962766) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1206988891270258698) (lf 3195229) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 7895918118056491204636) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 135802840252484) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501029) (lf 11006509092) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780617) (lf 116561319952468) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544912) (lf 6346436652957855711262) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 6051252706886319079432) (lf 14295916741) (lf 14295916741)) (node (lf 7852433461) (lf 8191237158922709663770) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326811) (lf 1026927929101942830) (lf 122606352326811) (lf 122606352326811)) (node (lf 11584834534455804051482) (lf 9371981927318366765128) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555816989) (lf 6051225687487578062860) (lf 53332555816989) (lf 53332555816989)) (node (lf 1148555360443678910) (lf 891802891542118436) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 122053039210576) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1008898685172187176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 974956) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 792711606990929934) (lf 15369789605) (lf 15369789605))) (node (node (lf 927828394321764486) (lf 3506533) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12684992653) (lf 7822194192156302082076) (lf 12684992653) (lf 12684992653)) (node (lf 1794253) (lf 122053777408080) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 108864268189756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402579759250) (lf 878288799225069596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950966136882) (lf 8265006128515753967656) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 8117414143935113560072) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 999883788262293530) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104910) (lf 1135014320964337722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 882803942382665736) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890863261) (lf 738667311950757900) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889590849) (lf 90168544296996) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 1135009370343440442) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1112519960179884058) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 990869990595592206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 792721505079378060) (lf 3473779) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131403519221927) (lf 9371729701549977747484) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 135804585246814) (lf 5436465167) (lf 5436465167)) (node (lf 8657707057) (lf 122059079008326) (lf 8657707057) (lf 8657707057))) (node (node (lf 10478164998020239958042) (lf 878307491057238046) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564851) (lf 9371900847131911159852) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 74774039101448) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 891800692518862880) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187757) (lf 12013633548) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232909938719) (lf 882782501369053196) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178761) (lf 999895880608383024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432581) (lf 3178833) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653541) (lf 1144031962760986710) (lf 11879653541) (lf 11879653541)) (node (lf 8412670170696942895236) (lf 90168543830052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354744303784) (lf 10335649818) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 4362477615) (lf 9298113862040845713436) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 84671522357256) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 15972810860) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853224588) (lf 1135014319756378152) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362543129) (lf 9371846811632964010042) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 639588120148426764) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 6936768495413189017636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8264866511433774596240) (lf 1135032463510175844) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971885) (lf 1112519959240359948) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 76974404763660) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 891820485607211076) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 8191345269503022563398) (lf 1597573)) (node (lf 55528894308389) (lf 1134992877669023772) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 13289021510) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 720654014295048206) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095555379332) (lf 3162463) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59926672416781) (lf 9297870667660967264284) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646791) (lf 108863664291910) (lf 1646791) (lf 1646791)) (node (lf 13429788191944845590572) (lf 130852890460196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269787) (lf 126456924602470) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 9150359766565317345310) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 8191093033839028895752) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 891797393983979546) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326799) (lf 878307492533633076) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819341499) (lf 9298194964217533874272) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057749) (lf 693631317019148300) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023841401) (lf 891802894763343908) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 8590819408) (lf 11074084997)) (node (lf 3154452519) (lf 900814493138354220) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 16577839214) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 882783599538503694) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 3457383) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915460010125) (lf 9150359765465805717532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 130849870561360) (lf 1925327) (lf 1925327)) (node (lf 1144045712696787118) (lf 12617351228) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 9298167911833444024360) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711868629) (lf 8191237149027105013768) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623476) (lf 6493992592248802672672) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793629) (lf 963877535526600768) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 98415418146824) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 7305703363693911605260) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034753) (lf 882802289357127728) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 10920688686960707141640) (lf 1008916277358231624) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728707) (lf 806241101328810020) (lf 1728707) (lf 1728707)) (node (lf 16711999689) (lf 999877191192526862) (lf 16711999689) (lf 16711999689))) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (node (lf 11745419407) (lf 8412553052910864777244) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 130850474614894) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 14764703824) (lf 958547) (lf 958547))) (node (node (lf 103914386186381) (lf 1008913529518686238) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564823) (lf 9371954890327439704108) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 990866692060708872) (lf 16711950489) (lf 16711950489)) (node (lf 17114816747) (lf 999887084515360800) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954577) (lf 1117009268907638868) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399665309) (lf 891811141905858572) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664121374) (lf 891789700623810572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 8191345257408394657840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416589993) (lf 1135030261064368224) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 98418102501424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 103364830920736) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477609) (lf 9371909845535072895004) (lf 4362477609) (lf 4362477609)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 720660610022637594) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 864785690951942188) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 87970325725196) (lf 8255135771) (lf 8255135771)) (node (lf 139105000128732) (lf 8117360116132747804708) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8265006124671490523280) (lf 1144040762276560998) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401697964) (lf 135799082319884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 90169483231246) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162395) (lf 107760730112068) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 999907977518104646) (lf 1335443)) (node (lf 99517413531813) (lf 837756401773658142) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1466448) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 738668409583337486) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 6862945485923151052828) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490495625) (lf 999907980940656710) (lf 13490495625) (lf 13490495625)) (node (lf 7449960495) (lf 108863462883376) (lf 7449960495) (lf 7449960495))) (node (node (lf 85232590831888008332066826) (lf 878287699444989976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 9298185920734395400222) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 7231916385199915925512) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 990876586591518746) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 1026927929504596020) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001394393243) (lf 12013535351) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 720652913441243148) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658083961) (lf 1071946878650286116) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 999920072146010204) (lf 13221798021)) (node (lf 15503532199) (lf 1116987275252531244) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 1112485875318915098) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012121219110) (lf 8191246159524894654478) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 97316511015049) (lf 3195245) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026049777679) (lf 7379481341585722294300) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053962173398220994) (lf 8590909520) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449976913) (lf 13153992772) (lf 7449976913) (lf 7449976913))) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 9150422824656682041388) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 891787498379329544) (lf 15101255833) (lf 15101255833)) (node (lf 2040053) (lf 8117360113933724549152) (lf 2040053) (lf 2040053))) (node (node (lf 35736342732825) (lf 1116999922857476160) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977645) (lf 1112511162878771208) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 792710507479302156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 8781532981377116962864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 1008922874427998292) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940565910847266882) (lf 90165322604580) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16711983273) (lf 87971265249306) (lf 16711983273) (lf 16711983273))) (node (node (lf 945853788618670227) (lf 3506553) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16040452239) (lf 7379562406379015110684) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 630578723212591112) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 1048656) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 878296496611885096) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023575) (lf 9372080991117006307372) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227672) (lf 999873892657643528) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 8191345248612301635616) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893777) (lf 1135024766928781398) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021021) (lf 1112510063635562508) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 76974404534284) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293453) (lf 8781650074967428808752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793767399558) (lf 3539285) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550774947) (lf 1135043455203901560) (lf 12550774947) (lf 12550774947)) (node (lf 8486466157489772093634) (lf 1112510066051481648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 120957017227296) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261025489527685128) (lf 107212853870620) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 97318524493969) (lf 9371954881531346681884) (lf 97318524493969) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 9127690248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 738675008532152346) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 1008913530458210348) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526441) (lf 9298276011418640646208) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 107761535320076) (lf 14832853147) (lf 14832853147)) (node (lf 2089087) (lf 7305757420083579682852) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 711654512695427100) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 135799216537614) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 9530114062) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522845) (lf 990899678751719492) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p31814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44228f8c7d10fb3238c3ec4feb88a600fc2364fe79fce1d8c7f5505f8642417a8f7c9b913861e844df51ed8eb21e428f5c2db06c10ea6190841d075147a616f905ca3cf1dac52a51e58c02168a8f1c3210751478616f91df8d020a128eec6850df1476e15691d984020a2245ac8db1169475e3408286a3ab360c0a68ed6a3a707cc0f783810889233646686dc968b2d1457151d1803608b28d8c2df0d0246c2216c42d1eb9473e09e8d90a39b470c37c51cba30621c28e4c5190a2246d28e3c8090395228e46c88a2910b236c44251c5840208ba8e1c4590d0612fa8e0c685237f1a0c37c51bd809e02dc05851bb85be4602892c579224946e60278035016e01ea405c84b101546de25f91b58cfe19f437c51b3885607228d8c28b003602d28d7c4530072127c23650cda03a404c26b900ea03b1334265901c90ef433443b51ad8b0619fc25f51ab804212fa8d4c5850265469e103828aa34b1e2c2f451a38eaa0a2a8d0c92f03aa24da8c2c03b2309467e22c86f8a33b1a048cdc2ad214946661008282a32705448c98096a32f17cc2d1519586fe11128c9c4af0261464600d9166a31f004c09a518d897a0a2a8bcc03b040245e28c5c585026d1f8642587e0a313144c2dc5187803602c28c2c2ad013920264628808a307238c44751818d021ada8bfc2df016545f644885a2a2f71a0425f5179855a08a28bbc5790bd145d605980b5009e034a8b9c2df0d0242928b8c71b0ef145be02780b7015d45ae22984c3007a45aa8b6c0e9110145ae31b846ca2d30e348b3c681051545962c28130968b2d140498a54a2c7131405c916182be025a8afc02901194576399872f0bd9456e25784ab22b31ccc39785e2a2af05840fb51558182454e16a80b0a27f065c89f5151805201aa8a7c39b02651fee46287faa29b0804145514b85564526100822ca28f0ac418448939186224a8a2c4ad22870c941918024a283191c24a8482a27f0b7c05a513d85be02c289dc18b026144e60cb85e4a20b00c48825137832206541b0504f8472413a461c89d118544d6261809c8bd700fc23745e78bd612d42f35133896e12f42f248338e5e107c41947918e5e1e42898c3dd225f1d543bc512d8072127c237512b8e8e1c9c3cc86a50f0544a618f837b0675449e03487e38fc623843e751258c1216f2436c86d0951448e42a8870a24300c488fc08d223b13b488dc7e1109621d288cc419088943a604687db00d61f4e46987d291df43a447748bf91c622fa426c84d065d0e4e18c811b0725445e18c8392a22b0d341a481a8a22723c447751118ae6060408f510f86ae112a886d1030119442e3f2885591c62152884c51308d5441e3fb87d6a20b022c23091038fc2212c42e510190c6234c3f350ff8e52413a41ec8f1107943f60a18e66a1f739e46bf813b1ccd43e609d8e70a1b3436419750cfa19e0cba87bc6cf0d961b1481a50f5821e01e2879c5290bc9436e28686f8a0ef1c941b590da8847108c35a48818e4a1c04831873b21d22202418c255068a41dc40847cb8f9620c2197c317065d43c6397874f0f1943be4748876a1db237c08150eb863e0f941bb871d067543a647888d4a1c70dcc39290e2902f232c40b50e78b32046c73648d991b6236246fc7c911bd43963a78778a1c7096c39d90e1902e232c46e50df863e0ddc19d50dd86e61c9418b87030422436e39d832d21b320ac46b41af884a06a20d5c1ab06ae06ba86bc7d921ab238c4034e659cca050c759484f8f96213a869c4190895434644388b7919622da867d0c90201433647487f0a19742a43f750c990561fc2426c84d105723a441548338eb61e423e6c7cd10660d1240ac8db102922c647888b0a18f04041a290770fdd232646588c8a18b052472f50c38de20d82860c64906c142fe390833ca17b1cbc21187910f261bc41678360a177128c087807ca173122c5d950b7845218ea3f9c143027639fa3e4c7c90fe542d6190872f0eb61be219cc31f06710cf618f833ca1673ef43b18fb8a163101c3a4839186320e42857c4a300f542b645888f1102142ae40890a991e22202853c74f0f1d429610082848efb07fc123477b8afe04c219bc31f066d11363be86e10ef511262268349089141c6254809120e2219a851c15f214300f404b509f88321e4284ec52909012306460885791a6215a84dc3550889416e01e905a890711542415099807a130c04c509785660262412c8cb1049425616586b48f8b02343ed87c510ae118a849c7dd112323144485091889e1894231508f889e18940198462901f216c1ccc89d101d06361cc818d025d423615e9084a117161425f480d805e2034046c08301194226019824f091a421e022806aa10b02140525083859202c2840c01b002a41fe13c807aa0fb0e04225507b8a421b7444188e91199217e470885ea0f30d14414907791e220ca83ac26d00f541ce011801b0c8e120a838c8e10fad41be02580a4a0db09cc03d506b884a1d3c83050698fae419e47087e2820f041c1b047f791c21fda832c7f911c61f92406c21b0fb6234c40648a5914e2292831c4ef0a41418639785df0f21417e20f875b0751417627380b4a0b7130c23650598e5e1abc122864ea0af1a8c11d82c2a0ab09dc1338360972b1ca43958b94a0a70174243505186ca0eb421a504f8c2218fa39bc7250e6d) (ReplayFast.packedGroup 6 0x7c11652b986fa0cea95bc47b256b440483752b3a2be47c48a852b18b0e1be20c8c0c123620b549008195032244dc82a844306214abe30882390c7e1c2c956c8b310d618a2955c28f211247c48af52a990aa1f4c948d29122bd4a9e0c080a289f313e42c186f8a54b137c83b52a38fca1f640474795883e1d6c3ca52a18c5222a441c4345916e0d1294fc0af00ae0d82936c4db24d94a760878076a5370de419d52998a1e145c37c529789c620ca086c5690b41041e0868106a52b1f8404550f5891243d2949c7d701154a46018848d24060854231528f8836478a946c7d901154a2e01d82b301294a262268a408ebb1d741d45287a0ce028a3fdc7fb0fd2028a942c0c705524a0c00a8094a5070aa4903528190661aea93fc64708fd49f6236846b0a1e1c7c31686f8a117138c845527b8576421293cc49f08d54196294847e8247476c85282bb071a42148328122a49349242315277821e01fa938c03b24e149d644685a0a4e7031c9375271855a0252850c4c3214149be1549098a4db010c84651bb840646ea935c2cb0d6d49a639f91b4a4cf032413c8310a4cb1aec2f3863d0a3a11f2931c2c9016549862b78120a4bf211c47c525d894e168a31cc015050918c631886390df1496e3f688f4a45310ec91452598052022a92bd0550621495626f86470d69494e02180a2a4a30a5c8af524d85aa02ca913c4df090146ee31786430c2d46c606082d509ce02ca8d2c2cf048d45060219084a22312dc142510589c2016c05a42478c92091a879c27300f90af615e906e919f060446790cd800a028a84ec497090541de3238482a0c7016c428505184ca09d41b0504f89c2016c057501d808623ee3eb90672109239e26e88e691e321f428348e989ce46c2473c57921e520c6014883091c7020c88247c580621f12470c70320ed236e152924c91a7113c91348d189c64692467c08722212336394904e9197137484e46418e52190231fc7290c7d1186227846088cb113c232445f889e117a231c44f08c50e3e18c838e8a431cac29047858e56418a39ec7250e791ce639287388e771c9439d45238e56148a393c7270f091e0e393878288fb114423e439586320e52092c0870249048e04381228243021c090447788a211da23dc45108f5047e043811e814f0214053432b862e0caa196c31706590cc618b83308143021405040a3810a028a23cc45108f122b620190508117020c045408f8106023a048c0830121229e45390cc9157139c8dd48a789924072428c4df2281211e4288846904f214441347ff90a21ffa3fac8510fe91fb646d87ec90f3236c455484b91b621e23e3c84b0f8d1fae42587ea906f238c41b400f91c6003a444c8a7111121f6453887c8ffb229c3fe48a9919622b240ec8cb1039227647488cc81b323a406c489791d2239a435c8e9115120fe474883e903723a440d481f91e2207a434c89d11f5212644e88488f87234c3e1486391a6218a41ac8e110691efe47087be90cf238444b46dd91a21b7241cc8cf0db912a643584a8906f21a4254483590ce12a21a2c83906891fb641b83448f8320d41a240d98fda0362007c7c1001d1f1e3e3800e8f871f0c00747bf8f7e003a837c4d5010a41ba927c03908d944b6229912ca257103c89550a78e5e429a2f5c4530bd5427e397909e890f1154243447f88aa11fa829c45520a51e36397878c8f2b1cbc3ca478f8e5e1e3a27fc45709fd11ae229846a8f271cbc3c940df864a037a19dc31f0675193e398864e890b1154242448188aa120230bc4590c2d11a6229846888e3114c238446f88a611ba236c45308d941ce26f90728a631ccc298524188a64902900c4e724012e563928b94a0b7114c82d524d81820b240c580b3096e4292462c0c100b61384841489b918a226a13fc01f04fe04d2925c2a52149492642a87d0a48f0a94116524584521c8486f524384de08b2920c03f0982146431c8470a47f18348c4523d89be12fa8fec57d23f948ee13c8076a31313048c4523989ba43ca91bc4ab096a16e291ac0c103161dec0f9801901b610ec22180ad24670b341b052318c5a18cc37c522f854a0b241008283214a12dc34283a9016544e627285790c1244e2916c4e724570b5435a515389ce454a90ec0c7098a4872914c4432435020606484a301010296025808508a21f443f2886100d201ac05180a508f2039420682371061489e018829d0c4a1f12912c7550511486e028921aa44710ec1698310a443144c2ae521f818e13140af921d8552026a90ac0c32429486e0298360a433031c8b0c4c522c120c68a8806906e220c2851c4c1018e428a90bc345106e236c41182c2a15b42b412a5215898a057c909c035012d1f5642587d4a4231304851520f8a3a03e42ae520d82aa1dea040c10f04f201fe03f80110101482e38c8778a413114c2608513007e11aa903c68105960a12902c76b0b45480e0229150846709c41b0422b84660054115520180b20b8405851ff83360d828fec57b0df1433686684d109a640c28e7c4a300f1224e449869684f709ec1b04ef59dea051c8e74ef59b3a050477a483b868a214441d47f991c61fe28d3c2ad22e5435634191a6911f435444751fb8cde19b430a864ea3f31b2c76f51f78e221de28f9d1f3202247d63679022a3e71b2c3669014a213114c26084a10072)) (q (ReplayFast.packedGroup 6 0x50ce24884eca863004497c542f860a1122a16c4d527ad50ae26784eca85306049295427855a0262a12c4c108d1508e5048a0b08ba2842a10ca5714be1174538541f8e021ce2a0ec5df084a1e4aa0dc4c502c60272a0cc1ff097200dc0298024a82f18c4238c03f08e15056021937100d5504e0b083faa82300b4924940c904f209c45d540fa24613b2a06c491005a01a2a05c031011950262679084a24f010c8939084a80f0b6416e8360a5ab18b432192d4919f1fdc83384d9119d440e0189102a80b190c35a4fb38e621cbc35d4f818e460cf27b7c29f053a3dba7bccf811f660a647bc4f8185260a3c7c040a180860282a01c421083a459a479c747273e1dbc44b88f2a80314548fe48a1a22622826d2c29705220a546d253ff907a2392886c031221a11829fec4bd096a4fee398872f0d614fe6021806aa7ef12f4257809d002a0a229fac141011d1f1622787c4a7e7419c83753f1a43601f29f7c013002203da9f6c68910694a1e02192870fad4fae0a993cca7d305c42f253e780b6232a9f2c289050a106c16c8360a7c715a42658836a7c3207c40845c1809611ea2ddc5bb095e17029efc03126ed4f7603c807b047a4c4a9edc7810bad4f661648441061d4f5e0258478a7ab16140c785e4a7a7417c8b353d18052010c8a080a322a201a420680e305d208dc41853cf89164d829e6c4b1095e0e6c09a801f05114f2e0228478a79300c404553c7802200642bf8159097e04d4140809ca78b0e6c09a53c389ce46f29e0c6ff0e6d4efe3a787538bb6427a36bc0e506d204043f787f1215220ac29086d7065d0906012914304820d823a8c7510ea612fa9dec40f0f054eee171819501654ee624d805525494ede24584eca76b114c26084bea76713140af85b8a763113c24887c4a75f1a0492553ad8e9e1dda9d5c7030e754ea63a59116a74f104c8f153a58e0e16743b753a383c60f8c22353a180b61384058539f8e8e1e0a9cec3f122514e6e09383a8a7331d3c3c851978ad2465a9cbc085030215cc9a980a2a1df031c04d50918fb61f6442b909121de118a40dc2550542206c40953958af2138c25f5243807e080431b9242a72700bc14e808ca7230004045522f91b648ba9c7c2b301394e363b085b6a12f00ec84b48c78da2231c9c5c8b5110a4e2631f86db0a4143be02287d110c201a4035847b06e243ba9a0c0450ad24d029c3c817105921ae12a886b0c514e16022802d089e1f44430887100d211e427680fb0bf2070404588e30fb6220c42b870b08c54e0e060819703e948d60aa9234a70305549bfc57f0b7121ae4358812a6fb12f42dc537ba6f2446c9b0537980524dde0a4808aa6eb1f0427653738afe04d2084c11102120d829b8d2870f9d4dbe39686668f871f0c3ed536d89ca065c057536b832e07ca9b4d28710dd4d9e3f58874a6cb21bc8339252a6c705cc05153618bfe13b23e0c7d510e9036600780d90f814d7e4318872a6bb15bc41b535b832e46c28dbc455236d4d668339344a6af006403e53558b0a06c29a9c7eb10d94d4601684d5091a494c885d10b08c54cf6390933ca5871a049614007800e01aa9a4c48d005a4d22407c75523c5086e407821aa69702ec9a5534f84920c329a5c2a926954d360d280aea6970b2404c80b10962006c1425349a112189492453258b064c929a3c583097d4d1602584d501454d0e2968480a68315b42b5802d091a11e403480e508c2118c23c847b0a0a184483d533f894601fa99ec225067145be8b7842123794cee27281a722dd4ce62ea851d090146de26f91b68933015422a849911954c7601a931ca11b136c8465337898a056404b53358ec618042d351cf816e013c01a91cea667125c952533180b64cbe22a84971195107e3ad841f0f1d4bd609b92f50bd94cb652b8a6708ea29ca995c68525314bbe0bd85f525dd493605d924ca653043497493278fd62252992c685097d4c8e0b99252a643144c249846aa63f0aa404e531d818a4c6e1548098a63300f42618513093a11aa98bc6070b6d4c560d39174a60f013c983427b84d209ea989c11302160d8293ac56f25fe17d43fb9274a46702bc91980b0a62311744dd530f85c20b8c1b0530d8c0e16e28f5c2d723d54c2e0d29309834e0d82919c421246541d601b804f017e41d2086c5f502194c1e05f9082a60b1f443ec92588a5f14bc27f530386c21d0c3375301869206b297fc1750ae6047a8ffc2e322e922a602b805906c11b7601f84af0b12161c31884708aef067c8ff45758aea15dc284887d0db921ee27786110a1218a4454887aa1df08e485688cc910713bc290850921de220a97ec83b111614843c2856b0b414bee2b781730ff6047a97cc01b045d4bde3e6881104b54bd61d083a70f1d4bce28088e2a5e303f441d888aa5df4ba40e392ed90121fa2975c05f06c14ba626c817b01454b9e29284fea5cb012c26a817302764b8e05190690115491e1009246a5c3010c0345103a206022a96fc68121154b762f9859ea5b7191c33452d98c96121296bc28f01194b561038616a5a70b1414252d1882a1112967c0bd009e44f6273913ca59b18340f7515589ce4552881d10308c54b2e3f292c98fb20232963c47b05764b1631e86b4a5870b7c14552c18b120e9c09a52bf89b2450295ec24900d54a9e26c92a68407080c3228616a577) (ReplayFast.packedGroup 6 0x9acaa855618ae605d4090555f863e0c841fe555d864a0c8409a555b8bf2180c81f55598e4244a2958c58925614a3e144928f0509555e00f812eaaab13940cb80b2aaa7005c0118228aaa30ccc115529f8e420ce289bd137253d553e28685beaa9b1ccc07a8360a6df1cc49b7554b86ee5322aa4c7bf0f9d551ea83886ea247118c8919518843700cc10d539789b24e5a93ec49d24f94bee09f92faa9e343c4a7854eb8e1e53aaa2dd45b03554f1e26293c6a79f13249e754118922504293ac13f24e94f5e26a93d6a90f04fca4354db8f56536a9fac29f27e93dbe14b8f6ea45f030491753a386ee4e8a470c31711c1497e20b925ea32702e48c95483818e520a2e0c4d50b81532e20594caa8cf0aaca3352d58d064b52921c2a524854eae1b593aaa753102c9d453bb89ce4eea973c58125cd4936273924ca96f1314a5b54c387c6530aa2cc03d28b13e061bd8f80a73b1c749ce51bb8cfa46eaaa2d12308c5550e30685b8aa831054172553f84e601faa9ec5690ba954ee34f9084aa730b2c18748cb88aa232aa9bc2cb23551f0e18e831b00621f0c9e4442388461ac2a9ac44f11c544d601e9134aa670114a0655318992123ca3253178af24c5aa97c57f02b616fa0c6c153031954ae0c7952aaa5b0a9c1cb82c7050554ae2c28153026154a63278668aa4f4c4c03e507f8072128483f55258d0e20d2a91c8d91081548626e84beaa3f122c847551d806a0aa40628094aa3704c425a80aeaa33132c2f884ecaa2f14a424b927eaa2b016c99954ff899653faa89c04325d14ae638b92b8aa2315a42d1519f88ae467aa87c0bb22a5543624e916aa94f529c837550ba58e1f3a995c05b28bd470e22984bf23864caa9a7c2bb269d42563409094aa131a04916550788a215a42688834aa0b1ad435984250cfe4182a81c57f02aa48faa80c4e327d151860609460a64313049905365899e4d949b0537f90a6217483387d5210a0bb4035475d898a4dfa096c12d0eb9086e10d8462a9ff17e427653d7891a4f5aa7ec03d0a265162a45c17b09b217d42b4948aa9f7133c9b054f989b2028aa7bc04f017e454aa7ac28f0121497e0e994368d73102c3a5839124be1e0a359c6b9096e1acaa79c52b0bc953c63c9883308320fea9d7c2cb275d1dbe3a4876ea9df1c3419754e38e1a0ecca7154ed8b960412a75c599288153a63919128a9cf08ec35190fea9cb0dcc39c54e384320cb2a70d0a911c9537e2d883f4a9bb019412d54db8dfa1ce2a6cc23704a9535e384832ea9ab1d2488b54d38e8e1c9aa68c4cf250f4a1c92c54cf912e235aa66c4892219532e3a58726a60b00a4021930500d50de61bc872104460cf2a64c417088d531e1be871706714b1e26a92c6a98b0aec18854c38e46437a254c857095153064898024a2330e0c88c5193831605448c98097003212ac057548ba9161752a5fc7eb113d0e161c28360a97b0f9c22454bb8292023a9e1c2df278552e6157941aa96f058ca5154b582b2027296bc02f25ad52ce1469172a963192c3be54af8afe4f12a56c7750df1453e2bf815b229d52ae1b091eb072e0a0aa54c33304e208a2a53c2bb23394a069409166a8531364a1454a38076528aa52c2af0139528e15b809ca943138402d904f090205c428e85d4a93f0dec19b549d8d021aea832c4dd20c9526e2949450a5eb14a42c2801925e949de0649276a93312c414451cba396168aa26d141046e010c051802900d2038c206944ca92f12ec0125495859202b2888c2a922214f9e22a93e6808f011c0bb80a2a6e34dc4034549382e2109c0e454918f0229728e8c01123a1523e2699464a91b00dc923548b913e1fac05154898506007c09a54878ade05cc0905485826e007c14151578882455aa41c15d056a0252909c4c502b2484a0c4c0db031204c2091c2ad02455206157947f82ba0252952c05b254951f6849808ea70b13249c2547b807211baa3cc319081220eaa3bc3e9089951d60bc9252a3570e6c143439f8b120e7c8d553e989aa4fa29a5c7db0fa61f5c42f804509a601a49078478a54319cc33d92a0a58f012c833885f258e4212888c0bb05924d2c04c8011002a4444058534b859212ac2588639269551ce2b7813f023d49e601a84c324f151c60a585f50ad24812a37c02d092211829eec04f016e45be8de916f27b951b60188460a8d712742899424a67315a443390670bea4ba40bd804126714fa642f906700964f5c051851d27d151a602193d1042a4542a33c20107360a22a32c04508f5518e14b808ca8bb517476e52958b464a5444a5461832e413aa2fc4550926232a883d107011551762648ed3099e381c02d84cb265e51727f5c4951fd5517676c84cd1dd50d0e1b48100820b03a43c240ff820a0d0c07f545b803e036ca0181b0a5b3017c96c52eb80ba4baaa2cc4c308d5514ea298f650bee3d62a2bc425026d4dfe0ac937ea8ab01c41c28114a8a7180c2fd902ea8a315e426e85e2a32b0c1c8ca544f8922010c26787d70fb6419c3e99085014601aca0680e3081a08dca26c371218d512e0a088cea6eb4dd40345449808a1234034544784de08aaa22c2552887438439d544189de142291ec455247950fe3678edaa87b010c26792530fc65032a1dc05b09c2120293fc4df24fd50e63618d60a86f0e0422351aba35604d2a1ac49308d1))) (q (q (ReplayFast.packedGroup 6 0xb6c16f913d290202ccaaa93a10036015c8b3832107520d8408486ef0dc21d0c298851b0ac145fea8d91928953135cab14125824a57849e99598824b001caee80b9024a139c8bf4125800e4f4c092818b1cd50496aee81250076001c0cb95e127a646f49fb844f095146f600880072baa5772092d5e127a60494acc44a99f9e3dd47e984d709510496af080072bba4f4c16f91bd2bc615bc0b880b909ce02c400d91a71d42049474751bd85be139c8de8cf8abc7458c76b55e1a7a63b6a8a2d4670736054c25e8132824b423c148824f228a214c00587f70249577e3409167050a0aac82f88aaabbb4f4c6c146af8d5e199aaced5151a894f4e00393d32b3912a604385730ce612a2aecc68708c54f4eaee95d927a656c2aeec6cd2bb3576475355db8a3a05c4a9e551b8022004c05c818b02a2546aaecd5ab27a702e4ae980b92326575400d82df29024f4c455547f856e51faaebc7330e5e179aaeac0b92279574e008913caba302e416f9554ab9f09ec083807e895312a484747c98f920402ae6c88b0fea0402466c0451199566e2fe8deea54346d421148cd805a4a8403546f5a8821bd4466509d89c24272950d3cb08f654cc072959a8cf319e4950513f89ca44fa940c6812501572e0c5920cab8f1c8419d4bada9d20cec38e85ba85af1cb42b14007975a0b5cae095c7000e3a82460c46311821a5a003ccf91db6001c7478edb234e4fda8e7d1cf08c55726227885f268220d210dc67309a620d2003c02d211e1894148824f10ba086c3ea8006a0f71414281907aab8f57046c155c58d7e3f7aae1c02d10e2215423188730fa621bc42f804528ca54cc03590ad919a08e407e90acab8356dcadfd49d2b7556f62648fcaab771b247554d2b8d9234aaadcc5250df156dea4e8ea6ab6b05d42b985d6ab671f04a1955a3aa2a3f1a957c045099200b4438886f10e6215442f87d328de118ca3292af00d5566e3c290d111995616a3c888aa93b1b343678ef0a787016c99995aaa69b4c3c7c9533baa2a408a987c4c9008a5194035824d18f14ab63238486a4271b3467f51cf8c32452601d82ad229145be8dd86f8a2d31b3c6b14c798c224ab431f4c77913a22cc46646f590fa22e216bc2d70dea2f74659916918f11bd616b8c0f0d9a30c216dc4e70e5e1cc416f949c85af2eb422786f522de36e47e88f3d016e4f0c7e9867305b63dd4847885310b2224416b8fcf09ae558c78192132b463f3216bc03518ee013c272933b237a0b5c9a6812aa2df1bd48b791cf27864fda35dc77f0d754c26987905d2b0a4c228e7c6f51b0543ce01b84a321e545be37a8ddd2786566a37acbad2b3a1bd48b751458c4a086a16dd1cf2b66013c05b80350226042c16d9144ab6746f425b919aa28b0b5c1b082ad22894d3605b84e526764d3413d53dda1c21ce237ac035009e128c8dc82730d9a1bd49ee84e72b631afc75446f588b61b9437a914318ae18ec31289c8ab5f17fc7eb55ad800651ca8a2d145013145be7538bad2b3a128c8b784e72b571b1c77755a9899a1324810516f806a02dc027916f121a450aad0c6cf1bdd56766c495938d9a35ea444c8890f09549e07583608257128ca9340f181e204aaac4c1751835560e1559172aaff03d40d64c1b827a46ca5d6cbad183639fc5da8bb9091a326a5dac49109162ed273fc4e11cfd306e5d68c1b184545a636093c31971306e39987310912013c242848b183504968b48124a3ff139c16f9175009e563c0cf819b057209ec1cd828b002a08148ff4dc18ade56725eacbd52afe349a5eac6cd2b052eb66e08c1f091212442458bd517821b345d64bd58dea1b9422d804f17aa2f5c65080b7006a46e48a1827318ba18ec312891497ab013c22a9143006a2f943668bd49b833704ac495932b41569e2468ecaab4b08cc95d55a3a8e2463c75855a19d96123467c559f898a05648c2559d827e1682054c019098a05643bd80a9012d52d626294b4ab275624244959322de139cacdcedb2b334fdc7505597840a091aacac5650aba1d0c2f0954d0c921aea170c4e52b2a45d417182e126255656139804f034e02acac29312ab2756246c15591802a459aac7c04f09ce0b7c340905d050a066c0cf8015040a09ec8ffd1ff00f9561e100958682c7181c262857902c616e2119c26304655636245849119ed562e06d8136ab1337042458e9f09161b34768558787360aac14155858c921df28ffc113262615dc8ff4dc19b823b6c24492a52b0a3f567e986bd1fa917560ba85730ba9561624492a527ef1b0476e518f855e0e6c0ab93cd27ee463c04e55818afe04ca98ac36123d64c52ab1c0872ac5370624492a509223704ac08d272b071afc69455818922122495286cd2aff1b1c6b04dc189c21224952916f2afe370435f8dbeaaff13848b792a50d9a1b1c6f6412b883a04ac0d6516f809e02dc01a916eaafb50042dc877523f950062de94010b7555ee3009579885e0722abbc1471cf955d616880b3082e0c3a862c7f3218a39b295dc01325754af602092bd23a155ce8498090a69b015c9a64e7f8e621ccc02d84869cef39fc0a68e76832b03041688195015934262b785691a1155c62208ebaaadf110c13b8312aadb1bc43c84f678be217f47b3556b8e62121a086c149021955a626993caaacf5514a7f55658996558e2b98834aaa3) (ReplayFast.packedGroup 6 0x9b4a4651e584be0b141844c6f80864dc23ffc72f0d65164e2b4859e89e313c42c986c91c11164e6ff84f198de4aa406484f10b2647947ea459391a6347468a44f198de4aa427891e50b251a363648eba8b2703245e444f184de4aa4637829f051a03247588441061633e40d982bb09e2136c9d78edc8aeb4ebc96744f1853e00c4041844f22821f943ec88550116118c23086210c361a3441b8c1d184213c42c985750a12053c3ff887ea3eb1f443f293d0a1230804852828309620f642df4bc98d7e1b245e44f8f8d9238925e5d2db21223e3a5e4d3af1ac922e6018808d04de1f5c3e28619089e22e46a98bcb1792133c35f91f51aca159c96d8d49009a54046af48b98d921af49584889911222e2954cc6f053a4fb4954808128fe520268ec6c91a39520614e8e8ea8ff479467852a998de4fb404092a8a8a70c7c19083f4a55309bc14f91f91d62479495451bd829a3b9a66bd15f0fb246f2637ccd727da514c63753158d7e31c64698fb098df06cc0188081262a02344698d1d18e231bca27545d82e23f92a29ccd70d923f52a07c2a5061934c62b48d3099af4ebc040820927da06cc1738031281e4c2404686bf1866335ca278d64a81f4ebc36486bd1db942460189090a7ef09bc17386c9006233b49f793b10d32023430c8c5925b639129f7c6bf1cb94b6e24b92daa7db38243648dfea78700c4231861922954d362318619248d479614f86c92ae24792954c29f23f24ebc95442bf8062457c4698c5f18c60afc7cf533b89c6425298ac8d31f41424626a9090a61f457c8f892e0a613354c65d8cbf20724bfe15f915ea3f311048fc52d7831e054c1cd91a8a59f136ca2e42bf89b6010c3eb87db20ce1f4c0519085057e01a2958d3af1aa1216e4698e1e8b2b020c42d885310ba230c41a87e10d2e165404852af85960c2a955d2b1026d4aa635f8d32a3ff19a431e85c0a3f30ac418951f58106133ca924c998062136c64c51e580860a34018910b05760c2c124806b0d224922885c031099e32668a08691221532560b881f09063010c3ed87d30fae419c64a8c992026136c0519141057f038c20682bf106131660188c58a3bb137c3239094a37b010c3e887e522a2450412494c4a1b7145486d519380b612028bac14922d31d8c8f250d5851643548ee510784e6452a855d3b91f1d41de27f91b4a0db17d4a8845758ade15d2295c4a31ea1001e003852b1d413f960aa95809fc312349014fd591a63a3a7e5c4d12ac514ae295800723f13f162bb91049a5704ec8838d2a9ef704ec7354f4782763b640d08e6a9e771cfc37c4f378afe04da695c13b25fd14ae0038eda866714ac9f740078666001c450d5b11d4d001ea8a800709160cccad186c91f9515c69f685a28667001c24584910d8e1b34199959d1ac10cce199800709121b1c36686cf0ae24132393c7190c7515c6270804f20ed0cce36686cf000e122c811427b8e4e228430241a586660e2a003c007034a09ec75386bf0d9234ac7f288d30062020c2278f3b0ae21a4434584632a2a214c42e88571e6e217c41a87d510e654c49019533279650cc11c837101ca171427a82552156148279dc6c92a2a56f22b8c031011a1b2435f90912a2a3f2a026c6bf0062020c22787c5011a443489086210c361a1c3eb883510be13c42b885c5113a11e423b88b3009a18fa79bd4b31ee53216438887325524aba62cc4c9212109ee366827a98af05842dd427b800e069413d93c318b200c434c86cf22d232143eb87db10be1f4c42b8c5728d9321696b8fae98e7062c8a24c598d8e3eb481092ab1ac1315e231870b269a4aac99d427b84f656aa2eec37706c109ee0d2800729661b3c34c82090062023488687d70fb6217c3e9885708c61c2c8b4930f267506962ee827b2b624b3c0d245dd9d4e09ee36681a5259e56aa0d2c1a504f63a9ca8a95b084f71b3413d95aa85c3132c823427baa2a069600381a51d4e56c402780310112234c13d8f731e7631d463994b3011a1f6425190f310e23d44a7f82e11f8909ee264808911a609ec25185dd051a315a2eec6c911a61f1489086191ef617742fc8f4698af45cc62c8c572b1e3be213dc8d3022e321413d4eff8c321f12642c6c911a600c4041844f0276022c88187d70c321a1cab28f7b0bbb013c13990f326de044c0858fe1190a4c2213dd1bd1e6d069636695ab23ea177427380070112132416d82df0d0245d4251906d034a09ec8ff8ef786420c8c8b3427b9dee3bfc796828f1fa9069634082df05b6139c02781a1034e06946258eff04f60a3cacb910d22424c4c28085ef2b2941b6273800701120b7c8ba84c9006245cc8de828d0342023489087d928a621c48c94f51806e41b22eec4e7000e013c0188089089e0b6c16f868122ea4fdc7a88ca10276022c47187d90a0221c4a7f901b034e0694251827b2b2e4c4c98a95950e8617742b053f78d020b7c16d811709ce013c26486cf11561ad4212864909464fdc0d6810b01ea503c32c807d10665642a07c5610ac614042f7940f28d94fde2518425034a17842ef8cd326260d849e9c7430ac546f616f82012bbd464e7b594ff2091458e9fe915c9fab17e48904007a7a6001c8b18fd51fa1458e00393d327ee5782092c03b28fd001e00395dd0172574c09280070912577405c92012776139c8bf845b22c6)) (q (ReplayFast.packedGroup 6 0xa0c11584b1097a1a141c6832701e23ac49cd814707961d843b585bf1dad03c6152826f01e10ea61378031011a1f5c3fb910d0a021f1430c81a10b8605c415282c924960804141822b097a1a141c683a91e8e0f5c735909124c23b5a329c85b1fa9069e469885b034e09bc74741a790b60a7c758828d057e3f5432993af034d194e164924b040212dc14180b50642004402c80572952308ca5541a7857e216c4608fd5053e3ac4146804d1796194c0d380f1a4960804ac384b1097a1a0c342952d050606b4078835f01ea2ffc11586191ef6440a5ffc321089e0cd41eb83d90df2553c27f90c525e5069e0d385c3053e3ac414680312496080434282831e8e1e3c881808b0c321a543eb822b10be0f5c1ec8acd161a3b2c76e86ab291d194e146885b053e3ac45e582bf11823f540268e7f00b652c45ff84e10402561ca968283035a03d48c990530ca60c2c1e6822a97ff170c10082831e8e0c84881930b0c324e0a5e5c2c9057d2ee642f87d69183216c0268e7c90b7216c5dc4315862a481a42dc85b11a600c435f82e7011a316446086c91f2e4ebc018808d05ce1afc62c8ed29183216c15f88c12a2a1afc018808d0fb221c4a7f93311dd5216e15f82e7051a216c5e58c5f0d7e2ffc8b98ed298bf0a3435f804d22e63a0a5e5c85b057e23049d786bf053e3ae416486bf0062561c5e587db10ae1a442314bcba1f24962460c2bf009a1afca8a8e8290b70a7c46982e71182216c35f8bff1f2a2f2c7bf4bff91a6132402295c318b250cc92c8691038250425e5c28d11a61a04a9b8efb02762e7e34891029183477445cc6bf11a63a5a42dc8d31063013473a458d916e539a15fc58d057e013404480cb1062234c68a826f281d0afe2c68089009a032c4188dff10b60afc018804322be1f6c3e9806b0492503a15fc0310086457c3ed87d300d609243e2861911a60b9c62f8c63057e4bfc5e5485b851a216c7ea458d9062022402680cb0062020c227858d11a623042678b9f0d7e1f1404691210fae1f8434385ef10da159c45c85ef1a1e346c2fc8d1709c6545c9f48d12973f234c146885b19e123065db858d85ce00c4041844f11a62e7c267804311822ffc9d8930f22be4434364912121d20dc43eb87e10d0e08dc12a906710da2064051858d114a171c0dd860497ff20c4044804d01960a3442d88d317fb1b2474c4bc9899e21c443788730fb2419c3e9925924a606d49704b9f9062022402680cb05ce00c45cf86bf011a31645e48b9f27ee00c404687d910e21afc469804d1c1e388ca7f95171c412e7e14688d31bee216e137830c9063216c5cf8cf905760b9c0188dff11a62ff4987915f0fae419c83782cb10612ff66ff82bb1faa4ebc64c8edc973f2e7c5dc4bc98d9239125cfc2bb11821afc1658a518d92397242dcb9f19f22e7c24b8089009a032c173803110b6234c7ea826f17921f1451b861905f20ac496d8cd714a23ac498484db085e3d6a5e4c2bb00621a44231885320ce15d48a0485b9c96216c1378bc90f8a186496d86bd1c912f261378e4b051a0a7c75893af04020b1c72493710f2652447234b9f973e2ee64698bc91a392ede3648cec973f125c15d88c1173e09bc36486bf17fe2ff4a808e5c976b03ac08a4b9f857623044698f8e918300c4267910b203a0232278c4db224d013604084f101822ed49d0804d118212a62549015091a354a254c48b092235220f6c15303d90c5616a916711560a9c3ad83a8809b13c425484e72b1e030416a955527424eec460956d0cfe1e44359873103220c546538cbd199a2e7c264804c895313c40608bb5176e230463884f101822ed42548bb784de5662254cbb5176e13c406093a12aaa229c254459586420c8c14544a98ce623042788031089e2ee46a88625211e1afc4298595198240cc254902d18c23c9a6a8c6bf19792ee635f8fa0976f0a7c14688c109e203045da9571061d2ed616484f09183020427888c10d7a2ed45db848d118a51125dbcd51176e2ee40c85445a026326c64b8190976b1af4460808109e22314248848b1a8e2ed45d98190a7070ac4aa8536d992e12345db4b7d81825554168860b032e575c9b6805909ca2df2460c8c1054a09bca9284f0a46b0dcca224c618c1a48d25bec109226e110c9c148c189e20304018845b0d7a568cade95a705aa139c9dd956d0ce219f433f87910d661cc40c886e50c76318431288c10eca1ecc3cc86c91d6211045be4c61ab4e13c43648c60ab4f1af446995a6ab7b13c414e958f2b4f1b247cf55a3ab2213c2acec6251181566691791478882451aab6c0c105aa55549dd93fb2ada1adaacad15500360b5416d81910642459aab6d56d032131866328c610321564606082c92aa954960609525245d563e14691550036481aa92c44105920c22627c18f247131366268c4f06c1544626c8834aa03191c99984df24fe4b6c33685270c6a1d0c8da9524a7db0ac418544f1aa22540427893ed2a224774ad3558185960a9c185552588464baaa8dc2a7240d5446278849109164fb404091dd0d923522a80c08119f1531604094b38d7e35963648d64a91b18ec33554819f3e1af47d0547f8036005403c53eda7da020468086bd1a054fb627884911dba12449675371a65e4194008805d00be1cc411494a9063e0d82967c6bd1dbd4ac63778776a553) (ReplayFast.packedGroup 6 0x1f8444f40bf821602fc027907e8217326408594f71d8d41d6229803922851a762b981750276020c26b8d2b011600343eb88672aca1a742eb4fb192e6085c4c04e658dde1de264cc0bf009e41fc0858ebf0d7e02fc027907f02163b1262cc02f1d152f7613c90ae8217444408542c1986230b41b0410b858253dc0858d8a97b71b246f8410b84f20b0462c8bdd17b6013c05f82c9015a128c03f90810216044c91984b7219a3ec262cc2c115a31afc6c44abf806e3262232c85708c907b60c581ec828339940a0814d1cd92a8609d8e6e866f31649e742c189460204164845b218e15d405f804f0162139425b80ad04f201fc0858113210241d4a7b806305ce027c2ca90cd0516460419b8e470f2a10741b081ad046a049c5688ae7157e2a841b3840f05824f8412d51938ee652b2863c2c9218d460639687310dbe1ba4a4650c7817e1224863804f210202c425b90cca2e717fcaad51278c02409a87cc1491dad43361538284a1871b9c86150c7817e013c16480ad09123ec613c807f24be0c42759c42f079139769aa81349c9309b401b8201248a4aa2723ce81028e3ada70fc26b04be0d8264ac173219a51ca642c4c9276d31a60a48eb29037085440d4c5f899250cc2648031010621c443788730fb221543e99291190a118c23095c90e16140c33c4119a1f204642ba80311d023b6c2678c5f1dc632544388c6925913256a158c718c063bc2634c28d0aea00c4438886f0fb2419c0458139028e04ec75b8e6f0afe453c63888e38736522208cc0810aea33fc08c90f90aea022406588e318563b6c6178fb091c715d47408c2b1db630bc63484cf1c8e49641048e488233046487c85751db606cc2ba8cff006202346158c2f289d046687c8575023233fc76d80430aea00c42278083099e238c881808b260a1f0c3ec8215185e47d2471c57511c6110456fceb7029a3b8a471c139006232542318461099e00c46158c2f1dc639742cc94690f8250aa08cc57502323b6c2ba8eb70532449a08cc5750882058408c8edb0062022c3ec88710fb61f4c3eb885f20ce113c471910328563bfc70f8d631a8a1eec24b8ade823315d476d8575023233fa64ac04310a6217442b90670faa21cc64a4119899e0584146844128a615d401880831862431c7378119224f3a549d7911b9dde442e3618ef0a1f315d470250c78afe05841cd9413026a1dcc3ba801f01ba46fc1444f9786e2010c8a080a3046e3e5a855c767232d23362649531119a1a6cae45091897a16fa72ac4cd1ca9414e018808d0fb6215c23187d910e21f5c42f9067221a3bfca154fd5a0ce217c77f4fb1a2be00c41d4944e9f2f038c20690c69f1f081414548778a1221dc0804d178ece169a59cc26f248d082e9fd8d168233010c2278b3908c6214c42e90670faa028c9fc811904161f1a59cc215041e2ce27bdc17328e53d1e30190428937126c2404eff9796354272ec7e520ce215443784610b3250aa724c7d923e9391e2678031179231bca194e458c06358a634c4cf051a15d40188bc9285639142318c6f01164c143ec821518d131be0db81c118dd3916429885d20ce1f5468c4b9fa0ce2e7a712c81f0585388e2f784ec9c3f010c64ad2e1099e50ac05180f90bde325268cd3f9269e4502636c04327f2133c9a7908498d33e742678c6d18d247d468c4d1d89b615cc0c093da9673010ca0a806b02325522597cb390f4e2cba45cc6c31cb520c60bd93448aeb03c4418803704f215d402680311172346c758829f1a39068e0d188d09aa31704a16934520de08ec87f8d49a1a253b245cc83111720a7c4188575275e1afc75c4d1d81221f6c42b934c9a2f0d841678311197b106435b48b99a2e03c2418c575009a00c465e88b91062423c42e87e11a360242418c0f1117220c4a7b9480917303c441894f71171234e3648fb09063234c07884a31a3a20c465e80f104f200c404687c50fae18648558e1f10be47fa68ec83111a6520268dd5771d6120c665e80f104f200c4469808d0f8a1afc3eb861910be1b247d893b9094619a431e8f970b823892167c2cf106132f62ba829d053e3a222baccbd01e215d468bceff2551344e21b921a999b1cc4396866c997b234c74785750f8a18640788279054e1b2498a92072b024dbc00d80150646081421b812a99330c7c19182288aeb03c42ba804f017e0a340269307059212dc27280ad23560a141438015072e06b4075923a8d0705c49a245758d06326466680f100624ebc954861908c6440c429813b0292419c68785751cd632f476b4d0f8d92335e35f8ef2999b4ebc6ff8cc18d7e381a64cc683009a326473e4cbdab0e31c48a74c99a75e013436486bf1ed931c60b88b9f8576029a418c2d306c11a0e14e883118e21a0c5cf4c71853a3a3c14e828d173e04e409d8e610afe0e6c09a801f240e318e35f8e9690630a744184c6185960c3262fd4fb18b3446c9ef4bff82b652ba5e5d06f0d461702460d0552605216e07288828d07052474845dd863e1772329c2cb22cd0f2e8ee8e8c875302343ec88710fae419c267930f057f494c0dd942a84570b2c8c041a7a40e006c82e40f190b633e401882bf1182069c3e28619011a1f6c3e9865310b603c4164924b096e0a9416492bd016903c61d4826f006202343ef8849221a14043e28619009a0a94164924b0402)))) (q (q (q (ReplayFast.packedGroup 6 0x175644c804b08e62e84267832306420a3434e85d518962f0455f8573027231ac141802f057623ec04545d5851a0a742ea8573181117561a8834f068e0c8c375835306420c9403085d517562ebc141803f08a6090234ec089099e018c014848f01962f2434e84ed18de496244cc351069e0d1c1a988991896194c35f8c4c913330045d084cf010a0d3c1a98abf027230f43eb87dd20ce22446208c4717662264020800917764cbc0d84bbb86420c946288137177615c62b385ff0ae1226619083251131311e2678321064a010ca68914125d205c415d8137097a161464f86bf24aa332a620cbc1008653449748171185130f609c9259174930966259393187a15cc158828d1882051c0474c01984a305c6238c0118a30c841928f36988f0d3c1a98499036130a619083251896462c6644c25984a2e84044834f06460d4c190832518022afc0b78499036204dc25e82a70511309665086c9194d2fce8c6813697d7312c3648c5085830d441a7834706a60b025f2d09921420ad40b44bd7898a4c725e7d183099e02142ff813f0ade20dc34485a2978b133c0b992530fca460c02180850bfe04fc2b792fb0b460034344883697430d3c1a98351068e2e84160832325061afc61a4ba197ca2e84329c3230642194a5d0c6bf17d52afe1a7835306420c9409793552ab922b69ac87d691334ba4051938d17791d361908325188e462c661469d8052133c3eb87db20ce1f4c68c457384da2afa06bc0d718090fde3ec88550faa4a4206bcc0d01ae0fdc34e857300b6517c61445738e9a15cc2478c168ae715cc946474d982e2f5c5e784c9017e4dec6148c250982144c30385790b7204e4456860318711a761fb80d7181a02fc34e874d18222f3c1a8834f068e0d4c2ba82c08e9b1bdc5d7848f190d1bde24890b88d3b016c9978c288bab4d3485c857487ef444460640d7981a0d3c1a985c307ee06b488e834f06a6170c0d680bf06460c9460080d70ae64a345d0845500b6009c012457386460c8437b40d786460c8406a8899220a0b545f586c317e503562b981750bf2132c014869d1a5604ec00680d701aa49643eb87dd0fb21fdc4339563101221c4ab085d50bae1d340e494ff08061e9c3c1848f11ea22142914ba18bf22f1434e8ba0a51b02fc5e280f11765447605d924d209e30d40788c1687ef303405f911d184a0fdca8c88710fb24a348888bce97af02fc5d2489997ae03c45f586f785aa459a1fbd111179e02fc1a98347022a122488e85f90996170c190832502920fdc0b7812f2aba05c425c8899251a1f74448810d0a021bda946d3791749226619183252876016c28e80252a7a009c946889887ef02fc1fb8ba48def122437b835327350fde0a480bf06a60d1c08a84890bf2132c2e186f724b2123c3eb87dd10ce2244086906d0a021d84952817107ee4e6e298934f8c1e15721fbc321063e413c88282fb06020fda952d53d0a3a50ec60b511d817e0d441a7834706a64d3c09c8159223a12245d2848f182e4a9461a86bf058144762fc84cb115b2e945e7911d24b121361b283ad109a22b29c6c17123154dc602a9074867f0cfc1c8534f8afe5572698c34b06aa111a697cd311a5d4d362488574a103052c840534b8e421be2402c1c72a7a219c4025315a06617d481652cf8d7e4b3a984c2c9054e238a983c48b0ae94c0e25a85bea5ff00b4246808d0fb24e123aec5010eb9134e280945881e3444426980f11b052eb61bd8baca18f17a429985ec9543068405a40f189a602fc0788cf888cb11943ed40f19542134c05f848d01e23b6a550d0c709a6490c75f44d395a2134c24580bf01e2431c67f826f0062122c05f80f125fe0cdc9c287d910aa4964046846302720a3430c92bb1dc62a84a578e46a5ff122c05f80f11d014b6e06e92e689a7134c86392431afd492e8fe938c89a7431c92584d3017e490c67a44d389a647d48ff44d3891e134c9bd92431d81492e86392431cf147d631b946aa1d318dc24e866ea18f43a48638e8f1af202fc24580f11d29431e874845b218e47d45685233808a122c438886f10e6215442f87d308c654c403586190c7a092433351f5a1d247d4919848b017e03c4922c6c31ac548ce19b8083091600cc2288045270a1f6442a808d252251bc23187cf0fa6189c107885f10e61efcab494ff01cf039c44151f58d863a12874d0e91d1e1afc74a50e9a46647d4922924b21d235dc964c29d1d013dae3618f6aa1d3492c6bb848f0056011426984510106023487487d70fb61f643f0825110be1f4c43895312ad201a4276869b01ca21b427a85c524b75734290524b80564b6c568848f0056134c9bd829d05323b8c24e84c10a2651ac235862d1d6e30c46168013002a492c9648ee924b639ba96dd2db15a14bce3618deea5b7123c269937b011a1afc3ec887109da17bc24e934b0a263b8a31cc46908de12c431c52c985920a9c1cd8282a48b3b7c35e8edaa3eb49148fa52bd80264b9a92dc5f90d39461e1cd91ab050612dc8c3524ba62e4b9c8c95245817e48ee35f8cfea467431c8ffc6c31d91431e8638edaa3eb02fc67c51bf8ade04fc8b44eb38eca3aca863d0c7222202fc6c18cf9091a03c28cbc2c9054e46aa863c6bd1d9142be1b98254a1031dac2d348e38afe056c4714c99854a5492214c42924b5227e24494a08217) (ReplayFast.packedGroup 6 0x1324016848d008a32147bc887110de21cc42a885f0fa611849e5806b0a0603941b8925aa0a3012c26a9210979f00549414bc982124f4a006c4cf02e64bec051800d179e1f921c2c035016e0262057c4e7009e480403c807b179202bc1c248cb81f2158a3e3c4cf10a6215c833885f10e64d14a1685cb09d915ce9d78fe888cb0b2c8eb4333855a15ca16bc62508c909d618d831d0f8d06be30385790a52232c91c945100ba06ba132c10f24ee09d413283330332064caa682d720a10cce93b810f0192575c0fa9229087601e41999050a6fb12c49be53df8b620fac22640678056019a8becf2d02f6383242cd08f16462164253917c964700ccace46ed8dc21bb431d4b1b96361a9459153db8bbe06b247bc8c911ed351e23a8d46a78f0d541a4827ca7770604a0a4c41899e3104a7d53b380621a747ead53522061f647ea93b2a76f4d149b38c84a76721c464253b18d022f4a961c51d09b20524961539b80964d629c8c83d1779313e3058585189d4e3e01e8db596ae130c2718db4a71b01147bc5385a36a2f4a9bad3e926e312f496352cd821e4b32232c29d08c93f567ea87d6a68f12bc6da511da62647ec3a193f080ff01fc03d8053262536d6229934724f92d5e258911c8b0f16242c3923096a71d243b693ff222d2d4620b81d903612c661d390d4962b12d425b875e96272c4c5a88b150ba22d5a589cb531626172458c4b538b9617345a94da59d6e369464e8db4a6d3012c974906710de1224a7f5359a9fe4d9c974459f8a02167a843c02b049e421a9aac1b301e1069e16f81a6a3cb0a948f24fcb88a23f2a9a0c2d92b2d3d9e2ff8f66a67300749e3528d8c124a32198c70f06612ef62058bbc98b300c462c516389c6458a84ec05b213902a600880a89a331a0468c530d86e6536a629c0d718a5029626a80a4a4cb138c93252ff866e4e1297cc757097d435e86b93c8a5874ce4a4587d727214ade0c580c1209d4a9629f85eca41f144c907528d8af24eca92ed06710be3542927c4cf00864da4a1952338b963ad2908c6b70d620aec31e92b6801313640429067106a0024974421b88a2086a8edc48b20a54766061810f094654fa620c871188221ba8e4c4fd25fd466e0af9184a31702ec003511d8cfe49f285cc2bb233541d69a68006825b139c0964f798992123c9ba4f6f8d62108c8f6486d891a542a33cc451005a1234230846321124d0428185050cf221b277bc4331d75047e92780390c3211ac34b8501023d04b689e868105be006c00e84bf016604b48b34d19854e54da66ac7630ed63aea669c2ab23b1332e520868f1479332622e8a38998700bc0464ca7a20250b2650c3d10511327e009801900f532767b78f78992b0a3c14b8fa2973b1edc5ce4c8d8f3e1e9c3cc8b7e973b1ecc5ce4465806211940484001821a0524994889500021f863f0937699130abc89a45a181724842177c17b0be215a42d0888d112a419c40580a705de0722643c5310abd31de888800698d715e4289930c98cf18542414c5d8c2a4a62628c0070199313606080f0989705bc8d44c478b0a1154a904c418ff2419c64a4c3d8fca21845e54c35891253f2614c18f24193096a2f80112641305e8e48bd294ab11342248a549813050c92c4c0182e64d125fcc08f0fbe1f74461889124ba1a5a5f5c0bf02312e6e06190a084b30cb49c3825886630da41984b7b8e52184463b40ed81da2dec5bb87a717352dee3d287bb170103b63db87b50f3e2dea057c0eb01da02ba5e9c45309824e525e4c0b1084202ba5e0c03725f201f25dec74b07211a760a1808a875300a4247869d051a0ea227ec48f09924dea079c4fd01e6037a5ddc03b271d2ece15490ee975f010ca7c4bab81ae322227cc109033213e491c43238832104c3af428386460c841528282974f30b436486bf0ca633525cfc4cf22810c962c28321064a2e7a5d2c4970c8e19b25d0c0bf000d23ee190832511f52e7e0c78136957f0aec77b42e585ca165247dc153025d233e33893b491330c8c18f828d05222f4c01f863704611d3619183212585175601692328ae7026425891da8ae30d441a7832306420a0c144868105c9035e06b85678d9e1b34669411f894e169206bcc0d01ae30145fc84cf174215c40b9813b29a2047c2b38ba5051a0c8c19085730baa01543a6828320ea0aec62d80a720d24f223a6c28d06460c84017808b0fae2e7c14145d599420a7462e4567899e2e842b88173023e0a341a78353022e06a4044847300964b943758003004e00bc97d85670ae6316c8848c668acf0d441a980cb00c21d3208fc34f06a615c408b81a9174204ec0b984cf011e1f5c3ec90670fee233c43880a3268a3254002811f0ace175444c84ed023217bc47d8c872472323247dd3712212327244ccba10ae204ec04785d5099e05cc3eb9067014601049a288cf0912226435f8c352772305a44ccca1119633223a6c901228517562b88173174204ec3eb84cf20ce028c0209345119e53445d9932f177915c65d0889908a2012c2ea874d0ae200a424783a88ae32e9c2b88bc08e9b175444c804b1742133c47d87d720ce1d3405148fb984a023c09c8abe8e9b2e8444c85d5009611440b8817b185215c45f546eb891604622b8c4cf010a0c841928abf0272023c3eb87dd20ce224405192e902e2314409b85710e99)) (q (ReplayFast.packedGroup 6 0x4ecc8a6821f15aa0ccc870841723d608f4a748a1911ea3edc54b8af515e22bea47ad4e90666453410f8ad5151a23d450cc6ff0e162bb247ac471089253a411e91eb21c2100420b8333229a087c56a83bb276648d41bd933d11ea2a3455781e5140e4f7450a88ef14312abe5748afb15fa2bfc385873711aa444c8954a97961a2a5c57e88ef16112a361bd8717067523d65608a8d157a2b3c5668ac7158a1c2c2e6879b29a623bc47a8acb110a53b42a28ac28777453410f8ad50666438420b923523d611c411e8ab51b4a2c0c98183ba91ef23dc36843bba9d22abc38585bb0776477c2cb929f15162aec55685cd11de44a455b529f8d2a3f628efcadb161a2a5c477912916112c0e11e92350666453410f8ad508e247ac6d294e9155e477c14a8293260616ec1dd8de30b2e2c0c50b48ef8f4223ba8efc333229a087c56a847123bd36968948da515722aec55b87971d7536968cc8da4a3bf280c581c1e508912ad68a6821f15aa0ccc91a8471047a2c0c55a5129a332531a55ace9b06f64a7c56382eb15692c0e8a6821f15aa0ccc91a823d06f64a7c5814bad8e021c1c5844ad583ba059210fcad5098a2eb40ee912923be1c84a4f8037043d504e1749412975b2b54a2781e91759513e2388448a89b0dcca0f4ad5889a0ccc870841723d611c422481dd03ca53a4505844903ba07940f4837b293e0cec01d8717012e28a45078a170b2e2b5457ac7ad0f362c2a56ad3dd207d2a5e57e8a970b9a2c3236ecb09152e2aa457a86dd15dd0eee56a83bb15f94536870841708e208f48a684bd02660774224421f843e4522a0cc01f0515503e2fa85f11e79087e10f945501314f7650789ff0b9a2862477c73711de532a8a6d235047a4534a4f433386664ece238930383d211228c6c4ab26052b7e81386cd20750cce23884490272438420b9235047a0794199812f0266007c8c64a6f9bc237946e48dd9144217dc2a19420866704e45d6949f028200ec1994a5f8272297c56f4a29895612bc2f44a21a76629bc51485c9144129be2e585cd14dd43861bd90e0a46b0dec20a90e1a1c2177280bc1d3082e06b2121c41504861772559c1d303510eee1dd8ab295e71e845864af18f2e2bfa552c2c5040a525c1454aa38f56496a54ace3b023235ca238d01708e24f74173823d29d20dec18f949f067643ac10486df0df61c5c39094190aaa045421d81e503a6150c0848e1f046a503c5518aa516122a545798ab716022bec56c86950e9253b41dd859729c21dc2552d235153e2aa454d8aa507761eb475d4aa395d22bb45518aef0f5a2bc2a0cc37b06761c84954949ea02f405c9ee81dd02d2477c0b2949f098a01cc84b51df86f6477a80bd3dd06f6405ca0c540f84120b9c17c940ea02f0dec19d87170dc243ac23893dd047a07a421d81d303ba46a43c88543151e405c776529fa3324a7a0ffc1ff0459438636f833a88e343841bd95c708e1511625684b90b714386137949e88e34f7423885590ccd11c623893dd06f6091418690a583ca01cc08a447182720c14a2281e9289a2eb411e93dd09120c1417c94450876074c2388141828243846be4471827253a47f28133235212d425784bd23da527c059944d0d6e089423890a5207b40f46c650a582324294756544da516527aa22d3dd28870deca0cc4a30229504e11b9234a81f28045058a05142a4fde11b90af06e61c04a215091896242429eed3dd293d2abe5578ad307762bba77acef51d614f8682a866ea7bb44a438b93dd06f607941828e4902294f76137866f0cda0894122830ca76729e453385d114451a3675b868d1d614c3e1529198a5974b2c7f38eb6a5971d9c3b28ffaa4b72c243cf8b0ca02f405c3d8879915fd405e58487b515f93fe66aa9017091a3fe20d4c417035147ae39784190bb9094e1b993dd04a5091620a8731048a17720d4ce5d0351477e0ee8114a3a744b408a4f3782de3cdc0b250e1828235d40a28d84a14b0534760503d9b161b0c6c14fb795aa2b643d08adc9cbb39740974b0396062b5c1dd8ab49b7b008c1454c818b3a166c4ea423d847a527a42cc14b05361dac42c4af780524c3a52fc59d0b36297a578d0af0dfa438439b423d882608f4a1b4a99853e1dac5fc4a8f951e2a6457885d115fd2a662e685cb15ed2a3e5488a8f0b922a625cac059059a02b211ec1dd03a607940f48413047a0a948e94b1395be283c2cb8a0a95bf285c532859914ed1b063608fbf0d7e3eda360c6cd0d823fd236ec0e909e30dcc440423d88260dec19d86df0e420c7cad2823c85b31a8c63c423d83a607741bd833b0e42104c36f85dd0dc24e9c96581e524e21c5c37190eb03d22eb40d9820129d203e418f8131096a12f4a0c85850dba42948ef82bb047a09148f582d9048608b401393b30ab612242788b9516262b7c74d8eb7052e35f256fcadf1b120a546bd4adf85260a7c56f8fbd1c5e349c640925a96273ad45898293053e3f72589cdbd052a379a278cb131d6a13c4726814d1b0d39365598ab90b2e2aba278d03d1aaa13c472653b38a86120c29852cb84be0b1495d90a5097a04c28efc41306ee0c7c39787950bba0814a0391dea4ef20fc41044d38912134a92dc02d09b24c1404587db0fa61f5c833944ca453050c9d947e18fc222523aec75d08c1484601892cb25d1480634d94649ef3) (ReplayFast.packedGroup 6 0x1cc4335406f80e23e04104821f07c20f8c1e683e507560dec03784710a8604542a585390366074c314469581d2172c34a46298e4618a453b8a4f144e29b42e5811b081203a434ac18710062004442883f0a421b641c946298b3629c45118a3b14ce292453a86ff0d2a046c204872b01d20c643a48aeb222e47ac420823510f21fb431483730c2228bc11f8a728e4728445018a17142a283c34a87ad1de1150e10f83e100e201bc391854f0a8507fe01b81fe812b00ec04a447180de01c47c08af9043e0f8c7518ee308e20a5c9388d8488e3087c1f08a3f147a0f945208071079a0eac2a5847094671eb451d406f80e23e0410f837b03ca515408a806f229509ee73c813f1ccd026e25784ab082e10642f64071843e0f8c1f08a3906f6026c08a8a4315f201c46c2827b06f6026c51c8115043e0f8c1f08a4323a6292c03883e51466296c6bf4a338ec6363250ecd77027e35d204dca39043e0f8c1f281e914be087c21c81d3088207a451c807104f62be41f083e3079a0dec18f809b14c236ec5ef8b050bd646646699407096e12f4342878f0bd229ba04dc21f03a628e4038827b15f20f841f183cd013629646e4846f08d2004c2578a331406287409a811b1b25296651b8cc91479026e850809a949728e40388af9043e292c0f48a588137025404d8013095e04d45614a5987c20f8c1e683e514b2298604a8b530135296652f8de2949728e4038821f07c20f8c1bd81151b12290e01a809494730dec0f2811500de515410f8a390e2e452c19e4a3983ca515413d866e9273228c9d2874716850d7676081491cf10cfe0698ba1019d01c613d8071067e0794a2a866e867f0dec19f81e9022a087c1f283e307c20d7449c833f03d217bc13d842701f251ec56b8c59147205249648e749473285c508942301161a543ee91c71e9524e65208a030b3a28e211ec417082a08f23f9c48d0ae90d7619f81e900e22be410f83e3079a0f941d5835d142229ec5308a4b14fa1bf43a4853f0fe629a41ca8841109651021aec21f07560f941e683e100e20d743488a5886bb28fc51e8a410f560d7219fc071043e0f841f183cd07ca0eac19f8a43147e28f4520847194761eb42388afe867f087c1f183e514be0cfa238d4cf27810cfe13d8af9043e0f841e68b4916aa0a7419f846f16263e1c9548470867f087c1e683e115f209ec5a48b55053a0a5c19f807107c60f941bd8013025e2d647868939152e3ffa5acc5eb23a611047bb4b559ff611bc2348b53802a526219fcb4900e22be410f83e3079a0f941d5837b03a60cfc8e98ffa867f1a445088a7114f62984525833f14f92d26038827b043e0f8c1e683e507565084a118a5b14b21a5453d8a6114960cfe3d686fd0e92228c47588e511b220f419f941e94b32be477146fb8e920e4c9ff88a280e309ec57c821f07c20f8c1e683e506f61cb438b80710aae151437d8a5f022a0cf422081d3087217ac2ee826325b24aec0978ac31626296c77182970d2a348c7e1848d14b12c4e7fd82971f712b0e51b8a3d1466280c51c8a1d08ba046c78646fb80e20dec357c1e5022901c638b827b043e0dec19e80370d5e01c48a546af8e2e087c1f0854386f62b5c19e427b8ab209ec2518471843e1104561427b86f642942a1855515f2087c1f183e514be09ec8f5944303a610e42f38a21198a177213dc37b06aa09ec225435d948228fc57f8705066b23ac46c873684f70dec10f83e307c22be42aa854316260f9452f835503a62d240d98335067a2c1423886e104f6170c3c84335843e0f3419a84b719a50cd61bd821f07c60f8457c85550a862c4c1f28a5f06aa074c5a481b306ba1abc2e185e70bca1d642c0878f063e11c419a916e88e30cf458286fb148228fc51d87ad08e11abe1aa837b15be28843c894f10dc20cf413186490d5e47443be4b49824a026c19e84ab095e1b842f2879114422b7a59dcb3b048a2d62589cb13043e0f9457c83e306f62d245a8c06302292d265a48555000e128c69180d114bd2d262aa849d1a3e3ee40398a5e9627155457c821f07c60f940f28a5f1d452c0e0038fbc948739345218b0316a9290e2ce859b169109ee5208a3f1486287451d879704f52c1664a8de3052236aa581c59916992bfe5208a33147e1bf43b74a5b94ca29f422e8a5a95f3087c1f08af903d215542ab83cd07ca0f8c2a5909115f62bfc581866a95ff0dec13c8afe960709141434b01882e2d4405f844a95ff112c20a828695f72be40f48ac295f3087c1f183e50b763e041f183e5079a09842de8af18962334a130c4bd19a507fe13081fe95d72bac511840914912bae5118a7714ea292453c811b0dfa1e5c5a94ae981e6037c27d855a95af09cc56ad1d11ea12b1e3968733144231246678ac5952e24e2561c37b02292b06952860e956b43e473e4a5f94be2c4a557cee70286363254bca191526046c50787ad142d2a4e52787ad1491286651187ad144d24e650a8a4d0236289247aca0f0f5a2852208c1e9089509ee3a385cd082209ea1c9c409072523be47588d90e71228e1de876e88e31cdc4518604843f11c410f837b21350eee49c8024843f43ac10f433394161c0450a423d809e02b210fd4e9047a47ac87084170666453410f8ad506f60eec99e93b3151a23d456b8a93160a2bac5808af90b9a2eb447748f5951a))) (q (q (ReplayFast.packedGroup 6 0x289c204838f06e61c04a91873a85470a8c54987ad0dfa1d241ca8629145d0a8e5268a630e920e5438393ff0ee109865208a33147d091652f8aaf228a3caa113c22711ea285a11ec06f06f642fc1048379043e074c0d9825300e201b41f083e3079a0f941d5823d142e28545038a01141a27fc50186fd0e4a0dcc18c80e908121ceca0988d5140a1f341228239142508f611e8a49149a293c5238a1f1526166c2e58aaf1e5646a481f423d847a288c50d8a25144e28641b9859b0a8508f608d840904c21a5411e8a7684c329b411ec7490479094e04d8afa847b046c1c9884111b208f453a8a77261a28ba11ec4090d2a28b45358a6d06e61eb439e409b821e026a113ca5f1416280450b8333142a281c3b794cf289904be7a0940f1e7d026e151821f04c20f841e6839106f608f410f83e307c2098404a812f00de089c3be8071079a0f9418f809b1cba0064295409b848616ec2a7807f01362f42097c37b043e098403782270efa01c41f083e3079a0f9418f82530a72153c151823d00f6327c5598053025e47ac2f3840b086e2b1c03f440b88960e4620a919885470dec10f82a304c10cd622b8453095a16f428d42a3879a0f84151425386f6087c13083e1079a0a8c130806f044e1df4038806d063e094c20a84a30ab61ccc03f4253843e0984104877d00c601c403683e107c60f94129423d817e08f42254253940a280450b8333142a283c50182e9046e1eb412942a18ebe467a130c37b217e01ba038c06f06f201c204dcc030276301a038c2a106f6087c1e6806f217e09841bd821f07c60f840f4853f00de42fc1138115013601c412183cd0aaa04d464f82a38df64662150c21f079a0f8c1bd806f217e152c1f2909119a5084e229863a8137290c062941b013a112c04d860e80e3084c038821f07c601b41bd81e90df62852038c06d043e0f8c038854b079a0f941d582a105462aa454f87ab066a1cda151c21f07ca0f8c036854b05420dec1098071079a0eac1518adb07222a8c58694e50e9623521c8c1e9082a112c29f840b217a170c36e42a3843e0f941f1806d03d2152c1bd841508960f841e683ab05460b148f542a385422a8ca7286ff11ae225c39b4213843e0f8c1098a9d043e0f941f18acd079a2af43a4806d15961bf40f483ab06f611c446a883d05460b9c225840107210a8e0f4821f07c601b456583e5159a1bf41bd880107ca0f8c5668235047247ac5648acf0e621e5c2ee84371d55084e038854b00da087c1f083e3079a0f941bd821285432eb437e8aee842707a4109844b08320bac7558aa324b61e64585421387560b9c21b821316122b6c5778aa9175a08dc15088d508e10a86203883d103e1b645de82c30e8a1a9458642138d261b44576894512862b645538bad0e92101c85882371086211c412881d11da0b0c15082a30ee21a9c34f82130b2220d494946d18f561b4454f90b127fe1cda368d30d0dfa235446e88d7107a232444b90b10f561a4c37f876d0da21d14352c6990f1d01c60f4806d043e0f841f183cd07ca0dec0388ab715722ab454d872506e6280c37d8aab0e461a9446a46fb882a0c0422546a5a2260c648958407046e2aec3e6853f08162ac40748a8a8c53210446c847186e61cea038c54b00da087c1f083cd075618a43c18071164e2d2c59e930d0dfa1eaca6788a280e30dec10f83ab079a0f8403681e90a9618a43c1806f0e0e01c420c91eb089608d4173840b08e21eac352930d06e6237440b8255041242fa352cb250df62c3a238c07123d608d4036806f043e0f841e683ab06f62ca459f8749162e0e4c4208815217e0454104806304ad102e0f485df16020452038c70700da087c1f083cd075601c459f8b5d0f32102c47986a50d422cea038c7ab00e223ac47288d9107a444c9868b2d164a1d1c2388393161d18a62a5806d043e0f841e683e516562d6c5a68b4106e61c0443c8b5f0f3e18a446a873890f3087c1f281e90a960f845a6806d16b61c041bd841923d6112c11a82e710032d4487147838b1607a42ce8b2716962cf498687ab0e92235441e911307262c442388b4f0bbe183a3bec37900dd18a641e91130c511d2e3a5840b107a444c36c8783159a1a841228b068e6f1d24349876d175a1bf45764723956e4c3455c46ff955a2b6c56e8ad315b21a4c3a38bad066a1db236cc407072118a610f83e50756102c3a583932752532c3c181170b86405c58d82450d422c822a1c6fd11de1dba238d3a92996045c2e1901683ff1c0439b40718e0e24e2036c06f043e0f841f183cd06f642fc113806d15e20272036c37b00e2087c03790bf06f215642a885570a8a04540ff806d08e20f8c1f285bb0a86434c85f844b082e18dc2f3835d151e400480286cb1f75150e10f806f06f642fc1bc855900e204540ff806d067e11c6396843706021774328877c86bb0d746bf4243a18a28746c241ff844e0de439683e1079a01ec121919880e315142ab855100de0dec85f85590e5a087c1e681e503a610e4092810f0bba4b6431b80712266334a038c43908820f8c1f283cd00e207fc2dd8a5f144247b40998ee308e22abc79544718d961b247e641ff8b76297c56f8fd680e30f8c1f280710b76297c7fc8a0880e327fc50685cb141d01be038855100e23e0410f83e106f601bc2208437022a07fc136854f0bba) (ReplayFast.packedGroup 6 0xcae3a791f685b339dc6bb41b7836e31a44778dc4836f39dc6cd414f86ea43b4380873a80db0e0c0a782d900da2d9420a82f9089501b616c81b7029e01b4542838306562cd411b82ed140a0dc41f483e7079e0f845c88ae716de2da45008829105a20f440b876f04aa2c7420b8a5d1416112a195c2d9029e01b454283830606197c32c844908962e345c783cf07c2105c394823b29ce2dbc5b48b1d11760da449c42d9836e053c0368a8507062d1c1e2832b0cbe19645c68b8f078e2d94a7382d911662e4441583e507a62da45b7836929c50f1e20a82fd08950b6638286910476539c16c88b3043220fc5b490b10b2d0cae52e806d150a2cd41b88383029e06dc1e28b470df62d941958b91078e0ba45b483e3079a2b9c5b781c121622e2c42085490a7a212c5c28b870e0e1674a2042e98e120844174832c86570dc41f28b6904220cac174d38705d10f1e59a8383029e1bec5b28237168e0bcc0368a8506e206dc5c88693078e206c5c64597879a2dba1e3cb4717221a4c1c1814f0df62d943288b8f0d661a8c7b443c588921ff422341b78756165c1c183ab029e111c2098b6f076628145a3414f8e7e29740ef814f036e0eac1e2912f16dd0f1657383b5078906de0a781b7078b43ac5b441b780da2a140d98a5d03be2b9c0ea8b1d029e0f140718383062e0da408087ef0fe220ac197832b29de1b4c5058b8d036e21121e2c0e307ca0f4c5b48b6f06d204043f787f1107a20ac36a414f80da2a1452e81d5163a038c0f58b8b03be2b9c0d983831722166c1e28b69078e16ec1e68b6f0812046c0a745bb94ba077c5738b9100da2a140d981d5163a038c1e28597a5722da21e3c3ab078e0ef45a38b6f060a104c22243c586d21c241e290ce836f1114968840116ca08dc3e640ef87c6437a036ca090aae2e2c2cb8b690a5601b457380eb01de2c742f38b870b9606dc2a88b8521d616642dd8f5e8b2f281c4108b3506ce155c5c583830aa2111c2a28b8507562e1c387832f105e21f4a75944115ce165c1f58b90940f208459a83670aae2e2c20a841708262d9458e8b6f046e15442a28a07170a2e1ca76872b2b0920862ab8b8b0706154432f86590a8a2e145c68b8f170e2834410844a941b105420b8b65163a3524a734a0b860e0c1459a8211168d28260f28a5c940f038c0748a850a8a2e1a093c127083a13da36ac32f0daa0e4a502d42f14b9211632f8b348ffb1ff459a8821860e29723fec415082610045b28237168e1ff43498eb68ffb2d1c5b28b6f1d760b9c5c88eb70d7a1a441618b8d10421c6441f87790e8a1b62174c2e929b1053ea6a88450ffa053a454c8a9016928061b494d693ff16747364343923e4684499894906d20d0c86494d6926324c449982171281251600f91669287079483e493981c651e236bc3b50dad237e9d588df020123d686c93aa91e70ddc1f0844491df052c6be48eb805e0a6404648e5a64a473246ec405046e0db497b455d8aca157439f95b882574d0409548d986d20d12466c2cb219923260cb81f083ef043c251860d259a07dc20b810691471b0c7554645a80255f428691928c2f3c4c2468f1a8afb1ccc398847e8af748c4a354469898215ec2be923108d2146425a84bd23fa191430b801b0905227622082b101820c4a392c2ad04021c948a4489787ae0a22442c5690ec64b7236ec24f00561b7243cc4c9091e4d82436c157056a44d2423c75122e1210e11b82ed215d1aae11d86ab21fd209606095cb03160064056481f899e028c9b394fa835f06bc99784dd2671158e42e87d510a6419c63644f989f2158a132c49f0c16099240ec0c504f2203e1548c609003138c42993710e951f8e13c80c92446041a148c2911d351eb60e992548f2f010c267802d09224dfa3c1c4912a32217c466477d90de54621d0c3a1058e2fca3b7c74907251db61f384468bd718dc24e85ea8e97122c429885727d221cc2f78c84840f0a141438207073a4a623a3c0dd25551cf614b8e808e731a141ce8cd28e6f1c7419d4725a53608c2391c02d24924fe2326c05f0c9a120a37fc6c718f254c237ec86d27f11b7602193f90fc64232368c0c517c91abe13791488d4f0a748af46a5a2ce433482f46958ed64a52058c0b100ae0c34aba8e1e8c530214a8845dd88260f4c2234133888e532420981328b231c04277889c8a9f1084a93450b89de142a2a1c3e32a9514fe0f0809302dd0cf638b837d067914ae1f18a8c8687038c0dd83428207039427785232196040a27bc3df101d11c605d9096820f041c02980512b9d041e03c807b04d2041a205c48d28c90e56280912c86e702041b943918ad217c494a438fa0d22eba1bccc0d174e307a1b9c0d7183d0cce09d817313fd0a8e990801126650a0e164828284c332345ce8b8284a740748af42458bea54f211ec029011a47c47f0422782ba428210fc5e1084a03d43c886ef0a61074e4288011092a49fc258867f08d611b427b92308137010ca08406d86f6026c357809b06f601b408a407194ea29dc3cb8a7880df12c4342927c80db01bc10f837b00da049485f406d843e074c129807100da01bc1bd90bf047a14e41bc83e3079a0f941d58227048a2b141f283e1079a0f8c22083790756089c122826114be0a8c8a28d928547297c1d582a3228a3c12151c297054629fc5278a3114ca)) (q (ReplayFast.packedGroup 6 0x1ce77884531d9201cc0ff83c708aa12a42ba461b82f64b8a039c1ff00e6008c90387eb1be21afc6ef41ff8fd607fc6c645918d12541a0ffc3c703fe1fac0398eab052e034c48243c788aa3b543f58d8d08a63b2476f848b17423bc408c86cd1d550af61bf83c680e71fac6c68825057a2e8403942bd9a06212c459828d104a472476f407388aa3b5403982a711660a34412940b0fae419c01880731d56186c9729345057a05c42c88f351e4e122c351461b904a20b4725459189721dba28ad06710be2f2a27fc04b242108fe11f864e8387245c350891c80e7212c76f84c900e607fc3f5828d038628147558ebb0972114c00b801d004213fc6488c931b9e38ec0a383a9011e34f43eb87dd0fb2419c404883120de30040239345200a3c540b881310a2a1224275827900fa05bc07c8607039623744b4451588a612ec259861a89ff0a340ff87eb0386035c25d84b9095a008c00b84b309161bac5fb8d73009616449ac8deb1bde547c35f8db31be209bc963905110de1e1ca7d942b233e37942f786350a2a16dc38e822e83871fac0ff845308aa368c7a98f4d09fe414c6fa407383fe3a1476f81c303fe1fac75d828d08aa051c04787dd0fb220244388a071d561124215890901a6282436389870156253c0398c8505be4092039c4eb037626cc0398920930f10ac484801d0966261a504c4531dbe070c0ff87eb051a3aec0a3808f140e3aac224842b1212034c3ee8809003a12cc363900b05be261e05a898702e20bb48d9896309d601d44d94a07851a023c3eb885f0976114c2598455017e281c7f88d3d26aa54c4805863d2455281e22a84a90aea281c8e48d62940f115481141c383fe1fac76f84bb08a6007425984551b9e368c6eb84c90916281c05f935519be37c4016915305aa50bc05a922b0d6e18f410f953110c2219443188550faa21cca3784632a6632149b094ff0e1603ec0e18883136d281e22987eb1b9e3b7c22a8dd7091607fc6d18ebb1d56112421589091366128c0694a059d761fac0ff82e70856112406789088fd71fac76f497387be0a22459c1ff1d0920fe98889b48fd720fc75580232506335c77843b38d7e402a1d7c3af12f20ecc4cb43af875e0eb44b9474b87660edc4c246fd895a005c04c83e7012d19e600b94a489ff07fc22984551ea6122c7a641ff88aa07fc41284ff11663aac37e86790fd602e43a58e4a8fd713fc459882508aa07fc37e8679000e35ca37ec4a90186377c2458dd68cf313fc33c88b30fd63aac3668dee8cf307fc06187eb11663aac33c86cd1ac519e642586fd104a1fac33c88b31d5612ec259802d140a4fe43e786cd258e4132502c02d0f2e118c30c82490d9a45247d746fd909622cc75581ff0fd620943668033018619e425d84b31ac61bf482647eb8cf222cc75584ff104a07fc25d84b308aa40546ef90390186354c01687eb1f421bf612786fc8fd720940ff84ff1bbe030c6a9802d08aa405425d89390fca1f9c42a87d308c64fe430c82490fd524e685c906e8fd713fc8a48dde8cf3021404f88b31d5620940ff84ad08aa136c49c80630dba49b406687e50fce1fac42a87d310c61b1c65f901519763e8433c919b205924e64598eab09fe07fc3638d530186377a459c4ff104a07fc00b8455018e03240608ddf0952337c6b98591005a118c30c8def211e2ce46d944ff904a07fc22a88b3013e13fc06484a9023113fe76f884b1d5622cc41284b9095a235c47281390a0213fc75d9543237913fe41288b31096235c09c8eab11ca14040448c39187612b422c84ff1ce62abc306864489ff20940ff84b9095a0084098952b02e2075c77693b7270217c427f48e5891600c4230910d10a60bac9f948d789163f549e448b3904a02240ff88b31c9602f40608c509167209404481ff08a6115445980c9018212a454a48b3904a20b675580070e971b3472d46a3897612cc963461ba58e30f480541ff88a6007425988451d5607fc30d90831c75186e22981ff1fee20b430d8d3d1166373c4228eab0d463e34804826f005211547f88c93192202943ec808d053e47e475d46a388a607fc804845303fe3fdc41688b31b9e11547f888451d5612ec00e84b30d7e0a74661900b0fae45549638e3a8c3721140408eaa83ff211475584ad002e4c6c4228eab11ca20b449c811906f237bc04084551d5604646eb8d7317ee008c00b8cdf005a24342c884612a3e118c0ff8db30c321d14137822f140a467a2c8c4551bae12e425987c70e9637aa0ffceab0c4a36cc13789030c42186c5f8845503fe24642a086571222245c27786bf16f507fe5f88bf503fe4fdc46b85910d45281638e868f123524e64228eab003a12cc84148e5908a3aac00e84b308aa22cc6ef88e521060462472c081095122ce4228eab095a005c98d484b88aa3b52416c45308aa20b42548ff1091e34f2422cedf107f1b34778482d802e007487a482588a63b22410c4e52359206e1a6910e8ffb1b243618fe28a33130428994348a2315e422985190a2223923f8c6e31cc91dbe010813107b604da36ac18f23511b4e2fe8d1689ff3b9c2fb8ee085b343f476041b785b206dc0a3814b1b09120600880130a4e13fc25a84808d4735cc6eb8cdf256a4f5a2ddc72d0ab5166ea0c81348b2f0b2441243c585ba1a041458285072e0ae21bac49524fd) (q (ReplayFast.packedGroup 6 0x284e039876102661dbc039893508a64b2c3b081330976008c3d889b90a7a26dc509889787da225a509c13300e6008c00b8a13144a26cc331822e9427008c00b8a2d08ea08bc32c89bc85e321f4178433180e61d8419849739f121d8c7c3493588a611547f787631fd921f63d9807285e312ec17881f70d4711341f9802312e50bc617886a300e520be039833182661dba178c1f7126a0bc411283310a170fb4a634331844a01cc22984550662196433189f5139e1eec4f4853d13be11d475e433193460bd44f7896f042e114c74542f588b2114c50e422580e61164229801708ae007417a82250cbe1c4c4d1896f0cba20b485a87bb05ee26bc4f483ad0aae1fac03e8d2d0562347a17ac20913de0bd44d1870d140e27a42a489d90aae24ac198882f10fa14f428589de940f1eec03942f587da4ae2178c93508a6008c00b8985140e0bc44f7822d04de0bd43488fbc85e308244c2807308b2115c32f86510e2625bc4fa882d06da0bc411c8729216a1eec12a89af13d2204418c84030aae14f43e6892b01ca277a503c1f708b2114c5098a07143b1c4c31d4a138976008c44b94c6940f24d44f7898508a6268c10c86911f1124d60fb84bb0046113438887770eaa237e1f982888f5f1164229863b0cbe554a133c711275907de0fb893304ce251c95c872d063e1c5c8cf8739067907de133894703ee04cc49b845308ae0d943d78949089a1c441d5851b0eee4eb449d875512961c3c1978935272220a23d7c1f700e6114c51c43438ec63b02133c133126e091e3db807283ef04cc49b8073143a04cc49b807303ee1eec49f41f7826624dc0fb87110e5a116422984570c1a2eac8c9919f25721d544998a1f126907de03984b9095a16f44a485bf0f5e15244a34133826607dc1a182470c1a1132123c13303ee078c01084b903b204c4256801703d6025c1a1807308a6091c96581411291091e0f184ad03d612e452641f783ee091c0398453140e261a0fbc13303ee077c0ee81cf036601cc46e90eb11be279c4ce892704ce255a46fc7b51231099e071836b11bd091e0398453130e04cc1a1911905ce0de41958383083212b40fb81df03ba073c03984b908a6091c29b85b72596246a123c72f0972008c00e84b30042179407b90bd06c2415412341f7868601cc25d84b9095a114c2598267089a16e438d87790e9e07dc4c386b70602293a0fbc4b904ce0d0c256844d0b721c6c3bc874f0de21b9c099801722c207dc0398453130e281c51e88ab142528f6259822a940f0d0c2598a61070608ac2224267868604cc03984b9095a114c0118017003a23743968383140e025c51e89872aba06245308361088a099c8d24a07804212e409981d5026201cc46e8383068612ec22984b3147a031c88c92d10d6e261a1a1c133084e01cc25c84ad00420eac2208a0707c20f9c1e783e9026a292c37e81d503ca07ac46e85bd066a0d0c52c89af13d2256c87389d894b3114c8598c810d963fea19ac4b90e2a0cd2525c4b9095a28f40f58a4b149b16fc2a483c69497114c16c8949149a42ca51ec4b9095a114c2de82d9129228663d8893e940f12ec0118ca10976008c51e8a07026628cc2208073143226143d88a4b12fd2866aaf83fd08a60e7450c86cb1d3928662298023002e323c7de8dcd233e0a3c7c486350461281e25d80231475233625d8023143104ce52c80730976114c011898714c204cc1c18a06826701cc22989870976296401188cd00e6114c4c38a61096612ec0998a590046005c00e8021089a299418282f90d6e4e6430389190f6a5302503c8cd088d04ce039813314b2281c5324a61897612cc20ac415197904ce0998a5900e6114c1c1898714c62982532c07308a629844c34a63897612cc3b682f91979298652c8a5f8046481a52ec305147d261e4c386c90d7a3fd24c3cff30d86401a099ca5914b601cc25c84ad08a6261c09990fb12921ec449f85490b7e28e676087631d8904ce1c1872d097612e425684b32aba04cc1cf8a38930f296452d8073097212b422c845308ae00844c390fb06ba3b1409a85bf14ba260c348869313de27e438f879f216a27f252eca0700e5296e2568017012e0c1404e4a5980e6114c527ce9d149b1b2c7624983930a1eac4c1498d92fe25a44c6899d05d227a2525c1eb120928ce2568017146529262ef8832948f114c16c860d21f528fe37d828485b30b646bf4a3d87a60a2251dc3cd051128e639f919e86870d0c49f4a33813a077c04c4a318e36146a1a0c76f00e50976512865d124228b403e80651a69095e12e834104ad28be7d88211042a267a516c9c100e61dbc32887b1137a289e4dc84750a7a26da512c9b30cba1dba3f5c7eb139d288e00b801d2175287e1d68eac943b1edc4a34a1b888a28661e98a1587d20a22509c0cd12321e7c48e496d92da25ba508c4bb00464b442228413051525b63d5896c941b1cbc3a7919e9417156403b4a098cbe08a24c8c9910f56264a503c305078d281625c84ad0aa2155c2db4323897612e41c18323088d237646e89e70f5627a24c3c9490f56251a46ec7b10f6a27e2459c9c70f62273a425c99d0f522692412c8250f4e1edc4fd482d8f4e1ecc4fe482593861e7c4df47eb80ca24aa3b7c6a313821eac4df46a38f6e1ecc4fc46a18f6e279a1e3c9190f56246a0ffd5730b45) (ReplayFast.packedGroup 6 0xeb63cc89d886db1e643d289e886bb1cb425d84b90e2e467c3af83cd25710d0e17b80730f32270217bc07305ee1dfc416433193b211744f742f780e6109c17b876e865f42d44d742f790fa27f4039845908ae0cbc32f87130ca225bc85a89f506620db417b8239135e1ca429e85570632100c4ef892b01ca1f34408825b0aa61faa197c87d026601cc4f783310aa6273c22e854913b10cb64e889f108ba276a16cd2770585085e2129060842b155c03e41f788ba278a09ec5751dc504ce039845303ee04e410a82d9027a0f0c7628133068627f2099c21500e604f4196845303ee04e41e1821702661e744d183c11d5a0fe41cd83ac865b07dc09c8215027a0f0c099807308a628e44e0413d85b204cc039813d06ba0886112832c827b0cbc10a872d08b2114c22b83d904420f6410a871103ee04e425c845300421de43aa81351d5a399c09e8e7887b31834197435d85b204cc03982f1844a26e210bc4bb00460d7417883d9042e11321ecc35d042a0c7c396845908ae0ed68c992b886bb01cc16c882d042a1cb418f8717233e0b640fb8139026601cc25d84b9095a114c25989c313821e6c4dc83b50a923b141cf85bf0eca3f9a16cc21503ee04e409980730972116422b802106ba0b644e083d90e2e42d409a83b507db1ec44dc43d982660d7416c89c1042a07dc09c807308b2114c22b83c325960fe485a8715136a1674760435d842a114c3888c1114190b6610a81f7027212e4256845307b215442df835d03ee04e416c821507b2154425684b90b7e114c4d189d907823ab4760859913d2091c1d643d987da07dc09c82150786114c1aec35d1d890f0e25c84ad0b7a15242df435d80e61d8c0fb83c305b204e409984531fce0f641ff835d1e920ad421990b287db07dc09c82d9004204cc25684531256268c0df83c11d5a39e41fc88332a5644941d642d9842a07dc09c84b9095a1164229845700421c5c85a8135076a16f416c821503ee04e425683ed230a531a1f6c4ad03ee04e433c43318f660cc21eec33d29464ae21dac21503ee04e4256833d2572528c523425d84ba47ba10ac13300e608543b742478972008409a8a49026108560998073042a091c18f871d141a209213dc27b0899079e0f38908848f04cc123899706d61c0c1da844d075623d21dac073026607dc1ee83b510490f762298c10876b1d3c3978139097212b422c845308ae00848c9919f0e3616e48358ead02620ed482f89a687b307dc09c84b900420eb409a952b10650cbe22681f7027212b42298017065e11340fb8139097200849e243ad88a604e42568017065f529416c421583ee04cc22c845308ae26fc10a83ad13420f046098c11065d0eb60fb8133137e11642298457063e0bc44d683b118260cbe8c98eac85e31c743aa83d90ef109ee25d8023042d0856226807303ee04cc4df83ad027212e42568453002e0084412906b0262085416c83dd0139085e1f78288842b114c7608139097212b400b8021026a26b416c8e6704f6025c08d81d712b107de099807303ee0bc410a82170ede16c419783ad8f76279a197c0730f6e085210bc32f042a0bc40fb8073042e16c419582258f761e9c4f54217842e08540fb8073044a4ae4197c21500e607dc1978217075a08961eb87b304490f5e0118017141208c21d6c1f7042e12ec1eb4217842e0cf410b821505e207dc03983ad105e16c438e90e504b90eb625d8023112d085e0998073042e1dbc10b821505e207dc03985b106cb1eec350425d84ba27ac3d189e684bb1ee43d489fa842f097410b832f065607dc17885b1042a01cc25d845309660d9432c86b1130d0d963dd8968865f1cb417881f708b2114c22b816104432eac8c9421784ba1c440fb82f10b62088430c821500e6114c10b86f118b61de41f98a2e842f1c44396845908a6115c8c9919f06561d5442582171efa0eb44d587a913610976110825d13461c3410a836505e2162c0fb807308b2115c1f685ad13b220b429e89df09de141c43f87cb0e7e42d44d783ad065d0fb603983318f7627a212ec87d0429088610a82f103ee04cc039825d0ede0bd4110425d88b2114c2d8825d0e4e278c3dc89ec84bb0bd43dd89e284431ecc4f74215826601cc22c84530442085431d82f50e321dba10ac1331376088417881f7026601cc229845504ba27043b7868f1fde3e241988963042e08544cb850b12f10cc60998a1f00e5097625d84590046115c2d889b90f4a1ed44e189bf0e220cac85a88de844307dc01180170442097419883f107e608c212ec25d066304cc11089bb13821c1410482f10b1607dc039876f0f621a3c4dc853d0b5a26dc4da84ef0c5623c4457425d85e207dc09980730b6226e43d287b513860cac4df422185e207dc0998073044209742d887190ef226e43a7832d8f4a270a12ec13300e6114c00b801d08aa1dbc32f8a0504ba258a110c20905e2162c0fb813307560cc41f983ed07b60ac411089c1132e269c4b187090e920d9c19687cb11da1dc4099807308a611543658a25145a3ed2198c1f7026612ec19886a307af0f5c66946a380e6008c00b82290cbe1dba198c4bb07be334a178c1f705e212ec09983310d462702198c45300e6284c4b98935259604cc19882f51376287c4b18217042a287250fc6590cc626f44d987b1144d28764bc83ed132d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c489879f1232155c03d85530a7a23f40f4890d1222019432886b1122e070c6a342638f4a01ca0eec5010156240c0ee8263123a01cc099879f1232198c32f81e883bb240c2808a6103ba0dfc05584bb0046286a0eec4bb09660bf435a86550cb607720a7c0e3029d0f0e22c8457063e4d2a11fc45908aa08fa17bc2f700da27021a1c06d068627f21dbc84f08690ea6349869113dd01ee00b801d141601ea1c9c5cb13c108d60d9823486d3123497f42218bde08821b3c7130f5d0d76016944886b31b3c3fe4341829223ba19ec38108210c8e3d38b9c83cf079c1bc43198062118a101c62f04050be631b8fea85d30e0c86942a58c0e239a150c4df0c99098e20c90a680db1d84036425b8916317a052c029014909662fa8804846b027c1d4422d889e1f0a10acccd23f5079e14b889883b30a9472441a9829655ea055c91b00db01cc3d5806c80ef06d408d8e5e80db01cc03680ab132207640f3806d00ee04cc0d4807283b301b448c80ab03b2084625d8023043102ae03681d901560c0448c40ab80da01cc03b8133015606a603183c701a7034c8c580d0815701b40ec80730686085420c807708960ddc4d0870908aa116482c89f306fe25b411c838112520d8c22483ab1036008412c8211130652f41e78947135a1d245008829107a0e4c4ac83c7015606a20f3c06d03b201cc1a18215083201dc225837713420e04494837f12da0d8c22483ab05da08dc12d81e7102508661828284842b1eac4fd41e7905628020eec1e9026501b60ee854903b20e0c3968077068604cc0368323088e0d3c20c919f0e26154c196406d83ba154c03640ff945e25ac4b0821912bd01b60ee854903b20d0c09980ff06ba01b419689db134a197c328853d0aae25c44fb89e1125a0d9c08140ff875607742a481d9070601dc099841921a608b407f8a5b0dfa024c9d186fb07ae0bd40f340ff80ee07640ee83ab0706434c099822d042a152411a826305f207a40ee81d9083201dc38987af2746091c07f88fe84c70c3415882f503d108d603b81d90706434c0ee8549026612e4256801d09661bec0658305016a50742ef95050c1e19442df854303cf08d4131845d12f626244b281e71331085600b801d0429098e4c7896b1302079c4cf423592ce262c4be81e7133508b62a481330cbe0c1c0f4c915121a117448741dd83b20e0c03b834300e6008c00b801d00420f6486981e9060e07720f4c1d9045a1c542a881e900ee0e0c039834307b2106422383ab08b211541318235066a1db43d7866920b21ec449383691319098e22b84590e2a42d425d802307c20a22116c07303d222cc03b81d907060d0c1ec90d30832111c25c84ad0b6e08b417a82b107ae1c4c25c845908ae008485a80ef026a296c1218a18845b04cc03987b103ef07dc4ea41e983b20e0c2a6807700e60d0c1ec8419088e008c00b81e9046a0f84331865d045a0cf211ac7b1133907a6193807703b20e0c039834307b2106425c84ad0b6e1ec40f48c810ec624fc3b683ff07ae0bd474a821913c507a6771868f0cba278a0f3c36705d1078e0c08e5e83b30d0417b813300e61ec44dc85490a7a155c2a989b5136e24844d9845d09de03944dd865f0ca228b44b189bd0a460dc411c8887116e205c32086c529b903fe25c84ad0a9216fc1ee824280ef0bdc039807707da0bdc03b83c300ee0bdc1ac8549136a1c1c29e89b7036604cc25c84ad126e16fc2ce81e7136a13bc22a89211d9a142443f85530fea26cc24680fe80ef0d6425c84ad00ee15240f181eb0b7e0a840f481d90de2182c84f41e9868624720ecc44108720eac0f180210a92005c0f481eb03b20e0c3968023003a115429e80f706c208d41db8907063223cc19e82630aa608b4328890511fe243c488890d122e1a4c2ce847520310ede25d8023079e4f9420f4319804212e40988319129a24cc4cd811b13fd0c6618c8021097204c41e683e70b3a24944a983b713a50f9e736811b12010f3618c892f123e24f41dbc40906d2038c500872b20f10a860f18021002e12b40f580970972076409885ef02820f0203bc359068612e422b84b308aa01dc1ab834f0832105c20982a1087227ac4d8895d0bd21c5c29889a513c20edc919407780ee0d641c18445097612e42568023079a0a241e885bd07cd0ffe3d8897e87cf12ec0118a3b00e60d641eb82f5066a1ec449f89e319021a3c77143cd80ee0d641c1844507ce0cd425c84ad0b7a01cc3d8893f19023b5c3678ea283bb1ec4a60407780ee01cc1a183d908760d641c18017003a00840ee878f0f260f3455290c2879b12e42598303832653ca0eec4bb14be0be46de807780e60d0c1ec844106b204cc25c8023002e0074259802108aa417c419841f1852063c84a920702620c1418181dd00ee0f3432b88b287b31ec44f543cd879a1d9c3b28d57091a40621e6ceb71d621d8c24584911a810f0e0f0890886b30d643d5807287830f040f181eb11fd0f060118017003a008449f81df29810db646e807286b301cc17b89bf06b223721a1c07306860db21acc1eb12310a8625d84b906b2104c15043ad83d6112a1b6c79f0f3227e21a1c77f00e60d0c1b68549075a0d741e089a3026614f42a9855713be273c495845d06d227bc32f865112de040c4fa435d863e0d721e0c79900e5040e03284750205) (ReplayFast.packedGroup 6 0x1cb4131845908ae06e429586f906ce1c4419842f580e602ac1f382f681271cb403d845908ae024c19f82e7060a0de417b87110df108fe055855100da034c131807b0de21b841098a0d05ee0cc4174852b060a0d9a109c0ab0aae154403980d300f60d0c9ce821306ce07a4a178220842701cc131832d0f4a07da069c07307c202ac11f871104261cb425c845908ae008437c8a0d0eaa04d40698773062e07a617a8367056207a218bc07301560c5c18fc2210a920af218bc0ab0e22098c256801707d202741ec831681a702ac11f8711141a084c03d84bb08b212cc22a80d30706112437d8307285e111c35b836706aa54a2069c021097208fc055872d0e22116422b86f90eaa04d4506807304c6005c00e822104f6155c2a482bd05ea034c32f807c81a701ec256845501a62eecac68ef4857b098c41f87a7065909ee49b87a7129506de25d84ad0966090c1cf81b6847f084c055826300f6116422b806d06860bdc20c838305d2111c182836707fa0cc438a90b4842702ac03d84bb00460df4109834305ee2974174421381560c7c396845908ae0ed4396831f08b2115c38b86f90eaa09ea0f4c00700f612b419f80d129460adc1398212815702ac0f4807b08b2114c00e84b300e60d0c38c8825038607ac11f8307057a0dfc1d68417016a0344139863a847f07a40558073038601ec41281eb068612ec2598455047e112418086b71a62085211fc71908b2114c011801707d20f9485b41b9868e0d3c0dc421387e2554a055c1e9042602ac11f421383d201ec25d84b3072607ac3378213057a1ada1c9c1e9070f01cc0e1c3d7038627ea11fc25d00e502ae05583cd047d0dae1b589eb072625721b5c36b12ae17244aa436b8b9a17444ee423f83d20d0a109c66f047e1992055c0ab03d20e1c19641e98772084c0f4866f00f60bdc1b58419060e0eb21ddc6f726d90ee60f4836c86d70bdc1bf866e867b0cf4246848b1a9d0cf66a2849120210c8603d83ad05ed07a6229845706420f1c03981e904261edc055432183d2109c111c2fd00e507a6397874f064e084c13181e90642267c22e899b079a088c039432788b2115c1ee42238f6a26720f4c2130156088c0f443218e9e084c131832103d220fc20c80730f6a07dc3a98326862f090c18b432780f607ac1938561286e0cf41d583e9060e03fc470432186d60de417386e5069e0d1c19084bb004601cc1dc8a1508890ee61a7874f08a6115c17e879120d6176c2e1894f136e03a444089b50b56146a109c21305e2088e1f080728427088c1b6821305ed0ce682c828484e30bfc142421380f610640f5806d13f20dac19c89af042650bc8ca89850e960eea109c06d00f607ac20c8327075601dc138909f042e084c4ad427188a61bb4aa9827104de112a109c36b08b2170c2ed89df01d22384440820913b21c7c109433980da116422b875b216a20cc52487530e3e170c4ad89df22da276203bc06d00f607ac20c8305297a0f3c4a1881b1292091c4d7892b00ee4f6c4ad422380da268c17b872f07861d6c4d7872113f2116422a837707da0eac19c933d0412088c4c2896f0cda0ee417990591292264ca6193f713b10fb61bb84190e5e0f0c3ad89af0e8a1c844fc807b08b2115403983ed11ba41640f5899108960c1c109896f0db20824420881510850fb61bb807b00e623740f5844b060e19b21ddd0dd12dd0c5e49d845d12810bc638c8a0c84c7098c4d982f1140e271a131c2f1138e01ec0118017003a00841ff821104c61064039831706420d1c1bc89a90896111436781d503be23ec621895102360eea131c9d105e2098c4e34211842201ea10cc30104310c5e50680730e221ed44e642118602084403d42f1862e273417889d1070f1e7c03942f185e20c5c4e6807b00e61edc4d9830703d60dfc8694317862e274403683ed139d0c5e178865913961ca41c3807b00da273c2ab892300e6197c29e87a7139227144d980e5060e07ac15e90eb089626244cc840104761aac18b88d885e30bc41ffc06d139d0bc617889cd00f612ec011807307da27443d389b303d60e0c37d85dd05150fb603983e78e2228341f0c3790d9e307a178c7350cde01ec039806d0f6e1e7c4e789b313a21c640f58419141a0d1c0dcc37905ce112a055c9d7139a11744f6407b80e60bc403d80ab12120f843db906b123224043888557141a23f41a781b92732182c60243e180e601ec48487a712390f7618f871d0df10efe3668eb086cb0efc4ba42f185e201ca093c12705110bf61b289b90f6a26fa178c2fd1225088611082f085fb01ec3dd890880f70f74055807b121e1c6c17e80170046007401083d90b5653041f0834914210f861ee80ab00f6243c38d82fd00e611141a38383141a24643d0891c87bb233405543d988a6115c28d43d78f4a1e7c4f342fd85fa0f5c03987a512250bf6173837901560bf438d8a0d12390f5e03d890f01560f362298457078f16ac51842fd80f6243a0f4c71b141907762468d4c83871e7c3da89ea80f7077405584590046005c22b801d004201cc03d872f0e9e10640f494c103861ed437c8711123107a6055807b20d624049df891101d210649cc85c30e9e1cbc0ee845908ae070c37c871109e224620e1c0ab068e0de417382f3088a0fa4482407b826601cc0ee82490a0212ec2598455123a)) (q (ReplayFast.packedGroup 6 0x27e42a6801701a5008639a8023003a15242a380aa803b005c03d801d08320084108807703d601d41d6844900e601b44c2837706fe25b41d589f921ba268a03bc0210047005c1b64021803a005c03d84bb0046086403689d90706106403d84b908b2115c01082e922320c840ef81d518ae27a44a4813112b61664736873f02360cba03ac077089100761a1801780ea007400b822100e5005e00b83eb00f6077c1088448802f032400e8075012601ec25c84ad002e01cc0e182210e5a1c4405a81b9233e153404e85b9036e252c3d2893e819303242568017013a0abc07b844c8193032407bc01d288a007403a80930a9a0e1a064c01d00ea024c03d8073019207942ac825c819301cc00e8075012612e401180170966008406485e9026207c40e186630cba15041b590eb045e3a4c49880ff07d20502064c073019201ea00ec01d012643ac03a80f700e50076049807500f612e4259801d03c216c429d81030c1e17b425d8023024d040e2d883f30a7d00760398093003a01d407bc553104902f61bc86cd183d007603d84bb0972008c01081eb016a007409a83d3050a0c04224401d80f607ac00e80b587d250ba00ec07300f607ac2f78075012612243b084bb095a116400b801d0966115404e833f060e0c04aa986b7039a03fc05e80bf016a105c2a986670c9e0d6c0d68607048607a474740bd80f60cfc22a80f680eb024c244807b095a008c00b801d09661154397874f064e040c03a85ef20d602f40f593df0372027412382f1067e08c4183830101fe02d407bc1191b52369c6b48d8f1b3205cc9db40bd80ea41ac081872f0e9e0c9c01080bd075607dc226905f0b621dea05ec09300ea154c039874f02061cbc19384ad002e0774109877501ee027405e824707ea20cc305824281ef077403a906b097200841ef813701ee075a109c72f0e9e0c9c22c8457216a537c9d641dd80e63adc3648eb083af01ec0f085b102cd03de03a8073012614ec83585ef02061cbc3a7832709121d8403d84ad002e0074010809d027207842d8860f089a4eb4251873f0aaa0774372871901ee511c0eb878b03d23a3c76d862513da1edc4dd41e988aa1b24ad484ed10e2460c0f48d570baa40620f4c5a30ade39ba0ebc72f20aa1e3c185838b059d01d6081872f0e9e0c9c049807b095a008c00b81d700ea198411881e904260b9c0038c5101a24f1c04e8151146613dc0fb83bf1d6d084e0f4801702061cbc3a783270046024c0eb8661046201ec03a84ad0426001c74d8c5101a24f1c04e8151146613dc0fb421380f612ec011827083ef0ebc4d38365132907a604981d70cc601ec03a810303ba0c1c11141dd80f612b400b800718a203440ae809c83af040c3a7809300f6005c0ee81d70e2228343bb837928360b9c2518c5083af040c397874f064e554c0e684bb08b2008c22a81d683bb040c397874f064e554c0e684bb08b2008c22a832b03af0ce433341cd88b2114c39341038e9e024c081871106561ddc1f9854d0aa65112081c10300e60734365943e839b3a9c3648ea0820701cc049848900f60074259830505f60bf483580b50232128c081844d056a360c3648d88820701cc03d830505fa12cc17d801d20d602d430682a9019502f64a387b7126d024e0f480ab0e221cb4109919f0eaa02f40fb85570042115413181cd01561524049860b03ba01ec0f581d7097204d425484bb09660af413d86510d62115432f86510a7a15242548225125a25c44f089c313ee276c1b78102844b1e043d38e71129e046c4d341f78972008405587110e5a084c8cf875508aa098c05e81cd026a12a4049807b0976114c259823f03ba088411281d506d614dca22826905ca26ac0fb89eb12ae19443c0811b19de1ac430b42e589d617cc76b426980f646841e085cd129508fe03d84b9096617a4064c1d5044102f604980ab002e007411f807d0cbe02f403980ab00f615240f582bc817b02ac00b801d047e01f425d84b30cb21ac403d8093019202f4388872d0426467c3aa802308ae09a403982212a82435211fc10f0125084e04980ab04c601ec22a8379077602f408782e706a20d3c25d8017003a12cc03e86590d620b920f4c1cd0156034c38880930e5a098c03d845908ae11543a78a0d216a0c9c1a7837907764e6417380bd021e288c2e1860b0cb215c40f483e9223107a603981b308aa07c410f81e913ba27942b38475192d07a63dd89371242265c4d386d7136d073605580d30e22024c131807b002e007422a81df03b6078403981cd0cbe01f411083bb14190736049807b03c207340ef80d300e602ac3888263097212cc1108a0d069e4e642f28537062d034e17b84b90042024c03d81df03aa04c40f5806d0686256c4f48949097212b42de80ab08b2115c19a821313b242d487389ae812702ac131807b002e007422a80d300da024c0f4834305ee08fc174841907062614183844700fa0f8c19e8367075107a606980ab00f612ec011832d03d20e0c51f41e985ea01cc0f4831f015507a606980ab03d20cac19841e987e207a2198c073044216c4226432d80e602ac03d83f3285e113419585b104410c5e0fb87bb107d08fe03d834305ee0c1417442138156098c3888713066107760ee848b0922350a0eec1dd201d024e05580d3047e024c18b82f504250c5e055855100da) (ReplayFast.packedGroup 6 0x10060788dfa87ff44446fd43f787ee0aa4165909508ca4a5c35943f7a22238e20ebc3f307ee0ffc0eb80f11bed075e06b8df71d2e302c0eb43ffa22238721fec5011b810fde3668e8687e70114247887910e61f4c43a880b0bfe3a541d6802b00d609247538ec51c0a03c405d8eef21420b54926813929260c421e9c38304e20f4c7488cfb0096035c2478ee326b2086c36486bf285617bc8228fff207e4e3c1f6c4e327fa456210dc48f00964d64015808509921144437887320ce217c0dc87d320de011ca3a953127964fe4394823b04a220ec45d888b0a421b6c27a821b0c7d0f4e1c18e9107a6444470043d384e2035c67d848f07a60fb43e988730d9a1afca7f8c7f1fb63ee49c78fd687db03dc75143d39fb23fec36390411fb203dc3e98873198e123ca7f938f20750e0e264827109160f4c2ff93cf10e221bc42a906710be0e0c042804b26b2207c83780470b8250b40bc823b0e520f64678951f19fd0e0e13883d307060fb41ef43f199d20fbe0788d6087db4f3c43888552a3e0fae8888e0487cb03c470243e389160114016938d2a6201ac856846287bf44446fb43d384e20e0c173848b07c6012c9ac83e507be32141e986250d7e547c1f48d59100235521f4d3510376026a1e9c48b00964d641ef8c850c0600cc2648d5707a61f3c429953308c2118c07d81bb0c4e0f9e9a288830fce218c9eb43e59f461b247d343e3a2220f8672783dd8d9239421c3d04101e2393a1c1c48b09920e0c2ff93cf10e221bc42a906710be0e1c1d4808500964d6440f906f008e1704a16817904761ca467883d988a200b49c6946f03724bc408243a9800e37da1c3d3cf10de217c833887110aa001c24584c908a20f54019951f0c3e11841c3808500964d6483780470b8250b40dc87850e5208ec83d88870ada22dc41b867b0c7d0e1e67483ad1c5d0e0e2458383070e0f64025935907be0ea481d86cd1fad0ea664283d900661a6424583071002355c7ec838ba8de118c07b925d0f9d0e1e1d48f7687070e1c24583d900964d6426483df190a0e2c1c183dd0fa21f3c0dd885520ce217c28a94111aa251ba1efc87107a22154a8f8d5687bb00cc9a894150c4a093c7ec43d9800e393c3668e2a87af004c9ab43d589164f3c019954487a7419c42f851520de011c2e0942d0476231a1e8c02d09161324438886f10e6215442f87d328de118c9e595330c4e216a1e6c42b1ded0f1e1e88130878714041e0c0f9269d0efe97681a887771b3c76443b98c063ffa1dacd7b1af20eb466c43af8a9614e499643ad90f21f0407b43ab8d8638ea1d4c6cf1f4d02be01a80b7015d0e7e3018eaa81fb122c022938d2a6201ac07e8611047231e4363886a8727021c9ae438b9ab21b1c69140e781ce1efa1c3cfa50d8e3dda1c1d0891d450dfe271832e86fb4ebc70a4377894218dca3d871504f21d0c2a890f317824744158833a86df138c264808d223e1f5c2f7937486db020c2c8839082570a3414c8465240e3adc1cb801b02550dae1ce828686cf09e416282c722390d96271834286b705c415d926486ab47f41a14017802e20821a7c017108d0d0e00b917a867f005c96f4339802e450a19ac0170ea10cc600b93948483005c120432f802e4c92196c01721150cae00b84be804b005c0124327807218dc8834093894218dc8dd8273064e54fc8d7947b15aa50c425784b129d2024c1bd83ef24364a643c4875e864f12847a843098bca1474292847d0c7a19b493486b483b30764184412b84f2481c00a812a86433d9c7b1431f90aa0c6218ec279267d0c6e82f822a862f09b40ec8312862b1864357430789162004a8f42fd90de419ca5342f78d9a3ada17ad3672a310bc63b385fd239650aa091c6810916012c264856f04e646748a482bb0c3241bc3f2906710aa21bc231845f190a000c2cc812280e7060403942e98ff64982172c2df03a90af616a84e70166454c00d94030d020a2c02b905504560c54188875b0342427a121c49d244101ee14e807a847f090c437407b847e01ea148c6c91b4509eea8f88530487217c12142719d021b24742426380560114228826284d349f41ce846484c721bc0dc886f0432217c394953084bb1cc43ff424d90be1f4c123d3cb00d212749074243aa6208fe31e9094846321841fb8864845f16e49be9237280a47f2112ce110bee385a111c5cb27950886247851510dd0866042802b008a1324247845110e221bc439906710be1f4c83793452a624f2c035823b081a03a412887ed1076200c45d863f0c2620dc9f1856f030d084e98588a884233dac7b441f7a48252dc01e81f18c6e1c920f5d5bb1e8507a612686fe83cb17f475541df88c6145442941dd829a48120ebc017007a2d5c26182d509ce12fc0eac4c3007a49f43ac86b6839b03c473d41c389c608aa0dcc31b063a1efa0dbc18109b2050c97141ad8172089a09ac287074e49f2099c50128f5049e0038e2c8237012c26a92fb00064b92081c23905e6095207fc01723da4be43c840f7891e421a069c13b01934a8c60040b58afe166a02ac05509be126a055c39b02a60276aab828a81270f54a74407baa622ee48af407785360a4203ac1490c35007639985ba802f04cc00b801d05ed01ce2f893b680db1324642935f08f5008e26485d509d90086025948a803b01b400e80170042))) (q (q (ReplayFast.packedGroup 6 0xeec74e43ef8d320fbc638834087df012c24593591f5215e4271860727d221bc64286031f5d0f3614482711d2a0f341da84c518ee4c7467443e7898a0f563408330879b1a642c58c71009d0ed60038e0483bf077c00f83b50d7e0f321e8d3191d390f3698c8ec6876b077c13883b50d7e0b9474b43b58d7e31dc70341df803e077c144d3191d89077e1448271076a131474a83d1263a162c0ef80330916012c9ac8d5d0c0e391424593b7190a05cc43883cd1a150f461388289076a3a5401986c70916012c9ac8fdd0c0e0e7c24593b7190a05cc4388f09079b21543ae41df83be189c245804b26b20f4464285150f9e214ca99946f01f606ec1f343b59f5a0d04301904c83bf00cc24581de8683122c025935900664edc642806d02ee21c4437885520ce217c230846320de50b430f823b0f0a434431f432d81e2001a0dacba103690a26144832d22224c6480386c71f790cb698c8e36851331dc70241b587de001a057c3cd1d5610bc74d4079898a0e146fb404f8056011424784c900da3214438886f10e60f4442a885f0fa6559ca3793cb00d6189c37a4021808a123c264802d190a01b4438886f10aa217ca37846308f21c2c43d401f84e202bc03c801f009e102420881b501ae105c20f832d04e20f5468c82890096127421a80210a3a0d041da44358d9237aa144cdc30512372a196c681065a131c271868127f60f0c0ea441f809600343648d96882f007cac9804e88231b246d94409809e007c201c6bf17b50e5630c839487a70a9c1cd948487870b2c96a803916ae12840e18787075b4a641d6912c876b4ca41e192ee875b138c35a86b70c9219443c593130ac2176c2b24257a68a41bc0b882bb026f251409b40af803e02bc6b3423f854e0d9c8d540af815e007c11f80bf1af508fe366804e815f007c0578d66820b1b246b940af84e201e4027801f015e1b346bd810503ab1b2466f410589ce08fc43c40af876a03c46c54079803e3612027cd89003f09c400f80af03aa013c03c84c3020a1b3498e918f1d361afc1448ea9067e3a92082c3ad0da202de3668e6280f3013c0ea80af003e09c42ff80790d9a130c98e8df8809f075413880af003e013c366810507a6095c8c7840305361dac05b95ba88073a6c13c80c5101e1afc7f4425784e2013c025800d04ae3c0205bc0c5016d095e138804b001a031413c880f0d7e3c4a082c1051ee209e4062880f0d7e3e2a082c04b001a17fc031848b279e4edc9ac887110de460c42f942d1cc23a1c062827907ba3a248408105110e128c40b82571455013e366804e85df1b2471d404f809e0bba1eec0c507b902de1549288809f0f5402783d51c4e031413c86bf101e38e2027c0b7017e013c35f913d1f7d0f5631283d485df0bbc5d08df685df387405f8f7083ab02bc00f827103aa100c17784c3263a3a9a1d6c5ff1882134c20442ef89921284a2c85010822105c177814b0759105e06b86c71dde3ba4618938e882317fca2c85011cde102660093271b81100e13880af03aa3a541e98ec487bb0ad40ab8a4287a7012c2ff848b07aa00cc9e793b700da4d64438886f02ee2154833885f08c241bca16888929cd0756057801f03aa130c13885ff00f20f4c98e8e2e87a709c42ff8079075f1b3c72d40798942516426191af006a02dc02791b900f219541d743ada31e3ada0eac1d5003d0e0e71b80bf1f7907567628ba11c0902be00f827103aa02ba172c6cd04d1075677181d509864c74162c6cd1d45075677186cd03aa1afc1348fb9103a3ff2134c6bf00961324245951f26b2214c833885f268a41bc02385c1285a05e411d90572716208a120cac10bd107567bb80c504f20aa463086bf1f4904d624584c91e8e13b2057c01f01ae04d40ea84c309424c743668e2b017e31fc35f80af1fb5075609a81d51c6602fc0ebc6cd1f7107565d083dc826b035c6638e4f017e2e847ec8ffb094202bc3639040803f09c41c183d303aa075c67f821504d21afc04f82c5009609c406b82410d9a052c00f84c3067e00f424e94590a024ca45df81351a49007e01e84c3178e007c6944241898617fc699833f1d6a34bc418936904821f94a2c86892306167a163c76b007a130ca2c846d0a0218644499080858b21b40ab80d1214109a6025800d04d21afc6864269807a130c025800d04d21b346828169263d09a65d4803d0986027c06b82af213209a4068428990624c9ca384241810a1324228856926a620c210ac6c91a79007e154926f093a49f400f94590b1213a48e1401f8b0a127493e8685074e0a1c14482c5058e0bfc00f801b042a04dc3a1819d048104d634082a9059604d20ebc1b51d2a3a2c35f81b50096123c9ac80d71d2e302c9c78e92836b21e4437906720de217ca98823b0e52123c26493cb10e61f4c438918326ca05dc0bc804b26b202142ff845100564fe497081b904a206d497e41d584e20f4c1c181d705ca0eb435f86cd03a90fde16a825c83ab035c1fb8ce10d02130c27381d487ef34a48888cea83ab0b7c16d81d487e71ca4395847683ab07541a143ad99ca1b348888d1e85cb09c41c183d319fe075e06b887910e221bc8c1885f2a6218f41f981d7075a0fdc17286bf2222381c5fd938f093a380ca2c8e090a022212172c3ad0d7e00f42618ea9181e37e45ab84e705ca0d0a1fbce9d07ee) (ReplayFast.packedGroup 6 0x105a05bc2e706f23a4461386bf2a3e3b940c88e010f8e0c1c770407387ba01cc3648e7280e70f7405b81b30d7e02f407780c7056601cc13786c9061a382416a8ef280e71324016845100e6158c7bc946f08c61044343839281df1b340038df900e603f205ec3dd0d7e02dc01d80bd018e0acc945810104da4a7400d91d104521c84077831282034ebc68040bd87ba02dc00380bd23b2338205ec3dd0d7e02dc3668cf302463aa205bc0b7036602f40808e6118061b3435f951f1cc639c442988570322419c42f88731be654640a24101899200b402281b30d7e1b340c382f107be1f444308871281a01ac9e595312a320dc411c80e502021fbc45890a927110f7e42a951f07bd0bc635f81b30d9a15bc03984451ef217f474c4187883e01cc1ff4145a68a41bc2e0942d081a08ec07481872716200a05bc0b7028a02046774145828a44440408ce0828b1afc2b782e7088a33c401a814529063a220a2c56f028a0bc474c4445810e1324228951f10a6419c42f8835268a41bc2e0867502fe08ec20bd057104e18fa05bc41f082e02da20fc00705c9105e35f80730d9a0ffe7438ea9060e3a921f5c6cd19e50f7677183dd2b6e031c94581390076520c75b8e6f07d615bc1788ef087bb3b8c1ee83ff1cde0fac0d9807307d23de2208c7e510c23bfa1ffc3dd1cde06cc75380071c0a3a54363807303ca3de21eec3dd07df020467f43dd800e0f7467f8ee30186182c2518a5707d317f477843dd9c0a3ba4737807303024edc1ecc5f720850e2e016804508a21f1caec939686ef48541a5c473062f022400f421b90021f1c69241f1a75e3ff20f2c02d0f2e0e2a07ec1e51ef103ceaa3951881bf00eca5b8023248207c2012c4e51541008ea5b803b098a132407e82b304de11c4a5a80230402491c8bc86350c5e556495c833b069a0d2c1a480610c9e009407980df0dde13ec8f1930f057641bc3369067091221bc711855e804713142388dfb098a11c410d803b056652d413794b709921144100924722f218d4aac92b906760d341a58061004a03cc06f86ef09f64a3c338855f0bde181c642802319ce21bcab18ce281fb00ec26280fd05fb0344a13421b8916123c67240fd800e3a7400383ba80fb00dc31b827300f9003600f800d275e086c00f800d01fa564a10dc01f001a03f46c441d986ee43a207dc021005a51bc1f4870b01f501f6250807c81fb4ebcadf80fc82f3130c19f41778d02519a07ec27101fa3b8c264817922d612240bb417984e203f47718179036b122c7624179899205de17e936081fb469c702400d803e06d407e840304e2543435f8cc100960e1c006817702f23c4c0ec8fbf0566031418b41d985ce086a0bcc04b001a05dc13993cf10de419c83782bb1ce21b3475482b3018a0f740ec41779d8e17fc025808509164f3c03693b726b221c4437872902ee05e442a906710be41bca16823b07b234021c3c6bf1dc90b963668df881fb007c0da8d892a1a03f209ad3591dd103f607e813504e23bbc67f82e51d890c5e1ee831685cb4f3c437906705ca031484b84b112723812172c6c71d4d04d607e82712082393c7fd8d570d8e3f640628135212e21bc2589067127103f610482711dc617fc07e8ec483bf00b4ab341b583be007c0da840280fb51ec03e914b29d247120efc01f1b1206d60da81df09864444172432b800e3a72172c00704d31afc76341df836a543423881df02c5086e3668fbe83bf001c8c59096836b06d4a868ec4836b09c40da85ff013e0e1c00341b5841209c40da80fd990a21cc3e9886f10be21c442a848b005a0084a3784630a0a03f20eac1710efe17620ddc4e70685007e138801f03be0ea46c481bb1af209a4138801f03be0ea40dd832b07c644240ea82e5091e1324276821b1acd0cae138801f03be0ea40dd80d70af2138c303915906560f8e3648dce8683419c42f934520de05c415d85e50a3a4b1423e432b8982144c24e946b08d618cc009827ba5ce4e1203cc4c100f109a627380d71afe1304884849d28d618b4319826917460d52134c4c10a2611ac00984e704d217bc00e835484d3123c27384c909da21bc5e8885f23fa4f2c195851d20ed06ee0dd83410bf2180c6d986cd04f60f341348d6c879b0c1c6b9427b9742337c00384e704f50d062458699190a21c4437885510be547c1a08d6900964d649db942d1b5a05c428e857909c6181c2f24341990a21cc3e9886f10be21c442a8ba1000e336c17383e283770d043018dee81f717e424592e1037603ec9a28883194d0d066d786990b160d040278cdd174235ba1d4c1df0806077c6c44383a5e637b2172c6030bf237aa0efc01f0066077a093c3831a7100ce0938271079a00cc1f3931904e213140b182e5263a33d2172c04b091e4d6476141638d9a3a72093c271079a00cc98c86cd024d02a6054950e824f0ffc74e40798af20d0a019c03305ca122c019804b26b20f9c74940338916035c03c951f10ae21cc64285ef02c61b3424580330c4a559c09391111c05058e26285790662138c8ac86710cfa19fc86d8163262e1a343b0829b164501e6245869907ce10442fc94ff10e221bc439885510be1f4c1d482e707c633c401a80bf018a01e499b83ee882331dc71043ef9c42382c2fc94ff10ea202c15494b91c32562470d43cd84e20f341f782888813)) (q (ReplayFast.packedGroup 6 0x49643eb824d0fb50c5e1d58e388627123cae082fd2b82030405f84eb091e122417383790c1a0c1c0c887330e624cb2183cd030d9250e217ec08105e32edc674428988a20a2216ec00d1acd07a6a0587db0fa61f5c42f848b221a1f1438586cd03d23f82162c00d1af50ab62e28834851320d442f9200850f180c764425789ce0d52114c6cd001a56820fdc00d1afd07be35b86b50f0e190c1d641e5829a42aa06fc58901bd06d6add8dbe82ff012c833885f210a0d6c9a241598b2a4b54143839d006504ce30c8132821f00346c640fd8f0e00ca04ec09d074e4a6401c846b28f612bc07e923082031d5486a407390e221cc3ec87d322be0bcc8a8403b821200ce94c855c80471dac944400d88e60034262803300e6040401d9097243203149d7802282030224239810f020104b65e7931e821f0034044847302be007a080c01f0066487400640738066003401e8101056652d461a807282030034019847321460c5a019c0330916043c74e81010065043e0068033021e442424583ba821f00cc245848f19ea040624494fd001903de35f8e30806701cc0198271021e04b2019c0f7006605fc0064033801a01cc0ac84c5230a00cc039808908e604048bf83a8806700340398159098a46140068073020245fc0194101820203de006807302b213148c2800d06ee0034262807302b2461407b410fab3e003207bc10f2b7e132474a8ec519fe3a9c07b86dd03ca56ca087c00d00e605642bf809f214248fc06840fd81ba04c2061c0c702a24a2a006d5c101860224239800d018e4a2c0a880fc820f0ebc09140c3811211cc0f7800d018649cc04081068187030c0f7810f036907de3c586b6821f030c0f7848b02c5041e245848f19e9030e0fd8ea703de12240448473001a07dc0fd80c3098600f46168c31021e49f4037810728fe0e8c363828b05ba3bba0fdc1ef011211cc00681f70186130c244803d0d9a0de46078107021e1afc93e806f06ae0d241d1947f1d52501c14541f783de123c67f81ef091e33cc3658d0283df07dc039808908e600348bf8e010452095c0fd81f700e60224239800d02a25474039917f1c0a031c039815122fe0a24a8f885d10ae1b243ea8873190a54642f781ef01f20d7467641ef83de063c72b428980e645fc6fd4269889a285a12bc073011211cc006917f03ee56fc702422980e60224239800d22fe07dc6fb422782a2031c85041fb80e607dc0448473001a07ec0a890a1018e45fc1d78e2e83f701cc0a890a1018e45fc17241f7811211cc00681f703f6446a0fbd5c103f601cc0d9811718c6089c35f81f6844f01cc0a880c7214209a20fdc07302a24a14ae041f7aa3e214c3e38076835b1f94430814481f756ecadb40df874e095a03bd06710be0512039c073098a03ec03b81fb035a11c46f9407780ee00ec03984c508e606b484b921901bd01de0fb822701f601dc0398ef9069608a4783928d05121afc7854289987e30341838c171e0108a603b80fb044e01cc3e3951f26323c020fbc073098a022423981f7003d089e07d8e6e83f711cc18b81ad243e01ca0fbc15f176506b607d80771cc504b60d9834a81f704b40d980fb00ee01cc262808908e6007c3648eab212e037e06293af01bd061e33e8644825b09c4096807302be01dc2628bb302ff37e42d0832a825b01cc138815f098a2ecc096411f82be131408f412d81f601dcad8807704e201cc1e8869900e6485403b8cf302be03ec262838b07fe3a94a5b811fa51a138c1a7912481f703ec08f81b308e6022400f81f700e503ee039811f036611cc044801f098a04b42388e05098a06cc2398089003e425c0628c010fca1f9c42a87d3036611cc044801f0412162c76280fb19fd04b603b812300ee047c0b98e9d073e4eda091cb031c5d047e138807302be01dc2628bb31d4d01de3668077263201ca03bc073025a048c03b84c502fe0b9c08f417f8076018c17382fc824701cc0bf8073024601dc13884c51a163c445d08e0d27361b1c79683d51e6105fe0fb812d88e601dc18b4123824601dc03984c506960ab4702838519fd048e239807704e230043f4880902e601cc044801f296e3adc6388c1a80ef1b3403b86cf1e6501de039807708b60a2203bc07302be13148c282e700ee047e0038ec480ef01dc080c6cf1c1101de039921500ee33fc74a86dd1ddd01de0399215098a1324340833119fe3b1474a8ee9005a093c9dd4073811211cc006807324e601dc1628ee300ef02242398077001902f61c6846480ef01cc939807680e701cc05e40fd818e425c25881250566080494786e104de45e4ab7833a817b3b1405cc6c91d9102de0ae8c8880ef01dc03980b72a1a3a7205bc0732a1a0eea03bc08908e6003403b8073016e3a746fc84c3017206b475386bf025a3aa205bc6cd00ee01cc3638ec51c0a3bbc26180b9035a04b203bc08908e6003403980bd2b6e1afcadb80772a321b3474e8c0d181e02dc7544077ab6e030c4389183117e03bc74e8e8709862e6c11384a100ee04e474d876b023d03be36695b6817b01ccadb83eb0d7e06cc36680851d3a30347438c0f1d52098ca8c80b7a71e3a92039c08908e6003405b80bd00e60f7435f93af1dc902f603982c507b902de1ee8073016e0b12043c04b010e1144a8f885320ce217c3df934520de17040fe81fb02fe) (ReplayFast.packedGroup 6 0x1f5c833883125ca1f7444888090fbe21a4ae0809d060e33f40e1877f03de342c6b18d19029e3ada0f7c6c91a050276017808d0fae419c41892e5268a41bc15d809f062e0b9c1bc849d04f233340f781b302e2003404e917d0d923cba04ed2d505ce0de401c8b57093a34640b7809c862f0c24189ceef0d923bca184c6bf22150bf6364904a850f0a1c017808d0fae419c9a2817120de0aec173837905fa0bbc8b181ee85fb00bc04687d720ce20c481d86c9207d07e603d81272b82035c17e95c104e20204017808d0fae419c9a2817120de0aec3ee889100960c4c01d81f91aba06dc6858d191d6e07946b141f980760204017808d0fae020c26484510612110468c951b2b0234240fc8249106a1a1c4064309862e0c2201dc68125aa1274173837922c600ea184c08106110c5e3ee88910be215a40ee868c86270204a6292451ac10bf6138808119f500ee30584e303861ad43c3878b0c9200ea093c07b01ae00bcae082e70992049c247823504e207f414682991d82085427695190bfa55c4110900b05e2092495742f1a60a480c0a180770f9d088624780830992114461e87d90116163c41b869f0d3641bc8809464842b020c1108262824f570403d80d7042a049c025802f001a13242638d39010209c40a492e525c63c440bd900120120cfc4c34215805e00349c986bf098e1f5c833821504e24b9441886c92016401419f8f14842b020410a41279ff61b247ff40e981824f6475b407bab82035c074812700f613f413882e706f20d6c173837909fa09c45be80c105e20bf4475915f1d6e0a349ec42fd891e13243ec887109da54642fe904885e3123c01784c9053a1afc364911f0be2412a03dc2ef09ce01ec77142ef870e093682082478d86410a093c02f07c2049c123939311d61a7475b8d191c19091e24784c90fae1f6442f887128ca13b4a8c863d0bfa4cec72b4127824e4e4c7024127891e13243ec887109da17f49f78e5a81d303a406b824d2b82049c177802f017e06cc24e82f1048e0c4c16d82d509ce1274173837911564b5484a878b0f0e192494c8213069a1d0c9f092310a4a4b9c2ad80190bbe47a2123d3770fba224440487d710ce13240a485ff06da091c6b142f181e202fc6b283f085df570405f82879aae1b246ad424dab82035c074824d024d07be271803916ae12740f7424d87c20934178849d04f233341738379050e0f0c5288e58850f00bc1438e530d92395a143c4c9029217fc24e93770fba224440487d710ce0db41238e5a849b1afc45c412784e20bf41738379010248ec1ad8d0081d3035cae0812701d1053e2ff86d30ece10bc0d487bd029e072a123c1490366170c086906d0ad214043cc87b30ba6072c28e83c0824f00bc2648127091e13f47fd829d0772447a093c2e7024d03a606b95c104e20d3c04080e9091e0b9c1bc802f099202343eb87d910be21c4a32863d048e38dc7fd8b7d2a324002123c6bf0d92402c84a84e709c638cca8c8e3481d30b9c1bc833b19c9035e07495c1048e0a6414e80d704e200bc126823525ca0bbc143829d191e04ac69c42ef89824424289849d1d6e342c235801317fd0a1e01792e5046a0a6414e8473051a323c75b8d391e22128c5ff88e300260d9a126c28d049a3b142608513093a11ac00a9206849b0f947774247805e02343eb906701d2035c13895c1001a0934260910928d6144c24e862d08d6004c123823510624d140b883130af2181c98b92e72bae46242bd91930eaa3cda123c49d0982144c235801328d618b43198619221200bc04687d910e21f7c46180d704e21324177911f29fe17bc00e91fd0b6e1d84123828704f6339c6ae84e7119e1a5a123c7db0fa61f5c42f8045048d0bbe24782ee86273574184c6c91abd0bbe260946b0c5a18cc88480d7050e0bbc3648bc304ae33a2177cced179a095a143d4b307e1093601780e901ae09c4ae084c9049a0bbc143911e85df00bc04687d720ce4d140b8906f057620c411a804b09120d5417782151a710bbe3eb885f099209e48c082ef0af2181c271830885df40043649004849b00bc04687d710be03a413895c109920bbc88f8603049a519431e83132a1238ea189c31701e2402a177c2e7091e049e09386c9049b34f405f8e3a81d30934ae080e9093a0c4a074d5c1049a0bbc17380e906ba0d3c0fe4329a0ce3e5a0fec04b005e020c228808d15ee4acc3eb851504a2092c833885f037241bc9a285c1081a038c394921681d30d3cae0804b005e020c1738451011a1f7c3eb85150732419c42f81b920de4d142e0942d05761034394823b01d2499c220868d0586208c45a87ed21fe18fc19481fd04390d7601784c91a720a749c986bf223e1f5c69d906710be0dbc9a2942d0b9634da177c48906260bba1a5c2e706f209e401c8ccd0fc50c4e26082e706f200bc306946b0a2618cc316801d08d647f400a923f0b6e04e40b0808b0fae419c83782bb003a0b9c1bc87f102021de2177c48f010233d2126c31305de57041738379005e0d2c126835506b70b5412e819086ab261c1d99008869f0a74762434b85ce0de430680bf0696144c24e801d03220c1a1a5c0bf05ce0de419dcd3917620cae35f81911a750bbe18995c105ce0de4017808105e209341778e36849b011430684c928d6144c24e86330c5a00748fe923f0272)))) (q (q (q (ReplayFast.packedGroup 6 0x3a4719806b027a03a47198153001e03c40f840e9827a37ec037815305ce072c0e8848f09924dec138813d03b203040a1813909da54642f780e9088203f40f9818b1e1d07660a981cb091e1324037937b04e2011400788730fa645441248c9883a301bc0148045091e020c0078209099249643eb87db0fb2217c3e98871279651948a880692a3208e41b880e504aa204445890a90a421b6c2b582890c7d072e09e815305ce0de401b8ce5176234e41958037001e03c49d78d3a827b054c0e5848b027a01ba010c00f041221cc3e9802103830704a99409d80de003c104809d2791072e245815300de15d401882e70106114406b804501e63214036827510e903ce03784c901e6122c041858f0b3217f42f8946d10a6217442f82890faa4f2ca328fe12a66039411c88c681af01bc24580d702a5056601b8cfe82a7054c0b1841f02a70ed47624145806e33ea036c04500de122c036872904b504ae88685992241049e01b8cf481e71324245806f27921f5c42f83f30fb221c43ed88570fa6440ca9a8083008a08b43c140b984da076201bc00f01e6490c079806f006e4c1c05c411d89820cfa087c27121f6051c76381771d5903ceadf8037801e03cc921803681e701bc01b80bf0dd63b1203ec1491dc500de01b80f3001e18dc250827300fa50c495c866e81e700dc193800e806f00dc76240e9829a3ab201bcea700de122c0078273006e0ed48ed829305d63adc83787e510aa4f0a073c7c70631013e027942b10de419c42f93450b9e50b2027c5c70b8a013a037c0e7001e4ebc03740e784520b12070c5f10b25021e2818b7a80df00340878d8a80d709bc64c404f994e4d1200fcd191d6d003e006800f009e35e2007c0e12b82013c239801f00de03a42e181b305ce0034087800f01ce021c079400f821e00ac022848f03660b9c00684510b16182408e8085010e37b4400812b28de118c3e7886f0e1654cc035800f190904761738379001a2df46b78d710d920f3207ec0c126d503ce6f1959b1ef103a609380e901c201bc239804f003e570417381b3023a003424784c901e603f45f18be71bc637bc10c85fd09d903f6305802b008a123c1738379001a1b246f88bf702561f3c03480f9093a4b5407e81c28257138c9ba411d86f2003430481fb09821274a3585130c660074235801325ce4e14082cbdb1bd903ce1f18dcc81d30384ae08473009e007c073c00d05ce0de45be8d6681c311cc027801f036601bc07380f301c200346c3408781c200ac247908f10a6419c42f9345028a111408e808681c302140158045091e132422887c708c60384833885f037203a4837934528ca4f2c642818503061ca411d85cf10e221cc41b87d30d5201ac87f825106890386247802b0f8e118ca37870b010a011422887cf10de54cc0358c852a32003e128820d0822003c07084f310ed03ce073808500de123c239804f003e06cc00684c901e604146f0812b04c613b42fe8dea825700343618dea820b01bc239804f003e0414042848f03660034264812b0bee1b2427682631bc504ae247800d025654646f2412b810a06cc00682631bc90416247800d0d7e14543be8de281e7013c00680f31bce0034027843481e711cc027801f01ce01bc022848f001a13246c685f70d9213b46e6886f2a06419c9538d9481d3419c42f82232689039e07380f3001a57040278473003e049c082806f091e0b9c1bc80e90bee32144388855211e37b45f48190824f013c087c6c3021d03ce02782dc81cf01bc24795c105ce11cc027801f06f2003426480e71b9a35bc5f48de7018206446f681271bc65464437885f093a5194164890b148a1aa40794127809e0034239801f2b8203046f3806f091e00346f785f70c1a127452b410585ce0de408240e78d7e5704239804f003e003407386c901d104165f081911bd103a617383791be22fdc0c840e7809e0034082406fab8211cc027801f001a020466c404fab8201bc02793071d29027624584c90fae1f6c42f87d310ae51947f0953328da0c6411c83710c221c2c435404fab8201bc24581190062020c2648451013a0cdc9aa80e9008a47241188369009e11e43ec88550bf251b418c92910c4e083c07387ce81d35704037848b01af4c1c5f58cfe813b01bc138809d01ae23acae0806f09160464a05828d260e03a206bc2310916132402284790e5600c404184510fae1f6c3ec81b90fa6215c4388fe12a6651b418c825101ca1e0c277862710ed0276ae0806f260e0fba037c06f17fa3a5203dc85f0372519439480a480df5704173812700f6035c01784c900de123c11a827103fa0a3414e8299013a0854a8c84ed0bfa0884ab882f104920c2c165904c813b0a34239823504e2123c24e84c9198e3adc220809d2076182c1239041059600ec340830f03a2056204ec09f0b860274794942920ce21bc1ec84ec813b110468c93eb02a60e6c27483fb07ea0cd438e877680df049c24e95c100f6012c06b802f099211cc04e828d053a0a641f7827125ca01bc0a485ff26ee4b8c3eb87dd02e205ec833880920de0aec0958eb71a1635742c283d282570b9c1bc827900723adc666830b084e10dc21e81cb01f24fc2037c299053a127417383791aae00e46638eb71e5201bc095823e829f04242ae409d824e570403d80d703f20a1c0a4802f011a) (ReplayFast.packedGroup 6 0x5eca8992ed00ed08361c7915e830b1d9c0c2420991d6424c0f2420789b6419ca9d862883fb50a4a5f8d1c83f7125c091815283f3149c23f41f796e61e9c5c541f389ce0b8c0fb41f19cfe3f120f4c4b51edd00de09f803683bf12440ef41e385b60af20d7c497035d06b637781ac83b312841a541d789221c8a0e8c5810a5d072e2ca82068383130428841afa7ce06ba0d6c6e71631064624a8468813b027480784d91c7906160a69294830720cc20d86b282c709c47a740d781ae058c0c191271ead05163d8814481af035c98a8f5c830717ec2f98f5482c7180c7b385f71ebd04be09785f92b5d056652987a714f1054e975934306c1053e8ea8eb082070a8408141458f6a1eec5bf413d827a2e643db8b78827b1ecc3d887ab16ed04ae243853b090503fe21280fe824f2bd45798b0882471cccab5410f884a108435b4107991a098419187ab1701040eaa692eb244d035e8b983208057035c01540fda13244d40a880d081e710949cc40e980b64552073c5e1090d0176999805d25d641543a18ba481cb182c0a740d9808601d206bc1810be2493a015c491089e00ac02180850be25464927887110e6060c0c288550fa651bc23193f90a060944125820d01b102c62449518815f227ca8c40a58636119204ec4cb099e38fa03dc2d308760c3a03bc5fb2af100de26a804b006d01ce0178e8e80df05ec0f1406b847a2bdc19487d680d30664468404f886618040e4403782e60ba2007ceb1015e10b479e400d801e00348fa800f001a490c02786cd006e3a8a027c037001a003c8fa8ee2806f01bc01b8029091e1324027806900f601dc27682210bfa3bca034c4c900de00dc24780690d9a07440a6814326f609c4006800f24863a6c6fc8c731cc501a6006800f24863a9cad5804f806e123c264806f26f6020c2288699009e1b340e8814300d201ec8af807709da5464345858f106e06b2034c06f006e013c36681d1029a003c9d78e9b2b0637e2027c037091e1324027807b00ee0fa4276404fab6e00dc24784c900de4dec13882e703a238140a191b1031639ba01bc0372b7e056201bc00f24860032010c29f052e3a6a006c06f001e00dc01080730d9a02748af829f0d7e1b247558573006e123c03780730d9a0274006807709921b24014925909da31bc1388eab001e110402787cf20ce41bc15d826f27d9013e0358037091e01bc03986cd013a457c006807709921b24014925909da31bc755868b051a01142c58083001e0824228915100d209241b8830b057641bc3f287e7106e218c0279465020618144528818813b01bc01b80730d9a00a4022848f0106003c10484c908a21f5c3ed87d910be1f4c43893cb28ca454403486bf09da0dc411c80e504aa204445890a90c7e1b6c33a82ad0a410036037803700e61b34010848f00d6020c00784c908a249648af829f001a1f443e787d310be21cc9e586bf09da147434588370b8a02740528271275e38e489c9002814b04ec9d78e391fd24c24789409d9c4e3a6cac186c0801b0034007806f006e0084039848f008a45441248163193237ea006c00d001e01bc01b802100e649640b18401021d01ee0378029008a123c041800f0412132422887d70fb61f64833885f03721f4c83783f322a20bb4052407780de457c0148045091e020c007820909921144437887320ce217c0dc87d307e64f42039cec5004301bc01b8029008a123c041800f0412132422880210d9a01cc8ed86910632214c42a807a80e7008401b806f260e41d41724021806e123c0378021013e046401b802101ce228401080370d3201cc7534021806e01dc173809d00de003c0108eb70dd6051c917827080ef008401b806f01621f6403b940a8163123c037800f041213243e8886106d23f84a9993cb28ca03941b88239016209543e48818816301bc3e88fe1001e082417981e880ef3adc1498122804301bc01b800f00ee1bac010885d10aa1f541b48fe104e2092444e4021816200dc173809d027201bc00782b100d61bac616848f063218649c18021190a17bc06b80c1088247e48ab81f3061e097c618854e81af0cb47774021816201bc01b800f05ce027403586eb0b1600847778271189a09bc8fc40b180de1bac01b800f05aa02c442e88550faa0da47f08271049203048a340b180de01ac37582d509ce00dc173809d0272003c1588c2d091e1324a36850101ae32142f7937d245a4fec31e80b128ca030443282710faa070206bc03705ce027403786eb185a01ac2c58021186206441384077800e041a036c44104020b24a968c9923ca433413584b7226d00de093803700de035c04f86eb17aa01bc06b809f0dd6122c01b91db00da349c348821b063101b601b921280d7003c03580fd00da01dc7fd81d70d7e07c203bc07701cf1b1c039407780de027c375848f001e082463e8fd918f6476c0528691063d01ce247804b00de1e5c472807323b60c6464282f324ba1f3c7f0406d80ee01ac07e806d06a901de00793af00d603f4204806d891e1324037937b0052012c041845111ae48a409580e920ce06e4837806d0d7e1a44073807680db01b417580f281fb0514035803719ea027c03786eb00de235c0749067268a05c401b848b245233bc19b8271029a003c8a282f71d3503a6245806f10a621bca368599190901ae0078153027a)) (q (ReplayFast.packedGroup 6 0x3862df918d024647f204bc06f175d0106110903a801300240208cf2803f0de400f4071807e505c318853508d9010600480470082002474e40418012010483181988083002404b84df008200f4261858b06f20384068849506ea51642be85330a6e545c5ab927d025e48f419a875900e23aaa070c04109860de424a905b28b2007c31981e8816f0bd4a144097801203dc0048041016e034484c84c3007a025c07082af0b1605a2070c041098600f4068809702720de40728043092a51642808ea70d7e3d149948fde816f002407b800900820de405b849528b2140400f80e11e163f8c7ef94290fca460c442824681c33a942f881cb03fa091a05bc00902a6010407e81b5092a02dcae28fdc816f5164280905b0c660de44518fe31906161c0a88043007a130c1bc80b704fe3a6c3b580e1111a49f4833927b035906d60a884c3188e0a0436a4041808206640da82450086133c26f837903d64dec9bc84890fae15f4833908505761eb20e5c6bf1e1103de07b8e2e808301040f68379003e072a0f6c1ed048b56fc71741ed836a00a402181b71cc501060cc80412a2e072eadd8fdc808306d42b485f10996137c3408851092a0dd43238019002201042be851d03da072c6fc41ed86f21f5c92c915f0272053414692c11d364f3493e41cba0ce219c84285d305761aea0ccc359048d054e2678260801300240a9818d801a33da0bec7d90ff256b49bb415384d600241bc923b03a63402072c49305425162058c76b04d100261848008815f05bc50b40a3828639ba00fc49509ba517c294860b0afa017c00f81991792054a01dc4410182062c0f68b950212065400c818c801309ac00480e504aa072c01d82451d064de401486c909264cac825943b0a3a1f6443887dd11221f5c43381490d9217fc04184e11cfe0de4265856901620e440519471015e174c34982cd05a20c0417d868902fa4e7c0a9883511f20d8c1db8976848b09148888dec848b3a0c249932b2876147482393790fae219c0a485ff0052132c2b48391048a174c0be879911ee4e7a12ac25501cb09ac004906304d60024072821b8d92086a11ec01b2a3503968318230816317c426587d70fb2219c43880b1043100ee01d80e4839744446c541938182044616482a7230d03964628254815f132c2f88569015d028e26585f12a7900ee1bc835a801309ac14d80090625007e26e860b28be14a491c801122664d1a004c28700124ebc0888029001a010c1568f93204600ec80d81b70412007c78c403b899e010c1bc800d00520ab4072915f0fae419c051817122820aec01d40e5893a3e4c651828d05323adc165868125aa481c2328d19039608141cb839d1e3203940db901a82234ebc0048287055a00a400680430222064c364901f036e08f41638f1c83270a7c14e8f7f1f2234640db8efa822312741bc84e30c160b2c3408fb3007608ac0c9810f0bc204449e942c79a323aea004c00905790b163648dd6857b0de400681d31b010a6e135829b1c0d077614f81dc853700341568dfc850f00241bc829b057a09c41628043099e00346c5802901b20524971817102e63b4c7758275050d0b1600681d31da10af6703800d055a390214dc00905360af4741800d1da62f1402184cf1b1600a406c814925c61b240b88f3504ea3baa15ec00d055a1b2476a42b1a75e369a156c37903a7137c249857d0c8e074c211805c8537381c03bc00d23ba37f2004d273001201dc74085ff1c0a133c620932309121f94a2c918307f901de0048077178a09c203bce07001a37f41bc80768527124ca2c905b098641941bf8c5c80ef137c01e84950c8e15f402e8b57084500261bc800900ee39ba143cf312a2e3cb203bc00d1da20a1c77740098012003473491dd1ce10026261837910da003414982711bfa3abc60a8c1900123b4c19f8ece8013052c03b800885270a4c26185ff0562010c15e814b055a490c24a8e9728b20a6c28082c7265219c46238eea857b21b41568eb88563381c156c4c3055904a61548465025a04a41a142ad85521a04232812d025248f2150c58509ba15f48e142939d060a1ea8b8286851305c413ac4dd04e90a1e26f8183092e15f20c1c64709be4ccc02e801905a6060c21186b3097a515a13ec151250909d697a932e84e700348ee8dc681cf0b54882805b09ce191c07386b284db0b2410c426ba3fe3b1c131c00d23ba3fbc3648ff084c3133471840a78996029a12fc00d1bf909560068ed281df0954077825b001a3f1c12393b906b1096eadf825481df03bc12acea1048e1b2c76d4249887e10e41b0417f89aa05fa0e4c02f29e9029e2678e54809322b40474047801a3a7a004c4d90bea15a4a388047111a19cc004404782f615a4a38814b111a225483388670012202c9748047014e175c33b81c900924ef42078428848f2114755423f8e62121211ec5690be2077211dc4e700b6191c88284870d661094abf4235846a453a11cd44b0fae4fd211ad45b17fd01861a9835100c20ce2118c00d1da108b626f92ac8453003475e422389b20362110c5f10bf23d8206cc02901b1086e0068ed4843350ecaed910483bb0534a3e81dc821f1ad408790c0842b125c3238ba50cca092430c81d683d3143c17c84950c8e137c1ba82a10afa14dc5d2827d068e46dc0e981e8841f1cc4396866480ef) (ReplayFast.packedGroup 6 0x4444013402b8c4a077a013c02b00ee009a015c02700120de4015805d046100ae004802700764ebc00691dd04e200ac746403b8012007c063802d092200ec020405d8c8e137c24b82150afa07e439f92a100b9010600680a7079500ee15981250ac6118c30c956f288e1cdc3488cca8057133c2488625211e026c429885720ce21cc15f4027804e381c35f812e804f0bbc00f8009004e00ac01d8e83008612449ac8eea8077002435f8043092204d435f80430922113c04b8f648057002400f82ef004e00ac00684911d0631049b28ed3051239c2015c009003e0bbc013802b092200347b58ed118824d941448e6e805700ec63186bf092200ac137802d0922473a01dc6bf0922423c015c8570d9221cca7d8f6c804f009c01d80b7008230cc668904700563eb2020c041016f12440618ee9016e39ba020c0410086124422780971f5101067748c2b185e00aa01dc0c70d7e00ec24880c31dd602dc738403b80761afc016800d09223eac7ca9123092e0102013c37901ca009c0638491001a40843058497209a17f452b40e586f2442c013c0c7001a1afc05388d30566425c2588ed3186e09bc01340a7818e00ee01684910076423a020c691055228da013c203004d00ee1548562803f00242488379003e00ec9a6811900820d6c0539515001a09c480d84cb26f5029e00f80090076124408c800d269a039c7684041801a124408c934d203203a40538041099640ea053d34d0922046400680e72031028e31282b080fb0034162403b801a007c8ee8d80803f029c00f800906f203d403e800d092200ec81080a31ed24dec99880e481470034462902080771244266937b1d02003424880a319462df480d951910e21f649e48c09029a3c6401d8eb681471244a3092b701ee21c43ec80a3279103dea8c86c3209101f600690412032133407b933100833d84020943310e21f6403e93c881ef0034462901881eb029c00f80091bc600342488dd31bda133407a8d9f0bfe4d84437886700b64cbc24b826d1bcd03d600688c51ba5029e00484910232362c004849102322b4204bc5692a32081c4374047a69a029a00fc00900274d342014009802633cc0098e9d003e004c0049063008d007e00981988013007c98c8008803f004c004801f2b7e00341518fc6803f004c07b801f0012004c753800d012e1afc7e4409788060de404b401f8012004c006801f184a38a200fc013001247d4006801f01fa3f1a00fc00d003e00341bc810101ea3dca080c00d06f21a9c3eb9067173e0aec07e8c75020103f61bc80f4803f30946db4009802600247514013803e004c67a401f8026007c0c6406d818201b4917401f86f2074c0098cff2966004e004801301fa47740098009003e03f6114931901f9007e009800906aa007c01e93211dc5007e01e9321070d004e00f815300265454114415386f2002400f801320c603f426082d528d609740a94013803e098c0ad801f00120de40d8819103a609c412f800d1da2144c260800d28d612740b2863308d6457c00987d720ce2e7ca8986c90576097480f851304f506c60c882cb0c1a144c260946b093a0974316863308d647f411780150b6e05843f88779236a468a0c8c1d301f9059614e93af1d19056e00f82bd04e5054e316863304ad04c626081238afe06ea070d3091d6d017e303949a803f007c1aa4027892e4cbc305852920ca017c8e886510c6a13e42ad401f81c2007c004802681cb1334170402785de0de42708e7f03224ed424a943b0a32149c31991c0803f00241bc8027003e03f409180e5001a3902072c123001a0392091c123025600a402184cf0af2181c8c4813924b24b8c3eb817120ce575c5cf82bb0203144c260931728d61274080412b801a374a091c00d014e1afc09192431f29048e0068ca509821a9c3eb9067173e0aeca35849d0a264c5c080c63308d6004c00a92e721aa1d542bd40fd801a3b3200fc0270012040400f8c251c9d007e0048027184a040407e801f1ec201f4a68817102e609d47944101984a0e1a07ecc251b0903d626e84950afa125426084dd03820cbc2359425002607449184027804e0386070823081cb1afc72140e1801a1afc76940a7801a1afc6ea402780120de40138379070e100c66080978d7e038417e84932642004408085130902005400992090a32130405380e5012e1f943ec93931d2d029e053915f0fae419c5cf8097057615ec31981ac81c31afc2499321002214649048513098203d4053915f0fae419c5cf82bb0245029e14e829f1f05009e05380fd049a13042899321092614641c180130022009c240812f008618b431980f501ca04048c980e10272496497187d700de419c7b293631e590406399823e81eb058430680f481fb093426085132642124c28c8015007e120475b838301fa1f5c8338633025e2e7c09582bb0bde0402097c8b91cb104ae75b9321007e03f43eb9067173e0aec09180cb1c8e1464319862d0926144c9908481002a0044260812f02563334186923121aa06b4898816501c104ae24986550256121425b87330a5a0a2c91883a320a904be319801d141e48c40d6816482474c8428c86330926144c240801509821834080c01d2462064408085b681fb23ac74a40f5803a191491b8c6681cb15fc0ad952f02624dcc20e81b106be03d48c986150909))) (q (q (ReplayFast.packedGroup 6 0x74c0b8818101ba063203fc07f009a48440e940dd8c1a05542bf8fe5241a0624419801901ba288499985308103023404080fb23ba072a040c02703be07bc0e58081243e074a040c17b26a2189415f403189c6181c01888d129e64152013c02703d100d630584c502be047c0c382dc804f009c101403189c615e430393e9091200d2013c0270112053c04084c701de03ec11d8031009a01fc0e984ff05620cfc0f7408181f608ec040825a811b1b2c0eb408184de08ec018809f0232013424481d304f201fc27f808d03de00d43eb407f84760a7415f4035a0ce4d140b88ccd09c615e430385e9006a17943c3867d0d5a149437c873f0cd900d602584d50681009e013803480830a54215868d089a11241678b44806b096c11d402785c24ebc0ef823b018a00d4173837904f2128c0408bdd063a010403f82d306220c3420c802728ee497c34682cf05c6138c20a84bd04810b8e30780d714ed0b865eb81de829f4ee40f4406f829e01ba16ec4c506610b3e3b2876b043507660ec80ee810b13542288085106a19c496342c78dc64ac2162c0ab0d190b0e9d78152857f4ebc03842bd853e0aba04bc29d012d0a461cd8136849f05cc11ac13f237e223c0274067849e019a0b4c2350521025e9d78096825b130c0b4812c856700a497242b181f64b940c642af9a321a32099ca99026642020a7c173029d0ab6153836a854b05c41c68c4a850743dc422410f84ba043a0c1d517030501b6141806c83c71d340f141ad8de206b2102c20525a500ce24e803284271394109406f80de081a151c29f0121053e0bd8134801300240a74073801201ca007c009001d0a860048ab48537002477a42918012346a145c009196d0a260049034850f00246224281801232ca13fc009195509ee0048ddc84eb00246574273801232b2138c0091eb509be0048c1e84db002465a426b80123672134c0091b21098e0048dde84c3002465c425f801232c212bc00918a909560048d4e84a300247ce424d80124042125c009205d09160049036847f00247ac423b80123b6a118c0091fa108be0048fd2845b00247e6422980123762112c009205108860048ca88437002481642158012409a108c0091bb5082e0049032840f00247ab420380123afa0fec009191507e60048c2083df002476c41ed80123b720f5c0091dad07a60048cf883bf00246c141d780123b7a0eac0091845074e0048e7c83a3002460e41cb80123a820e0c009206106e6004902a836b002481c41b180123f3a0d7c0091e7906660048f5c832300247aa418d801239aa0b2c0091e45056e0048f2482a7002477e413580123c82097c0091e3d04ae0048f26824b0024683411380123c5a082c0091e050406004901281fb002480740fb80123b2a07bc0091a7d03d6004900c81d300247e040e78012326a072c0092029038e0048d4a81c300246a940d580123442061c0091a4102de0048f84814f00247cd40a380123dd204dc0091f41025e0048d1480fb002479c407780123e62038c0091d1d017e0048f9e80bb00246324053801236e2028cdff0013014400480532772446a029c23100a3002410d93b91a1d011e154953880831b7c374863b26dd007e514801e80770a9c1cb84648057127c01c827920fe0c743168ccd00a6014408993130df22d5c167820b0f120e9418894771629009e21e8d12803f17a42f385810b0601c2009c5eb23764a62004d49d001207bc67f4009801203ea006d5171d3d00260139111004e007c004849106f200ac01d800d0026010480d8dd301aa53fc78c88710fb24f240a380e0808300349a692cf1ba2375405181de80270de4004801f004e00ac01d80130082124477494ff10e21f649e481471d6e03548ee80470d864c247984047a6123cca020d1dd0705004e967934d00b6124402084cb29fe17e4437886700260b541168647220a14740ea86b280834ccc6f4403b807608c401d827106b6011a01dc03b118a5454108403ba69a00ec95b82908077016c35f803b05aa455411d403b918a3682015c00d001200ac768934d00f900ae99880278012007c013803b00ba01040158e03062a077a015c0411c0a380c0158df680830aa40208e1300be1afc1be405f8082384c2488e0f211e215c4398e1109960894a19405d8076002402f804309224d6400683791dd23b3c35f805d1dd5017e01382a9003e009c1388041898a057c877403b803e009c01d8579098a0d94006921f035e3b4a01dc6bf001a487c0d78ed0804f00242488119004e35bc35f8d71001a47746b54027804e002401d804309220104021849106f21afc02f935904e1017e0068dd100ba37a2020cde726b2367a01dc00d004e007c004803b00820b14095404180120de402e81048077124434c86bf0256379c30684971bde1e042fb81fd1716493c6ca879528b9009e00484910232009c6b7800d004e007c00483790076010402e812a8077009c00f800906f2017c5f4803a80bf00343618dd6804f00249a6800d004e35ac35f91dd1ae1009e004800d0d7e4d3400f8379004e4ebc020cbef1baa00ee02f8607054a4cbc2948497084a05c4975943d0e86232a013c043099e0214006934d005a124422780270c4a423c0eb809b10a6092c12890670372494ca0480e3081a0b0c41187ed17b247745f640279b6247746d3401f803e) (ReplayFast.packedGroup 6 0x52ec02487d702e2419c83782bb0522013a02ac053006e00b40a4802b004e08c40519393053a1f74448807f1d55014e11d8037005a0004013849f02ee013e042868c806f00042c280272212126401680890056027c0678191044a03d401b807727261f7c3eb884920ce41bc9a282bb007b05c4148804e806f4424110827f012500b60008027006e009c016803d00d500b602a802b005a09ec029826902e608d4131406b83aa09bc0138db5000101560ef800102f2009a01cc585034500de12b8c53007100b6000802700aa08a413f8221271d00ae0e980370112009c00082e706f2027c035802b0d1a0a6c016858b02d601bc03a80cb011e0a040b2824d0666124ca2f91150206006ca01408f8112162c0b5829b019602c43464075893203ea037c037000201ac015868d01120a6c04c802d804e01bc013829f011e1f5c83387f700ea00b404b8173012a4a1c05084a5057604841c6809d2322517a04ec4e300f203d204ac0e3184a03da016d06705ce0de46008287005a04ba03ac499221203d4600812e805701ac01b8027000200ac04a8165023601d41264095800200dc035802b004e025404c809d02e601d4089409d80560274001802700ea039204ec149024a4de494387dd094a22448ba812a8133046c0c64095800200dc035802b0932025408980e5000715bc0a486010ec645d494a888d00061fdc7bd4095806e0004035802b023602549c982c2812b046c0a480270fbe1f74461889102561d8c8ba9335094e140489686190d2e0a7405c81528057009c015806f82ca08948848c2504aa0acc126402b812a009c043802b00de026403a80f48133309407d4097825e30940894095804e0b9c1bc84e302e205cc143812f0982181c2bc8513262e17943ba85252709021e09c813b025e1304635406f89aa0124943809680d700dc044809f00d6032c68c868d00de05242c58087089a09143b380ae810f00dc044809f00d6032c68c868d00de05242c5876b089a02ba035c0011a321a3401b806f0292162c044849900d6093414f94bb0fbe1f74424880901ca3acc15281a880d7009c24f80011a321a3401b806f0292022404282450ece01aa042c1490b16022414f876b297601243ef87dd02e221244488c4b071a0f240de813280ff18043b19335072a2fe2037c03700020b9c1bc8d190d1a01bc03d822504fe038c14f915f0fbe1f5c4249067009e05c49a2807e809f1a34112829f0112013a03fc18301e901ee08e802680df00dc01380011a321a340a380890932442407a8225053e023c02487df02e22124027cc4b04360e340274037804e00041738379006e095c01cd38f04d500de01380390b1601bc0ef812d004e0b9c1bc8001056a07540c6829301f602f401b4075847a517a037c00103be009c26184e3025101ae2c5816f0d1a113450b806b085e05c45718c4b22ca104c8ca943707ad00e601382e706f2000401c80558002138c03c8026807308a413f938e80631d6493e4005a50e038a000c1d3000a0004018806f03de13640c681e902764a1a018c1ef000a0004018822303d100c60bd84d9000a027c00081eb03d205a4943400183a6009c8848005000207bc044809f0356059c150806f03d617d43078a90800300ac00281ef000208ec2fa856903ba03ec018868c8003009c01c849f0002140423584ab25860152018c4d9009601d40bb80728057009c88481ea800b01ec00281df03a61a6411d81ef01ba07aa002c14f03d201ec01381df24f2140401581d303d607bc0029329027e0632002c005009649d4089402b805608ec30780d7231e1a3422680308057009c93c85170a1e127c82d84c300720dcc36880c50056026203dc0272632077a035c3bf2689018e14b829d004205dc7bb404f828e3aca011c2b90045011e224800f1469010604f84d5013900d602782448063003c22482cf16f100b62bc90670d0600c2013c203047601ec0138041036607440fc802d2a2e03ec26a848d006a077c02681cb28c60a5c0354035aa2e03ec24684d504de07540e8802d089e1a6401a81eb008e072c9a4807100c606348ce82bb20de1f943f3885507261f4c431846308c219dc9fc840b0c42021a031d1bb0c1609bc0ea807e808f031c13e81c305524a14023878708ca05749d3404180f6545c02081df004e074c03d84e3005a027c07d82b1091a161408c81cb28c61f5c9f483430c0e131a020c02700c6074c03d809f2a2e03ec1f381eb010a03440e5934900e20254346814b008102560e582b703ae093c04a815703190216013807b03a6545c07d83e703d61234042818d01b2074ca8b80fb091a0f9c0f58085031a161427193e910a6423c15f40d9aa2e03ec24681d30bde4ebc0388859055d0216a8b80fb09c615bc042888d237e075a040c19d29e501fe2718585031e4f540a886d5031201a42f48525216a08cc31a914880f70204013802d008601ec0f781eb09b201fc06c81b70396074c0c69463052e1f741068253112205c415d868103ae0794162407b83de02040f581df04b61a6401380dd03a6031c13e818d03024ebc16582a9250a011c03891d700f6057427b81cf0c4a478c66a86ed163d03762b484d90bea544c0bd87e50fd2460c3fc889b28e2175c346918f031a46fc35c94868103009c04080890086018c0f7807f18a2072c14b9211041a)) (q (ReplayFast.packedGroup 6 0x2302033d111000101660888000808f053401481fe8087131c0dd4039807208ea019c0010342139493140238ed2188c34b401f8b16010c003c001000e56440238283000f574416f9555227e006c3a682db000e006400f8585004644ec0ed81e10065007e89f801b23c20164155874d032e23a416d800709ca417c305801e800f4d6c003820280c71c443bb400383be000c0f54059a6b6065c30595d723d223a43a6801b00b247841e282b9079e0f6c08488c880674b540194061836a0394131867308a2020c8384055801a17d400940538a0201463f0810c809f39fc073403f840600045d0803e80971a043524049847e17d41254047846208bc35e824680870a840ef4041837e074a01fc007047644440f481df259e15d40f6848d23ba03ea01ed2cf020100ee96781c0800300040284039a59e07b2000c23b259e000201ad2cf0475000600081ec805f15ac2b68838805b143496d402b893a12dc258927d08d61d5c86340278a1e4b6a00ec49d09821834a3585130c3218b4319801d24961a5a011c6e10359008614480f10499004e0e68270801b081c0e0935501f9000e0a1818c800308ec001800d004e0004011802f00721a3414f802d0fba2244015808902da0504305809f093a004c01a80410ed615bc2d28501003a0084329803a80430334010403ba5aa182c2719095038619243c587870079004ea8b849d0d1a00bc30584e3007e17ac31b846d095e456c030830300d2004c11987870bc6113416785390a6e2b945408afd1552049c03280e0807300e4013800100460034044804303ce0a5c14e80a300ba00ea021c0010046545c0068039004e00bc01687d720ce07a4023807101f641bc55f802725aa1a0400680430002008c017802d0fb61f4c3eb860b02fe1cbc3c38033039603e40334047804e0004011860b05ce0de41f6803b859600ea020c02b03d500ee96a86810c160a9c01d82ad040a00f608480328073009c0008023005e027c01f860b09c61274a8b85eb0c6e11b4257915b00c20c0c034801304661e1c2f185390a6e19ac3248249034a0d82017c0ef06e60992011c00d005e1a340118034805f00340178039053a01c201cc027001a00040ec802d0fae419c01a81ef285207a201bc2a708c900d6001818c805f009c0ea826f0e72004a015c027276200aa016d15f03d100ae013851300021834260800d011212748fa946b08d60074319862d002a00ac13791fd247e16dc0b0920b057219fc912402b804e144c24e946b0c5a18cc00680010c1a007400182e706f247f491f81610d1a0634011c23903dd008615c8a02801b096c013800124e6077a001c23b005a00ac2718001031e182c2c285e90f0e575c192809f0006022400680ef019a009ca81801325ae1a340108022805b000401395030006003401584e30c16313c2c293d5005a063c2f487870a4a575c192808900c603d426a8253093a48c400992d505764b5c15c92990c7100b607781e8805708ec0068027093a000c07781e9005a1f5c833802b09be191c839928105764afc10586cb036100ae01380010006003404f808901de540c0f4802d0fae419c066804100561a048a09253057605c4055868d0042113415c82cf148100b692881ca8057000c013849d001a03bc04f803f0bd618dc23680610a2e12ac258820102ee008412982bb1f6606b4009400d804e000400684e30c16063c2c293d5010200e48ae85e90a4a003e3c3800585ce0de424e8004801b08ec01380012a06000c9d78089001a3464346800903de01cc15187dd112207940eb400d804e0004a8181ea800b4b549188f3b27c1000e11d825b0002009c11381de8003074c006802b005a0004013800500060594118824d02e604ec612822502fa201c01a4003800a00dc0168005001a00ac0008027020a03a4612822d00063aaa002c00d005e00b400084e3004e1354007816502e604ec08d80790009003e006802f005600b4007829701a6013a007c1050566030a006c00f00020034a8b824c801b003c000802b001a00de36580012a2e0392007c0010b0a00bc01680890056027c067802709aa003c11f825718a606bc06a873d24a2094c3eb82bb20ce4d1406f8171002601aa007c4d500021614017802d011200ac04f80cf004e00dc0a4800f05020b0412a9379250e1f5c0b8906720de037c15d829100263274023400f805a00dc0a4858b00021614044802b013e033c01e8297297601243eb817120ce41bc15d82910d1a003c224844d23cd00f601680370292162c26a80010b0a00bc044802b013e033c0619379250e1f5c0b8906720de3aac15d87630522003c52a4037806e012c1124037806e13540008585005e00b401382970d022f4c071925104a61f7c3eb82bb1092419c01e9344809701ec00040378056000403d822c805f00ac0008499006e074c0178027221200ac01680010096046c0b28105009f1b2c095404b844a08b40978087052e0322017c001093200ac0178037a3e603a2017c0010b0a009c01680890056027c067802f047e06bc14b803700fa4e4c3eb906720de4d1415d817100d500de6298257012500be02584d5005a00dc0008585011200ac04f80cf0292014c02a804f04a200bc14781c925c61f5c0b8906720de0aec035c291008f0ae4023404f806e00b40a4805500021614013849f052e) (q (ReplayFast.packedGroup 6 0x413b82d500260c2c146800f0406502c3ee88910fb6215c3a18349069a4cc41738379009e02fc0f48029001219b49f086430c32118c19e84a9091a044c0b191bf01ea181c07680110f0e0082002c0010e860d241a684e5093a4f84319800524d62d5c95e91b4800b000424e874306920d3416a80090f0e0014973801915d2177c82e401780024a6423380168027000421e84e5005e0c1400480a4801f019c0ef400d869a4c02004c001001a064c0eb800100460024007800d0d1a004c1738379031603045ca8007003e04240ca801900360e82011c001001a45fc173837906b640f2004c001001e00348bf80090d1a004c173837906b64adc00388a7017e07a4014802304363bb404d856905320184122402380020034007818b0182008c0fa85ef03d6000400680070d1a062c06080bf03d21d9c16480b3015a12dc00d828503de0a342b48046804700040068007001e004c346801f05ce0de40c580c1172a110c21d836100ae525200fc27f04be082402e40138002236c006400f8002165c006c0390002545400082d5001a15fc0078013003e22aa010d20b0e3218ec32a93ec803f20cc07981368027000400782e706f20b5412e84e700f600342bf801f0026008425886b7245a20cc32486510cae04dc0cf806880430004091800c803f000400680a9007e04c41014013800200342bf81bb0002003c00982d504ba139c006857f09621adc419909f026e021410f8381003e02d42d9855e803f000425882d50afe16bc2cd401380020b9c1bc82d504ba139c03d8699001a15fc08b8011020e20cc09b819f042e03fc82a8745010a16bc2d483630026007c5b18b7516fe2ccc5b687010041007e3db801e80431cec20382371c4a235200fcb71161201041d88a890d1a0dec1fc40138f661eac5b08ae116d62cc420383bd046e0b6488b400f80020b5412e800d0152139c2bf82e706f20684019860722ee00b4007802511a21e1c03f8203003222a43a0803f0ef60cfc0d385b5060a00460a2813c801b000400681a10b0a004c9268043001f00040d082d520ba004417383790b0a13948ae807b004e00ac35b81f3001d004e000800d266201cc88880012662008400980bf03d2007c81e92cf01024de40da82030fba1d8c300849d1122169c28085eb00be0a745fc8619059211bc0088024801b000401e805b00ce003406b82e706f202fc0f4803b004640f42b480510d1a10dc21e804900aa018c02c864b21390166000903d0076004c967805880c7000403a83610aee12d406d83c700f1016e035800080ab000405f81e901ae008c81e803b0ad20144346843d05ce0de4166830100aa013c2bb404980020b9c1bc80210092138402d82cd03f50146014814d0d2a0614122403d8002003401e88aa807f0394122807d04c500f6419802f060a1192017c1e30001008e0378224801b000400680d70c1e0b9c1bc80bf03d2013c01e8215040e09cc13a820b007e08449bc81490fbe1f5c3ee88c310be224401d82d50306092c07e876322d24cd4022807d094a129c28082030bd6127405382bd269e159434b80230a3a018c30e802f08fa16345b3403f8416092c01f86bd038100fe00080bb05ce0de427382d5249a01ec04a403d8002013c006860f05ce0de405f81e9007a545484e8497287614b4325803f0f260d843a185650a02019c0768263043606640148050807f0004173837906920b440f8403d8002013c06b82e706f200f410d819901ca15a407881b509ce0b5403b403d809e003406b860f05ce0de401e80ed027a43c416393990e9e01fc1ab871b190d00f6000804f05ce0de439f803d106600fc3c6879100fe067c3798746807f000413388330e86013c06b860f0dde16243ab8079217a14c40428073004200fc3b180bb14ed00fe01082e7007e4b3c043408580021d5c173837909ce48b43c4864900e900fe000849d0cae080c9168081207900f630780d7007a07dc24e803e807b000430780d7001a021405f81e900ca2cbc0ac865901760bfc359803d207a004c010806f01e20162042ca830f4e2a1a006c0010592000405f804f0126025c2a88545010a1564a1d808f00260034039803d01e2008402c903c812f035c307813d01da4e641ab83490229024e00080d705ce0de410d81991dda15a404981b509ce01de03d807704c602ec9268095833e495a03bc001048a02fc0f48029029201da049c0010332086c07c80f109ae03949d09105092e02ec0b8943b04c614741508258811f516401f4087800250ec06b860f037209c4144826d051607040da876316ce2de45c98b89020210c420284750a3e485c5cb82370cb22cda042c001017e0e2402782e706f2139c03d811480c7000427380630e9e19fc35b403d807a0082041d0d7038d00ee01d824a81030084967807d020101fe00086f9236a190c916407d800202fc3f981e880f700041a68357033622a2024c001017e07a41128021051208fc1258049092e135c9bc810b043101660008149017e07a401485690bea1a5434693790fae020c08095070ce2465a02ac001207a02fc0f48029209e00340098073004201542b481490d2a016434640798002066cac540778d2a0aba03ac0010aee22a2039c001037203c407a406fa59e06e2027c001009e03c41fb826080d7013c0788260804300840004069841e) (ReplayFast.packedGroup 4 0x8ec04681cb00020014aca8001000a231411d800300020014007804d000e02dc0fe806c800f490c038400381f6001c0f6800f053a001402682030ce600240c68001001e00141738379017e07a4014808900123f2c45e87d7003a000c0484007800a001c0f7400583a6002401a800b02b64ebc000800b001200d40ad8165001e5454089807d04061274002813509a202fc0f4804502a64e4c3eb885f05aa139c14382e706f200a43409095045618f4025847d0036005428e905d001a043c0758011098204bc029934e8023000401881ba801708ec000800f027602fc0f4802901161f5c3fb80390026005cab0838d1a56002c0ba87dd1122219c00282d509ce0b9c1bc800900e20044101951501f613447e5867124d623a47c780370efe1094006868d2b6a2ed4aa694710bde090c0f54017800a07ba009d3af00710046000800f0aea02fc0f4802901161f7440487df07320b9c14e862505ae0874406870f00ca020c0e285fb10990016000804f05ce0de416a80050d0207cc91686490425001602782e706f20d341a4874304ee0014008849d0cda4f84321801680230004002850104ee0b54009830b051a003c10194cd0021001602782e706f2003c0028203002212242ba823a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31814 : (runProg 6 (evenMask 217) (s31814,get4 s31814 0) p31814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7760 u118 118),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1553,(R (R Z6170 u10 10) u74 74),Z1553,Z1553⟩,⟨Z2451,(R (R Z7047 u10 10) u74 74),Z2451,Z2451⟩⟩,⟨⟨Z193,Z3716,Z193,Z193⟩,⟨(R u85 Z1077 85),Z4919,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1813,(R Z6481 u118 118),Z1813,Z1813⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7199 u10 10) u74 74) u118 118),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z3984 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨Z2117,(R (R Z6762 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u57 Z2949 57),Z7333,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4348,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5751,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),(R (R Z6908 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,(R Z7519 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7794 u118 118),(R u65 Z32 65)⟩,⟨Z922,(R Z4776 u8 8),Z922,Z922⟩,⟨(R u91 Z1596 91),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,Z7090,Z2558,Z2558⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1117 u21 21),Z5078,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u116 Z1860 116),(R Z6590 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2811 56),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z642,Z4080,Z642,Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5305,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),(R Z6821 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),(R Z7372 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z765,Z4460,Z765,Z765⟩,⟨(R u85 Z1487 85),Z5954,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2351 u38 38),Z6944,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3270,(R (R Z7545 u104 104) u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7840 u118 118),Z88⟩,⟨(R u91 Z973 91),(R Z4811 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z6250,Z1646,Z1646⟩,⟨(R Z2619 u52 52),(R Z7142 u118 118),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z387,Z3813,Z387,Z387⟩,⟨(R Z1169 u21 21),Z5106,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1936 101),(R (R Z6628 u104 104) u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2863 56),(R (R Z7251 u10 10) u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z679,Z4168,Z679,Z679⟩,⟨(R u27 Z1364 27),Z5452,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2257 108),Z6850,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3094 108),Z7429,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z790,Z4548,Z790,Z790⟩,⟨Z1512,(R Z6018 u118 118),Z1512,Z1512⟩,⟨Z2381,Z6980,Z2381,Z2381⟩,⟨Z3319,(R Z7652 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨Z1018,(R Z4870 u8 8),Z1018,Z1018⟩,⟨(R Z1734 u38 38),(R Z6370 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2689 116),(R (R Z7174 u10 10) u74 74),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3866,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1193,Z5145,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R (R Z6731 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2931 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4264,Z713,Z713⟩,⟨(R u91 Z1393 91),Z5539,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),(R Z6881 u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,(R Z7476 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z818,Z4648,Z818,Z818⟩,⟨Z1537,Z6084,Z1537,Z1537⟩,⟨Z2427,Z7022,Z2427,Z2427⟩,⟨Z3380,(R Z7681 u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R (R Z7767 u118 118) u128 128),(R u1 Z11 1)⟩,⟨Z883,(R Z4758 u8 8),Z883,Z883⟩,⟨(R u27 Z1565 27),(R (R Z6178 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,(R (R (R Z7052 u10 10) u74 74) u128 128),Z2465,Z2465⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5054,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1818,(R Z6538 u104 104),Z1818,Z1818⟩,⟨(R u56 Z2755 56),(R (R Z7204 u10 10) u74 74),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4008 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1248,Z5190,Z1248,Z1248⟩,⟨(R (R Z2140 u10 10) u44 44),Z6774,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2953 57),(R Z7340 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,Z4384,Z751,Z751⟩,⟨(R u91 Z1430 91),Z5772,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6914 u10 10) u74 74) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3252,(R Z7528 u118 118),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R Z7805 u104 104) u118 118),(R u1 Z36 1)⟩,⟨Z930,(R Z4783 u8 8),Z930,Z930⟩,⟨Z1618,(R (R Z6214 u10 10) u74 74),Z1618,Z1618⟩,⟨(R Z2563 u52 52),Z7109,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z331,Z3776,Z331,Z331⟩,⟨(R u85 Z1124 85),Z5086,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6606 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2819,(R (R Z7236 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,⟨Z1318,Z5324,Z1318,Z1318⟩,⟨(R u108 Z2201 108),Z6827,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7385 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4476,Z771,Z771⟩,⟨Z1496,Z5968,Z1496,Z1496⟩,⟨Z2366,(R Z6951 u104 104),Z2366,Z2366⟩,⟨Z3274,(R Z7558 u118 118),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R (R Z7847 u118 118) u128 128),(R u1 Z100 1)⟩,⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨(R Z1656 u128 128),Z6276,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2627 116),(R Z7150 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z396,Z3829,Z396,Z396⟩,⟨(R u85 Z1177 85),Z5110,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),(R Z6678 u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2873 56),(R (R (R Z7256 u10 10) u74 74) u128 128),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z686,Z4184,Z686,Z686⟩,⟨(R u91 Z1379 91),Z5474,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),(R Z6855 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3112 57),Z7447,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4568,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1524,(R Z6025 u128 128),Z1524,Z1524⟩,⟨Z2388,Z6995,Z2388,Z2388⟩,⟨Z3337,Z7658,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3663,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1025 116),(R Z4877 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1759,(R Z6389 u118 118),Z1759,Z1759⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7179 u10 10) u74 74),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1202,Z5158,Z1202,Z1202⟩,⟨(R Z2009 u104 104),(R Z6745 u118 118),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2936 121),(R (R (R Z7284 u10 10) u74 74) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4288,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1397 27),Z5616,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z6887,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3175,(R Z7486 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z822,Z4668,Z822,Z822⟩,⟨Z1541,(R Z6092 u118 118),Z1541,Z1541⟩,⟨Z2432,Z7029,Z2432,Z2432⟩,⟨Z3386,Z7695,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R (R Z7773 u104 104) u118 118),(R u65 Z19 65)⟩,⟨Z894,(R Z4762 u8 8),Z894,Z894⟩,⟨(R u27 Z1572 27),(R (R Z6194 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),Z7077,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3746,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1108,Z5066,Z1108,Z1108⟩,⟨Z1831,(R Z6565 u128 128),Z1831,Z1831⟩,⟨(R u56 Z2766 56),(R (R Z7209 u10 10) u74 74),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4020 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1252 u120 120),Z5213,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2148,(R Z6785 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R Z7359 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z755,Z4412,Z755,Z755⟩,⟨(R Z1469 u21 21),Z5788,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2335,(R Z6924 u104 104),Z2335,Z2335⟩,⟨(R Z3260 u128 128),Z7534,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z7810 u104 104),(R u1 Z42 1)⟩,⟨Z934,(R Z4797 u8 8),Z934,Z934⟩,⟨Z1625,(R (R (R Z6224 u10 10) u74 74) u118 118),Z1625,Z1625⟩,⟨Z2577,Z7116,Z2577,Z2577⟩⟩,⟨⟨(R Z349 u69 69),Z3784,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1132,Z5094,Z1132,Z1132⟩,⟨(R u101 Z1892 101),(R Z6612 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2853 u120 120),(R (R (R Z7240 u10 10) u74 74) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1331 u10 10),Z5370,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2222,Z6834,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7395 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z775,Z4512,Z775,Z775⟩,⟨Z1503,Z5992,Z1503,Z1503⟩,⟨Z2371,Z6957,Z2371,Z2371⟩,⟨(R u56 Z3278 56),(R Z7566 u128 128),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R Z4849 u8 8),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6290 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2675 116),(R Z7162 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3840,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1182,Z5117,Z1182,Z1182⟩,⟨(R u37 Z1969 37),(R Z6703 u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R (R (R Z7262 u10 10) u74 74) u118 118),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z699,Z4216,Z699,Z699⟩,⟨(R u91 Z1384 91),Z5481,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),(R Z6861 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),(R Z7458 u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z808,Z4588,Z808,Z808⟩,⟨Z1529,(R (R Z6036 u10 10) u74 74),Z1529,Z1529⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,⟨Z3352,(R (R Z7664 u104 104) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z184,Z3690,Z184,Z184⟩,⟨(R u116 Z1030 116),(R Z4883 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1763,(R Z6399 u128 128),Z1763,Z1763⟩,⟨Z2700,(R (R Z7186 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5165,Z1212,Z1212⟩,⟨(R u57 Z2070 57),(R (R Z6750 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2941 121),(R (R (R (R Z7291 u10 10) u74 74) u118 118) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨(R u27 Z1402 27),Z5705,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),Z6899,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3183,Z7502,Z3183,Z3183⟩⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨Z1545,(R Z6097 u128 128),Z1545,Z1545⟩,⟨Z2437,(R Z7036 u128 128),Z2437,Z2437⟩,⟨Z3433,(R Z7740 u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R Z7784 u118 118),(R u65 Z25 65)⟩,⟨Z901,(R Z4767 u8 8),Z901,Z901⟩,⟨(R u91 Z1586 91),(R (R Z6199 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7083,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u69 69),Z3752,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1112,Z5072,Z1112,Z1112⟩,⟨(R u108 Z1853 108),(R Z6571 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2806,(R (R (R Z7214 u10 10) u74 74) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z619,(R Z4040 u8 8),Z619,Z619⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5221,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z6803 u118 118),Z2160,Z2160⟩,⟨(R u121 Z2977 121),(R Z7367 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z760,Z4432,Z760,Z760⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨Z2342,Z6932,Z2342,Z2342⟩,⟨(R u56 Z3266 56),(R Z7540 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R (R Z7817 u104 104) u128 128),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),(R Z4804 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R (R (R Z6230 u10 10) u74 74) u128 128),Z1635,Z1635⟩,⟨Z2587,Z7135,Z2587,Z2587⟩⟩,⟨⟨Z381,Z3791,Z381,Z381⟩,⟨(R Z1147 u118 118),Z5100,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1898 101),(R Z6624 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2857 u120 120),(R (R Z7246 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨Z1355,Z5402,Z1355,Z1355⟩,⟨(R u108 Z2253 108),(R Z6845 u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3074 u52 52),(R Z7403 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z783,Z4528,Z783,Z783⟩,⟨Z1508,(R Z6000 u104 104),Z1508,Z1508⟩,⟨Z2377,(R Z6974 u104 104),Z2377,Z2377⟩,⟨Z3283,Z7646,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1013 u52 52),(R Z4862 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6356,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2682 116),(R Z7170 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3860,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1187 85),Z5135,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),(R (R Z6714 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2924 57),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z706,Z4244,Z706,Z706⟩,⟨(R u91 Z1389 91),Z5500,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),Z6872,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),(R (R Z7465 u104 104) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z813,Z4616,Z813,Z813⟩,⟨Z1533,Z6067,Z1533,Z1533⟩,⟨Z2407,(R Z7010 u104 104),Z2407,Z2407⟩,⟨Z3373,(R Z7675 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z189,Z3710,Z189,Z189⟩,⟨(R u116 Z1034 116),(R Z4888 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1787,(R Z6464 u104 104),Z1787,Z1787⟩,⟨(R u37 Z2712 37),(R (R Z7192 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨(R u121 Z2096 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),Z7308,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z732,Z4328,Z732,Z732⟩,⟨(R u91 Z1422 91),Z5736,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),(R (R Z6903 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7509 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z830,Z4724,Z830,Z830⟩,⟨Z1549,(R (R Z6102 u10 10) u74 74),Z1549,Z1549⟩,⟨Z2444,(R (R Z7041 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3443,Z7754,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7761,(R u1 Z5 1)⟩,⟨(R u65 Z866 65),(R Z4753 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),(R (R Z6172 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,(R (R Z7048 u10 10) u74 74),Z2455,Z2455⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3718,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5005,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1814,Z6488,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7200 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z3988 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1238,Z5181,Z1238,Z1238⟩,⟨Z2122,(R (R (R Z6763 u10 10) u74 74) u128 128),Z2122,Z2122⟩,⟨(R u57 Z2950 57),(R Z7335 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z742,Z4360,Z742,Z742⟩,⟨(R u91 Z1427 91),Z5752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3233,Z7520,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3539,(R (R Z7795 u118 118) u128 128),(R u65 Z33 65)⟩,⟨Z924,(R Z4777 u8 8),Z924,Z924⟩,⟨(R u91 Z1597 91),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2559,Z7093,Z2559,Z2559⟩⟩,⟨⟨(R Z322 u8 8),Z3760,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1119 u21 21),Z5079,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6592 u118 118),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u56 Z2813 56),(R (R Z7232 u10 10) u74 74),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z643,Z4084,Z643,Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5312,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),Z6823,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7374 u104 104) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4464,Z766,Z766⟩,⟨(R u85 Z1488 85),Z5956,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2353 u38 38),(R Z6945 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3271,(R Z7554 u118 118),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R (R Z7841 u118 118) u128 128),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R Z4812 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,(R Z6262 u104 104),Z1649,Z1649⟩,⟨(R u116 Z2621 116),Z7143,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z390,Z3816,Z390,Z390⟩,⟨(R Z1170 u21 21),Z5107,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z6654,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2867 56),(R (R Z7252 u10 10) u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z680,Z4177,Z680,Z680⟩,⟨(R u27 Z1365 27),Z5453,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z6851,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7431 u118 118),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨Z1516,(R Z6020 u118 118),Z1516,Z1516⟩,⟨Z2382,Z6982,Z2382,Z2382⟩,⟨Z3321,Z7654,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u116 Z1019 116),(R Z4873 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1735 u38 38),(R Z6371 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2693 116),(R (R Z7176 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1194,Z5146,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z6732,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7280 u10 10) u74 74) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z717,Z4272,Z717,Z717⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨(R u108 Z2274 108),(R (R Z6882 u118 118) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3172,(R Z7478 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z819,Z4652,Z819,Z819⟩,⟨Z1538,(R Z6089 u118 118),Z1538,Z1538⟩,⟨Z2429,(R Z7024 u118 118),Z2429,Z2429⟩,⟨Z3382,(R Z7685 u118 118),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7768 u128 128),(R u1 Z15 1)⟩,⟨Z884,(R Z4759 u8 8),Z884,Z884⟩,⟨(R u27 Z1566 27),(R (R Z6180 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2468 108),Z7054,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3724,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5058,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1819,(R Z6540 u104 104),Z1819,Z1819⟩,⟨(R u56 Z2757 56),(R (R Z7205 u10 10) u74 74),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4009 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1249 u120 120),Z5191,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6776 u118 118),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2954 57),Z7341,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z752,Z4388,Z752,Z752⟩,⟨Z1446,Z5773,Z1446,Z1446⟩,⟨Z2329,(R (R Z6915 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3257,Z7529,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7806 u104 104),(R u1 Z38 1)⟩,⟨Z931,(R Z4789 u8 8),Z931,Z931⟩,⟨Z1620,(R (R (R Z6221 u10 10) u74 74) u118 118),Z1620,Z1620⟩,⟨(R Z2567 u52 52),Z7112,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨(R u85 Z1126 85),Z5088,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1889 101),(R Z6608 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2824,(R (R (R Z7237 u10 10) u74 74) u128 128),Z2824,Z2824⟩⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,⟨(R Z1328 u10 10),Z5325,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2203 108),(R Z6828 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7387 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z772,Z4488,Z772,Z772⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨Z2367,Z6953,Z2367,Z2367⟩,⟨(R u56 Z3275 56),Z7559,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7848 u128 128),(R u1 Z101 1)⟩,⟨Z992,(R Z4843 u8 8),Z992,Z992⟩,⟨(R Z1657 u128 128),(R Z6282 u118 118),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2630 116),(R (R Z7151 u104 104) u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3830,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1178 85),Z5112,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z6682,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2874 56),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z687,Z4188,Z687,Z687⟩,⟨(R u91 Z1380 91),Z5478,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),(R Z6857 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R Z7450 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4572,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,(R Z6027 u128 128),Z1525,Z1525⟩,⟨Z2389,Z6996,Z2389,Z2389⟩,⟨Z3339,(R Z7659 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3665,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1026,(R Z4880 u8 8),Z1026,Z1026⟩,⟨Z1760,(R Z6390 u118 118),Z1760,Z1760⟩,⟨(R u116 Z2697 116),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1205 56),Z5159,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2028 56),Z6746,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2938 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z721,Z4292,Z721,Z721⟩,⟨(R u27 Z1398 27),Z5660,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2281 37),Z6892,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3178,(R (R Z7487 u118 118) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z823,Z4672,Z823,Z823⟩,⟨Z1542,Z6094,Z1542,Z1542⟩,⟨Z2433,(R Z7030 u128 128),Z2433,Z2433⟩,⟨Z3390,(R Z7696 u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R Z7774 u104 104),(R u65 Z21 65)⟩,⟨Z895,(R Z4763 u8 8),Z895,Z895⟩,⟨(R u91 Z1580 91),(R (R Z6196 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2499 57),(R Z7079 u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z287,Z3747,Z287,Z287⟩,⟨Z1109,Z5067,Z1109,Z1109⟩,⟨(R u108 Z1846 108),(R Z6567 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2768 56),(R (R Z7210 u10 10) u74 74),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4024 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1253 u120 120),Z5214,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2154 108),Z6797,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z7360,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,Z4416,Z757,Z757⟩,⟨Z1470,Z5821,Z1470,Z1470⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨(R Z3262 u128 128),(R Z7536 u118 118),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R (R Z7811 u104 104) u128 128),(R u1 Z45 1)⟩,⟨Z935,(R Z4801 u8 8),Z935,Z935⟩,⟨Z1626,(R (R Z6225 u10 10) u74 74),Z1626,Z1626⟩,⟨(R u116 Z2581 116),Z7131,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3786,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1133,Z5095,Z1133,Z1133⟩,⟨(R u101 Z1894 101),(R (R Z6620 u104 104) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2854 u120 120),(R (R Z7242 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5371,Z1344,Z1344⟩,⟨(R u108 Z2250 108),Z6837,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7396 u118 118) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z777,Z4516,Z777,Z777⟩,⟨Z1505,Z5994,Z1505,Z1505⟩,⟨Z2373,(R Z6958 u128 128),Z2373,Z2373⟩,⟨(R u56 Z3279 56),(R Z7640 u118 118),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,(R Z4852 u8 8),Z1010,Z1010⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6318 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2676 116),(R Z7164 u118 118),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3854,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1183,Z5129,Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R (R Z6706 u118 118) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2914 57),(R (R Z7263 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z700,Z4220,Z700,Z700⟩,⟨(R u91 Z1385 91),Z5487,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3137 121),(R Z7460 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4592,Z809,Z809⟩,⟨Z1530,Z6046,Z1530,Z1530⟩,⟨Z2403,(R Z7006 u118 118),Z2403,Z2403⟩,⟨Z3353,(R Z7665 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z185,Z3691,Z185,Z185⟩,⟨(R u116 Z1031 116),(R Z4884 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1765,Z6458,Z1765,Z1765⟩,⟨(R u37 Z2703 37),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1214 56),Z5169,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u57 Z2074 57),(R (R Z6752 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2942 121),(R (R (R Z7292 u10 10) u74 74) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,Z4320,Z726,Z726⟩,⟨(R u27 Z1403 27),Z5710,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),(R Z6900 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3194,Z7503,Z3194,Z3194⟩⟩,⟨⟨Z827,Z4700,Z827,Z827⟩,⟨Z1546,(R Z6098 u128 128),Z1546,Z1546⟩,⟨Z2438,(R (R Z7037 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3437,(R (R Z7745 u104 104) u118 118),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R Z7788 u118 118),(R u65 Z26 65)⟩,⟨Z906,(R Z4768 u8 8),Z906,Z906⟩,⟨(R u91 Z1590 91),(R (R Z6200 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z7084,Z2547,Z2547⟩⟩,⟨⟨(R Z297 u69 69),Z3754,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1113,Z5073,Z1113,Z1113⟩,⟨(R u116 Z1854 116),(R Z6572 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2807 56),(R (R Z7227 u10 10) u74 74),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z621,(R Z4044 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5233,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2168 u74 74),Z6804,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2978 121),Z7368,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4436,Z761,Z761⟩,⟨(R u85 Z1481 85),Z5851,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2345,Z6935,Z2345,Z2345⟩,⟨Z3267,(R Z7541 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R Z7834 u118 118),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),(R Z4806 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,(R (R (R Z6232 u10 10) u74 74) u128 128),Z1640,Z1640⟩,⟨(R Z2592 u118 118),(R Z7136 u128 128),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z382,Z3792,Z382,Z382⟩,⟨Z1148,Z5101,Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R (R Z6625 u104 104) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R (R (R Z7247 u10 10) u74 74) u128 128),Z2858,Z2858⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨(R Z1356 u74 74),Z5428,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2254 108),Z6846,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7425,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z784,Z4532,Z784,Z784⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨Z2378,Z6976,Z2378,Z2378⟩,⟨(R u56 Z3284 56),Z7647,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u52 52),(R Z4866 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨(R u116 Z2683 116),(R (R Z7171 u118 118) u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z5136,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),Z6717,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7269 u10 10) u74 74) u104 104) u118 118),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z707,Z4248,Z707,Z707⟩,⟨(R u91 Z1390 91),Z5506,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),(R Z6873 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3144 121),(R Z7466 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z814,Z4620,Z814,Z814⟩,⟨Z1534,(R Z6070 u104 104),Z1534,Z1534⟩,⟨Z2414,(R Z7011 u104 104),Z2414,Z2414⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z190,Z3712,Z190,Z190⟩,⟨(R u116 Z1035 116),(R Z4891 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1788,Z6469,Z1788,Z1788⟩,⟨(R u37 Z2714 37),(R (R Z7193 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z570,Z3891,Z570,Z570⟩,⟨Z1230,Z5175,Z1230,Z1230⟩,⟨(R u121 Z2100 121),(R (R Z6758 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨Z733,Z4332,Z733,Z733⟩,⟨(R u91 Z1423 91),Z5737,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),(R (R Z6905 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7511 u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z833 1),Z4728,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1550,(R (R Z6104 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2445,(R (R Z7043 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3446,(R Z7756 u118 118),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R Z7762 u128 128),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4754 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1558 27),(R (R Z6174 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2458 u44 44),(R (R (R Z7050 u10 10) u74 74) u118 118),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3719,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5020,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1815,(R Z6490 u128 128),Z1815,Z1815⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7201 u10 10) u74 74) u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z3992 u8 8),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1241,Z5182,Z1241,Z1241⟩,⟨Z2134,Z6767,Z2134,Z2134⟩,⟨(R u57 Z2951 57),Z7337,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z744,Z4364,Z744,Z744⟩,⟨(R u91 Z1428 91),Z5760,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),(R (R Z6911 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3234,(R Z7523 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3540,(R Z7796 u128 128),(R (R u65 Z34 65) u69 69)⟩,⟨Z927,(R Z4781 u8 8),Z927,Z927⟩,⟨(R u91 Z1598 91),(R (R Z6210 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R Z7094 u128 128),Z2560,Z2560⟩⟩,⟨⟨(R Z323 u8 8),Z3762,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1122 85),Z5081,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1879 37),Z6596,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2815 56),(R (R Z7233 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5315,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z6824,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7375 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4468,Z768,Z768⟩,⟨Z1489,(R (R Z5962 u10 10) u74 74),Z1489,Z1489⟩,⟨(R Z2354 u38 38),Z6948,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u56 Z3272 56),Z7555,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7842 u128 128),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),(R Z4816 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1654 u128 128),(R Z6264 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2623 116),(R Z7144 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨(R u85 Z1175 85),Z5108,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1940 101),Z6656,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2868 56),(R (R (R Z7254 u10 10) u74 74) u118 118),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z681,Z4179,Z681,Z681⟩,⟨(R u27 Z1377 27),Z5462,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),(R Z6853 u118 118),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩,⟨⟨(R Z798 u8 8),Z4560,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,Z6022,Z1519,Z1519⟩,⟨Z2383,Z6986,Z2383,Z2383⟩,⟨Z3322,Z7655,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,⟨Z1021,(R Z4874 u8 8),Z1021,Z1021⟩,⟨(R Z1737 u38 38),(R Z6372 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z7177 u10 10) u74 74),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,Z5155,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z6738,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4276,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1395 27),Z5550,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),(R Z6883 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3173,(R Z7480 u118 118),Z3173,Z3173⟩⟩,⟨⟨Z820,Z4656,Z820,Z820⟩,⟨Z1539,(R Z6090 u118 118),Z1539,Z1539⟩,⟨Z2430,(R Z7026 u128 128),Z2430,Z2430⟩,⟨Z3384,(R Z7687 u128 128),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R Z7770 u104 104),(R u1 Z16 1)⟩,⟨Z887,(R Z4760 u8 8),Z887,Z887⟩,⟨(R u27 Z1570 27),(R (R Z6186 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2474 108),(R Z7065 u118 118),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3742,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨Z1822,Z6550,Z1822,Z1822⟩,⟨Z2760,(R (R Z7206 u10 10) u74 74),Z2760,Z2760⟩⟩,⟨⟨Z608,(R Z4012 u8 8),Z608,Z608⟩,⟨(R Z1250 u120 120),Z5192,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2144 108),Z6777,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2955 57),Z7356,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z753,Z4396,Z753,Z753⟩,⟨Z1447,Z5778,Z1447,Z1447⟩,⟨Z2330,(R (R (R Z6916 u10 10) u74 74) u128 128),Z2330,Z2330⟩,⟨(R Z3258 u128 128),(R Z7530 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R (R Z7807 u104 104) u128 128),(R u1 Z39 1)⟩,⟨Z932,(R Z4791 u8 8),Z932,Z932⟩,⟨Z1621,(R (R (R Z6222 u10 10) u74 74) u118 118),Z1621,Z1621⟩,⟨(R u116 Z2570 116),Z7113,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3780,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1127 85),Z5090,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),(R Z6609 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,(R (R Z7238 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,⟨Z1329,Z5326,Z1329,Z1329⟩,⟨(R u108 Z2205 108),Z6829,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7389 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,Z4504,Z773,Z773⟩,⟨Z1501,Z5982,Z1501,Z1501⟩,⟨Z2368,Z6954,Z2368,Z2368⟩,⟨Z3276,(R Z7564 u118 118),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7852 u118 118) u128 128),(R u1 Z104 1)⟩,⟨Z995,(R Z4846 u8 8),Z995,Z995⟩,⟨(R Z1658 u128 128),Z6286,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2639,Z7158,Z2639,Z2639⟩⟩,⟨⟨(R Z402 u104 104),Z3835,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1180,Z5113,Z1180,Z1180⟩,⟨(R u37 Z1961 37),(R Z6686 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2875 56),(R (R Z7259 u10 10) u74 74),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z691,Z4204,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5479,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),(R Z6858 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3123 57),(R Z7452 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z805,Z4580,Z805,Z805⟩,⟨Z1527,(R Z6028 u128 128),Z1527,Z1527⟩,⟨Z2392,(R Z6998 u118 118),Z2392,Z2392⟩,⟨Z3341,(R Z7661 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z172,Z3670,Z172,Z172⟩,⟨Z1027,(R Z4881 u8 8),Z1027,Z1027⟩,⟨Z1761,(R Z6391 u118 118),Z1761,Z1761⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7182 u10 10) u74 74),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1208 56),Z5162,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6747 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),(R (R (R Z7286 u10 10) u74 74) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4304,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1399 27),Z5661,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),Z6896,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3180,(R Z7488 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z824,Z4684,Z824,Z824⟩,⟨Z1543,Z6095,Z1543,Z1543⟩,⟨Z2434,(R Z7034 u118 118),Z2434,Z2434⟩,⟨Z3403,Z7735,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R (R Z7775 u104 104) u128 128),(R u65 Z22 65)⟩,⟨Z896,(R Z4765 u8 8),Z896,Z896⟩,⟨(R u91 Z1584 91),(R (R Z6197 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),Z7080,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3749,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1110,Z5070,Z1110,Z1110⟩,⟨(R u116 Z1847 116),(R Z6569 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2771,(R (R (R Z7212 u10 10) u74 74) u118 118),Z2771,Z2771⟩⟩,⟨⟨(R Z612 u74 74),(R Z4028 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1254,Z5215,Z1254,Z1254⟩,⟨(R u108 Z2155 108),(R Z6798 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),(R Z7361 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z758,Z4424,Z758,Z758⟩,⟨(R Z1472 u21 21),Z5829,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2339,(R Z6929 u118 118),Z2339,Z2339⟩,⟨Z3263,Z7537,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R (R Z7815 u104 104) u118 118),(R u65 Z62 65)⟩,⟨Z936,(R Z4802 u8 8),Z936,Z936⟩,⟨Z1628,(R (R Z6226 u10 10) u74 74),Z1628,Z1628⟩,⟨(R u116 Z2582 116),Z7132,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3787,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1135,Z5096,Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R Z6621 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2855 u120 120),(R (R Z7243 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1351,Z5381,Z1351,Z1351⟩,⟨(R u108 Z2251 108),Z6839,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,(R Z7397 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z778,Z4520,Z778,Z778⟩,⟨Z1506,Z5996,Z1506,Z1506⟩,⟨Z2375,Z6971,Z2375,Z2375⟩,⟨(R u56 Z3281 56),Z7643,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u52 52),(R Z4857 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6320 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2677 116),Z7165,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3858,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1184,Z5131,Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R Z6710 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z701,Z4224,Z701,Z701⟩,⟨(R u91 Z1387 91),Z5492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z6869,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3138 121),(R Z7462 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z811,Z4596,Z811,Z811⟩,⟨Z1531,Z6054,Z1531,Z1531⟩,⟨Z2404,Z7007,Z2404,Z2404⟩,⟨Z3359,(R (R Z7666 u104 104) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z186,Z3696,Z186,Z186⟩,⟨Z1032,(R Z4886 u8 8),Z1032,Z1032⟩,⟨Z1773,Z6460,Z1773,Z1773⟩,⟨(R u37 Z2706 37),(R (R Z7188 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1216 56),Z5170,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2076 57),(R (R Z6754 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z7299 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,Z4324,Z728,Z728⟩,⟨(R u27 Z1404 27),Z5723,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),(R (R Z6901 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3203,(R Z7504 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z828,Z4704,Z828,Z828⟩,⟨Z1547,(R Z6099 u128 128),Z1547,Z1547⟩,⟨Z2439,(R (R Z7038 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3439,(R Z7746 u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7789,(R u65 Z27 65)⟩,⟨Z908,(R Z4769 u8 8),Z908,Z908⟩,⟨(R u91 Z1591 91),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z7085,Z2548,Z2548⟩⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6578,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 Z2808 56),(R (R Z7228 u10 10) u74 74),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z631,(R Z4048 u8 8),Z631,Z631⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z6805 u128 128),Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R Z7369 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4444,Z763,Z763⟩,⟨(R u85 Z1482 85),Z5872,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2348,(R Z6938 u104 104),Z2348,Z2348⟩,⟨Z3268,(R (R Z7543 u104 104) u118 118),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7835,(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R Z4807 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z6238,Z1643,Z1643⟩,⟨Z2594,(R Z7137 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z384,Z3810,Z384,Z384⟩,⟨Z1158,Z5103,Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R (R Z6626 u104 104) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2861 56),(R (R Z7248 u10 10) u74 74),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z674,Z4160,Z674,Z674⟩,⟨(R Z1357 u74 74),Z5445,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2255 108),(R Z6847 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7426 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z787,Z4536,Z787,Z787⟩,⟨Z1510,Z6010,Z1510,Z1510⟩,⟨Z2379,Z6977,Z2379,Z2379⟩,⟨Z3287,(R Z7649 u118 118),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1015 u52 52),(R Z4867 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1726,Z6366,Z1726,Z1726⟩,⟨(R u116 Z2687 116),(R Z7172 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1189 85),Z5137,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),(R Z6728 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,Z4252,Z711,Z711⟩,⟨(R u91 Z1391 91),Z5507,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),(R Z6875 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),(R (R Z7467 u104 104) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z815,Z4624,Z815,Z815⟩,⟨Z1535,(R Z6072 u104 104),Z1535,Z1535⟩,⟨Z2415,(R (R Z7013 u104 104) u118 118),Z2415,Z2415⟩,⟨Z3376,(R Z7679 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z191,Z3713,Z191,Z191⟩,⟨Z1036,(R Z4892 u8 8),Z1036,Z1036⟩,⟨Z1791,Z6471,Z1791,Z1791⟩,⟨(R u101 Z2738 101),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z582,(R Z3976 u8 8),Z582,Z582⟩,⟨Z1232,Z5176,Z1232,Z1232⟩,⟨(R u121 Z2106 121),(R (R Z6759 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R Z7312 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z734,Z4336,Z734,Z734⟩,⟨(R u91 Z1424 91),Z5742,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),(R (R Z6906 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3210 u118 118) u128 128),Z7512,(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z840 1),Z4732,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,(R Z6166 u128 128),Z1551,Z1551⟩,⟨Z2449,(R (R Z7044 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R Z7766 u118 118),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4756 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1564 27),(R (R Z6176 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2462 108),(R (R Z7051 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3721,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5041,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1817,Z6534,Z1817,Z1817⟩,⟨(R u56 Z2754 56),(R (R Z7203 u10 10) u74 74),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z596,(R Z4004 u8 8),Z596,Z596⟩,⟨Z1244,Z5185,Z1244,Z1244⟩,⟨(R Z2138 u44 44),(R Z6771 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2952 57),Z7338,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,Z4380,Z747,Z747⟩,⟨(R u91 Z1429 91),Z5767,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3251,Z7525,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R Z7803 u104 104),Z35⟩,⟨Z929,(R Z4782 u8 8),Z929,Z929⟩,⟨Z1606,(R (R Z6212 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2561,Z7108,Z2561,Z2561⟩⟩,⟨⟨(R Z324 u8 8),Z3763,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1123 85),Z5085,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),(R Z6598 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2816 56),(R (R (R Z7235 u10 10) u74 74) u118 118),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,⟨Z1307,Z5318,Z1307,Z1307⟩,⟨(R u108 Z2198 108),(R Z6826 u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7376 u104 104) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4472,Z770,Z770⟩,⟨(R u85 Z1493 85),Z5966,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2355 u38 38),Z6950,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u56 Z3273 56),(R Z7556 u128 128),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R Z7846 u118 118),(R u1 Z99 1)⟩,⟨Z985,(R Z4841 u8 8),Z985,Z985⟩,⟨(R Z1655 u128 128),Z6270,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2626 116),(R Z7147 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z393,Z3828,Z393,Z393⟩,⟨(R u85 Z1176 85),Z5109,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z1957 u104 104) u118 118),(R Z6664 u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 Z2869 56),(R (R Z7255 u10 10) u74 74),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z685,Z4180,Z685,Z685⟩,⟨(R u91 Z1378 91),Z5472,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),Z6854,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3106 57),(R Z7433 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4564,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,Z6024,Z1520,Z1520⟩,⟨Z2386,Z6992,Z2386,Z2386⟩,⟨Z3327,(R Z7657 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1022 116),(R Z4876 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1755,Z6378,Z1755,Z1755⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7178 u10 10) u74 74),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1201,Z5156,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6743,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7282 u10 10) u74 74) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4280,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1396 27),Z5570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R (R Z6884 u10 10) u74 74),Z2276,Z2276⟩,⟨Z3174,(R Z7482 u128 128),Z3174,Z3174⟩⟩,⟨⟨Z821,Z4664,Z821,Z821⟩,⟨Z1540,(R Z6091 u118 118),Z1540,Z1540⟩,⟨Z2431,(R Z7028 u118 118),Z2431,Z2431⟩,⟨Z3385,Z7691,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7771 u104 104),(R u1 Z18 1)⟩,⟨Z890,(R Z4761 u8 8),Z890,Z890⟩,⟨(R u27 Z1571 27),(R (R Z6188 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7068,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3743,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1107,Z5065,Z1107,Z1107⟩,⟨Z1825,(R Z6560 u118 118),Z1825,Z1825⟩,⟨(R u56 Z2764 56),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4016 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1251 u120 120),Z5193,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2145 108),Z6779,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2956 57),Z7357,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z754,Z4400,Z754,Z754⟩,⟨(R Z1468 u21 21),Z5782,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2333,Z6918,Z2333,Z2333⟩,⟨(R Z3259 u128 128),(R Z7531 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R (R Z7809 u104 104) u118 118),(R u1 Z41 1)⟩,⟨Z933,(R Z4792 u8 8),Z933,Z933⟩,⟨Z1622,(R (R (R Z6223 u10 10) u74 74) u118 118),Z1622,Z1622⟩,⟨(R u116 Z2571 116),(R Z7115 u118 118),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3782,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1129 85),Z5093,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1891 101),(R Z6611 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R (R Z7239 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1330 u10 10),Z5366,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2207,Z6833,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7391 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z774,Z4508,Z774,Z774⟩,⟨Z1502,Z5990,Z1502,Z1502⟩,⟨Z2370,(R Z6956 u118 118),Z2370,Z2370⟩,⟨Z3277,(R (R Z7565 u118 118) u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R Z4847 u8 8),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6288,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,(R Z7160 u118 118),Z2646,Z2646⟩⟩,⟨⟨(R Z403 u104 104),Z3839,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨(R u37 Z1962 37),(R Z6688 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2879 56),(R (R Z7260 u10 10) u74 74),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z694 u10 10),Z4212,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1383 91),Z5480,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),(R (R Z6860 u104 104) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),(R Z7453 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4584,Z806,Z806⟩,⟨Z1528,(R (R Z6034 u10 10) u74 74),Z1528,Z1528⟩,⟨Z2395,(R Z7000 u128 128),Z2395,Z2395⟩,⟨Z3351,(R Z7662 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z178,Z3689,Z178,Z178⟩,⟨(R u116 Z1028 116),(R Z4882 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1762,(R Z6397 u128 128),Z1762,Z1762⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R (R Z7185 u10 10) u74 74) u118 118),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1210 56),Z5163,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2067 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),(R (R (R Z7290 u10 10) u74 74) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4308,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1400 27),Z5671,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R Z6898 u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3181,Z7501,Z3181,Z3181⟩⟩,⟨⟨Z825,Z4688,Z825,Z825⟩,⟨Z1544,Z6096,Z1544,Z1544⟩,⟨Z2435,(R (R Z7035 u118 118) u128 128),Z2435,Z2435⟩,⟨Z3432,(R Z7738 u118 118),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,Z7782,(R u65 Z23 65)⟩,⟨Z898,(R Z4766 u8 8),Z898,Z898⟩,⟨(R u91 Z1585 91),(R (R Z6198 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R Z7081 u128 128),Z2537,Z2537⟩⟩,⟨⟨(R Z295 u69 69),Z3750,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1111,Z5071,Z1111,Z1111⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6570 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2778 u38 38),(R (R Z7213 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z618,(R Z4032 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5219,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z6801,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R Z7362 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z759,Z4428,Z759,Z759⟩,⟨(R u85 Z1475 85),Z5845,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2341,(R Z6931 u128 128),Z2341,Z2341⟩,⟨Z3265,(R Z7538 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R (R (R Z7816 u104 104) u118 118) u128 128),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),(R Z4803 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,(R (R Z6228 u10 10) u74 74),Z1634,Z1634⟩,⟨(R u116 Z2583 116),(R Z7134 u118 118),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z380,Z3789,Z380,Z380⟩,⟨Z1138,Z5099,Z1138,Z1138⟩,⟨(R u101 Z1896 101),(R Z6623 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2856 u120 120),(R (R (R Z7245 u10 10) u74 74) u118 118),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1354 u74 74),Z5401,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2252 108),Z6843,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7399,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z781,Z4524,Z781,Z781⟩,⟨Z1507,(R Z5998 u104 104),Z1507,Z1507⟩,⟨Z2376,Z6973,Z2376,Z2376⟩,⟨(R u56 Z3282 56),(R Z7644 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1012 u52 52),(R Z4861 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6354,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2681 116),(R Z7166 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3859,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1186 85),Z5132,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),(R Z6711 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z705,Z4228,Z705,Z705⟩,⟨(R u91 Z1388 91),Z5493,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),(R Z6871 u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3142 121),(R Z7463 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z812,Z4612,Z812,Z812⟩,⟨Z1532,Z6066,Z1532,Z1532⟩,⟨Z2406,(R Z7008 u128 128),Z2406,Z2406⟩,⟨Z3372,Z7673,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z188,Z3708,Z188,Z188⟩,⟨(R u116 Z1033 116),(R Z4887 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,(R Z6462 u104 104),Z1786,Z1786⟩,⟨(R u37 Z2708 37),(R (R Z7191 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,⟨(R u56 Z1219 56),Z5171,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2093 121),(R (R Z6755 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z7304 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,Z4327,Z729,Z729⟩,⟨(R u91 Z1421 91),Z5735,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),(R (R Z6902 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7506,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z829,Z4708,Z829,Z829⟩,⟨Z1548,(R Z6100 u128 128),Z1548,Z1548⟩,⟨Z2443,(R (R Z7039 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3441,(R (R Z7747 u104 104) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7790 u128 128),(R u65 Z31 65)⟩,⟨Z920,(R Z4772 u8 8),Z920,Z920⟩,⟨(R u91 Z1592 91),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,(R Z7087 u104 104),Z2551,Z2551⟩⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z1115,Z5076,Z1115,Z1115⟩,⟨(R u108 Z1859 108),Z6582,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2810 56),(R (R Z7229 u10 10) u74 74),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z640,Z4052,Z640,Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5301,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,Z6819,Z2188,Z2188⟩,⟨(R u121 Z2980 121),(R Z7371 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,Z4448,Z764,Z764⟩,⟨Z1483,(R Z5951 u128 128),Z1483,Z1483⟩,⟨(R Z2350 u38 38),(R Z6943 u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u56 Z3269 56),(R Z7544 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7836 u128 128),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),(R Z4810 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z6248,Z1644,Z1644⟩,⟨(R Z2616 u52 52),Z7140,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z385,Z3811,Z385,Z385⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6627 u104 104) u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2862 56),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨(R u27 Z1363 27),Z5451,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),(R Z6848 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7428,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z789,Z4544,Z789,Z789⟩,⟨Z1511,Z6012,Z1511,Z1511⟩,⟨Z2380,(R Z6979 u118 118),Z2380,Z2380⟩,⟨Z3317,Z7650,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R Z4869 u8 8),Z1016,Z1016⟩,⟨(R Z1733 u38 38),(R Z6369 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2688 116),(R (R Z7173 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3863,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1190 85),Z5138,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),(R Z6730 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,Z4256,Z712,Z712⟩,⟨(R u91 Z1392 91),Z5508,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2272 108),(R Z6877 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,Z7474,Z3155,Z3155⟩⟩,⟨⟨Z817,Z4644,Z817,Z817⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨Z2418,(R (R Z7015 u104 104) u128 128),Z2418,Z2418⟩,⟨Z3378,Z7680,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z192,Z3715,Z192,Z192⟩,⟨(R u85 Z1073 85),(R Z4901 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1812,Z6472,Z1812,Z1812⟩,⟨(R u101 Z2740 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z3980 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1233,Z5177,Z1233,Z1233⟩,⟨Z2112,(R (R (R Z6761 u10 10) u74 74) u118 118),Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R Z7317 u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z738,Z4344,Z738,Z738⟩,⟨(R u91 Z1425 91),Z5750,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),(R (R Z6907 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),(R Z4751 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R Z6168 u128 128),Z1552,Z1552⟩,⟨Z2450,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2450,Z2450⟩,⟨Z3458,(R Z7758 u128 128),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31814 ok31814)
