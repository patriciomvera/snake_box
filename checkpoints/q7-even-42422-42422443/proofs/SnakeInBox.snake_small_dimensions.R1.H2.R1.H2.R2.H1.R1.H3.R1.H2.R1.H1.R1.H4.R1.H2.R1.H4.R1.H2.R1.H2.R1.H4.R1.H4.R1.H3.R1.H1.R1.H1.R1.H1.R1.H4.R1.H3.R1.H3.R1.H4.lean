import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s16909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792710505600253964) (lf 57349) (lf 57349)) (lf 10994736874783047434250) (lf 2007269) (lf 864776894858919964)) (node (node (lf 94567664820356) (lf 87967239028768) (lf 94567664820356) (lf 94567664820356)) (lf 1515687) (lf 16980549813) (lf 8264925054926368129048)) (node (node (lf 50031738724379) (lf 120953661784134) (lf 50031738724379) (lf 50031738724379)) (lf 70922862469153) (lf 141303956119745) (lf 9371954898024021098554)) (node (lf 10671579287) (lf 6241869907) (lf 3277117) (lf 129750358917200))) (node (node (node (lf 1335443) (lf 693635711844433940) (lf 1335443) (lf 1335443)) (lf 1062952877965025420) (lf 62129722712165) (lf 1080947483117223960)) (node (node (lf 97317584773257) (lf 990882084149575716) (lf 97317584773257) (lf 97317584773257)) (lf 12416524441) (lf 16980598971) (lf 9371981900930087698456)) (node (lf 15944730714125) (lf 9445602264933595480224) (lf 3195149) (lf 9298239994716249522262)) (node (lf 8265006124671624773776) (lf 138553499295900) (lf 3293521) (lf 666607519023661064))) (node (node (node (lf 1220741) (lf 81371243085844) (lf 1220741) (lf 1220741)) (lf 1369155863667154984) (lf 69826438324271) (lf 864790094165835828)) (node (node (lf 117110136316053) (lf 6308888618) (lf 117110136316053) (lf 117110136316053)) (lf 68723839311931) (lf 141304224653501) (lf 8265096193911231774748)) (node (lf 85837127663781805736280084) (lf 876611) (lf 3326235) (lf 98415418146824)) (node (lf 125905692565667) (lf 53332690051105) (lf 3195245) (lf 738665113061720072))) (node (node (node (lf 684626317392527492) (lf 990876586591518746) (lf 684626317392527492) (lf 684626317392527492)) (lf 1466531) (lf 16175177905) (lf 1144037460319125600)) (node (node (lf 2214797333) (lf 1153018270220681264) (lf 2214797333) (lf 2214797333)) (lf 9298010295745849426076) (lf 70927023841345) (lf 1080987067414872160)) (node (lf 121508719763613) (lf 1098999269653364884) (lf 3260715) (lf 98418102501424)) (node (lf 31338833158153) (lf 17181712604) (lf 3187075) (lf 990866690986868744)))) (node (node (node (node (lf 155655) (lf 76971183226892) (lf 155655) (lf 155655)) (lf 97318390243469) (lf 16711999717) (lf 1008901980485607470)) (node (node (lf 11745353873) (lf 87967239110688) (lf 11745353873) (lf 11745353873)) (lf 9076653869361316282518) (lf 1040503) (lf 7896071238244798824472)) (node (node (lf 85232590957989897477251082) (lf 1062970465587003472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 96718788228421268019740704) (lf 3162371) (lf 9298167925027583557696)) (node (lf 10625756950164884652056) (lf 1810525) (lf 3522881) (lf 5460866824533992112136))) (node (node (node (lf 2483101701) (lf 738671707447132180) (lf 2483101701) (lf 2483101701)) (lf 61026184060971) (lf 1639371844329750628) (lf 963856091828633628)) (node (node (lf 1812111379) (lf 90166262366244) (lf 1812111379) (lf 1812111379)) (lf 33539064422427) (lf 70926889492573) (lf 7084306414808068325404)) (node (lf 51129237069837) (lf 811075) (lf 3326221) (lf 9298240000213807661152)) (node (lf 2886000675) (lf 53332690001951) (lf 3244381) (lf 720650709988802568))) (node (node (node (lf 1122439) (lf 738675005982015514) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 1974385) (lf 1135009370343440442)) (node (node (lf 7822230220957683957892) (lf 846773491667009584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11658630518499585720348) (lf 139104127525053) (lf 9371954881531346681884)) (node (lf 121506840682651) (lf 14430150867) (lf 3293473) (lf 135799081926668)) (node (lf 8412490009117514285188) (lf 70925010329681) (lf 3342701) (lf 792708305905909768))) (node (node (node (lf 756688309946753156) (lf 1153006175592775706) (lf 756688309946753156) (lf 756688309946753156)) (lf 93091568025198314593337380) (lf 958563) (lf 6420169582758764707864)) (node (node (lf 88520954929289) (lf 990895278289190972) (lf 88520954929289) (lf 88520954929289)) (lf 8523358271) (lf 70927023743073) (lf 1144046258291196016)) (node (lf 121508719730829) (lf 16510541974) (lf 3211569) (lf 5369282611)) (node (lf 97318121824393) (lf 6913040483) (lf 3416479) (lf 1152996279988125704)))) (node (node (node (node (lf 548883) (lf 76973196492812) (lf 548883) (lf 548883)) (lf 130304007577741) (lf 1117024664420122792) (lf 756688309945958424)) (node (node (lf 9731940489) (lf 990879885260718112) (lf 9731940489) (lf 9731940489)) (lf 8120639529) (lf 2023655) (lf 8855401009271242670104)) (node (node (lf 102265185861787) (lf 7382745168) (lf 102265185861787) (lf 102265185861787)) (lf 106115557171361) (lf 3293443) (lf 9372026958916594040896)) (node (lf 106113677910169) (lf 12839492374438441861148) (lf 3490121) (lf 630578719991365640))) (node (node (node (lf 9463472261) (lf 792714902975676436) (lf 9463472261) (lf 9463472261)) (lf 104465417232550) (lf 132507057823917) (lf 1008893187614048286)) (node (node (lf 10403111059) (lf 96761721258026) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 68726792364093) (lf 1008900885000749084)) (node (lf 51129505521685) (lf 15302557828) (lf 3277077) (lf 9298276037806919712880)) (node (lf 1351717) (lf 69825364418591) (lf 3162463) (lf 720650712538939400))) (node (node (node (lf 1368199) (lf 84667764391962) (lf 1368199) (lf 1368199)) (lf 106114751766673) (lf 70926084202577) (lf 1117009265485086804)) (node (node (lf 10268893319) (lf 96763332050992) (lf 10268893319) (lf 10268893319)) (lf 103916399599773) (lf 115457138711704186634616894) (lf 864790096044884020)) (node (lf 103914386186381) (lf 7852499029) (lf 3260709) (lf 84667764465690)) (node (lf 3154452519) (lf 6510321697) (lf 3342703) (lf 846751502105542664))) (node (node (node (lf 1155085) (lf 87965628186656) (lf 1155085) (lf 1155085)) (lf 9002857885867424759972) (lf 9224480056518695862450) (lf 8486204919017992585240)) (node (node (lf 101715631349897) (lf 1153024867290447932) (lf 101715631349897) (lf 101715631349897)) (lf 12819325087) (lf 70926889590849) (lf 8265006135112823734324)) (node (lf 8117414157133615890572) (lf 991319) (lf 3391797) (lf 129754385449030)) (node (lf 12416524453) (lf 64328745918501) (lf 123154966773771) (lf 720652910891106316)))) (node (node (node (node (lf 1204357) (lf 1062926485121794060) (lf 1204357) (lf 1204357)) (lf 130304812884109) (lf 8255283307) (lf 954846693550620696)) (node (node (lf 11879456905) (lf 792723699068698660) (lf 11879456905) (lf 11879456905)) (lf 16711622837) (lf 2056315) (lf 9150593950447406153752)) (node (node (lf 18143888236565) (lf 140746079191120) (lf 18143888236565) (lf 18143888236565)) (lf 141300197695649) (lf 3383707) (lf 8855446079352376918102)) (node (lf 123708011454617) (lf 123709890928797) (lf 3293515) (lf 6051198663690790535176))) (node (node (node (lf 10000375941) (lf 1062930883168223252) (lf 10000375941) (lf 10000375941)) (lf 62126769446959) (lf 138554371768492) (lf 123156846215264)) (node (node (lf 83418980840616371656237074) (lf 103359462211626) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 855787295844221082) (lf 139105067180253) (lf 9371756723147742019612)) (node (lf 33537050976269) (lf 581641) (lf 3195163) (lf 74771488727048)) (node (lf 10773348921001831055364) (lf 1843297) (lf 3514795) (lf 738665108498317320))) (node (node (node (lf 92919001325703) (lf 846761397039104026) (lf 92919001325703) (lf 92919001325703)) (lf 434227) (lf 70926084186161) (lf 1026943870007279712)) (node (node (lf 14429642887) (lf 990888681219424304) (lf 14429642887) (lf 14429642887)) (lf 139101174472877) (lf 140204511772862) (lf 1080980470345105492)) (node (lf 103914654638229) (lf 14295916693) (lf 3408169) (lf 87966299349024)) (node (lf 1384489) (lf 6510223393) (lf 3252619) (lf 74773099495432))) (node (node (node (lf 1206980094170578948) (lf 846764695573987360) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 516153) (lf 8389566517) (lf 810742501127651352)) (node (node (lf 828746454143238280) (lf 7382630470) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738356162593) (lf 70926621089857) (lf 9371954894725486215220)) (node (lf 10805829787) (lf 991329) (lf 3359035) (lf 12013256784)) (node (lf 11879653513) (lf 1876195) (lf 1008889885857349643) (lf 738667310071709708))))) (node (node (node (node (node (lf 155653) (lf 846753700457709580) (lf 155653) (lf 155653)) (lf 10994736881380318601226) (lf 1876133) (lf 1008892084880957468)) (node (node (lf 94568470151309) (lf 1062937480237989920) (lf 94568470151309) (lf 94568470151309)) (lf 1515671) (lf 16443547829) (lf 8264952076524132401176)) (node (node (lf 50031738707987) (lf 129749620604998) (lf 50031738707987) (lf 50031738707987)) (lf 96718788228421268288241712) (lf 141303419248833) (lf 8265105220901695832128)) (node (lf 1318945) (lf 8255152219) (lf 3350935) (lf 135805524607056))) (node (node (node (lf 89070240841860) (lf 720657308937617428) (lf 89070240841860) (lf 89070240841860)) (lf 8707709976289488437388) (lf 68727060930667) (lf 1116976280136253464)) (node (node (lf 792721505079361672) (lf 90166262284324) (lf 792721505079361672) (lf 792721505079361672)) (lf 16711622825) (lf 17114816699) (lf 9298239960631389061144)) (node (lf 33537051025429) (lf 9445602263833815416992) (lf 3244301) (lf 9372026971011221946454)) (node (lf 8265006124671490523280) (lf 138553297895580) (lf 3342673) (lf 693629114103578632))) (node (node (node (lf 1351813) (lf 1153002877057892372) (lf 1351813) (lf 1351813)) (lf 106114751783085) (lf 69826438291503) (lf 1135006071808557108)) (node (node (lf 6641530511650192507012) (lf 129749620490282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860085) (lf 141304224522429) (lf 8265105201110486532124)) (node (lf 88521223397525) (lf 876635) (lf 3490077) (lf 135798813491208)) (node (lf 95119098552453) (lf 6510338129) (lf 3244397) (lf 9445471630853560107016))) (node (node (node (lf 756683911430455428) (lf 84668704227354) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466515) (lf 141303419347121) (lf 1117024658647875696)) (node (node (lf 1677893641) (lf 103359462293564) (lf 1677893641) (lf 1677893641)) (lf 9298023808193998979228) (lf 70927023808625) (lf 1117015864433901664)) (node (lf 103914386137229) (lf 6376054855) (lf 3309867) (lf 135801497845808)) (node (lf 10920724719606218145828) (lf 15101296800) (lf 3219847) (lf 74773099577352)))) (node (node (node (node (lf 286727) (lf 990868890010042380) (lf 286727) (lf 286727)) (lf 130304007577765) (lf 16175112361) (lf 1080969471201927232)) (node (node (lf 1302673) (lf 1062937480238071840) (lf 1302673) (lf 1302673)) (lf 4362543157) (lf 974951) (lf 8265006119719660945432)) (node (node (lf 85232590957988797898440714) (lf 120953661784144) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 96718788228420168508112928) (lf 3195139) (lf 9371954901322555981888)) (node (lf 10625756967207516225564) (lf 68725718605853) (lf 3547567) (lf 5903588682303826657288))) (node (node (node (lf 1409392645) (lf 738671708118220820) (lf 1409392645) (lf 1409392645)) (lf 61027123585067) (lf 1639378441600868458) (lf 1008892088102420508)) (node (node (lf 5570207763) (lf 1062939679261327396) (lf 5570207763) (lf 5570207763)) (lf 67624059232299) (lf 70926889492541) (lf 8264898035527627112476)) (node (lf 51131384569883) (lf 1867988) (lf 3178773) (lf 9372026976508780085344)) (node (lf 6644129827) (lf 69825498701855) (lf 3277149) (lf 6493974564656153624584))) (node (node (node (lf 10134560903) (lf 738675006653104154) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 70926084202605) (lf 1008911879311720512)) (node (node (lf 7822230220957885309060) (lf 846773492338098224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11658900736126696718364) (lf 9445872513900345000124) (lf 9372062967922403770396)) (node (lf 86322065875085) (lf 14430134419) (lf 3178789) (lf 135799618797588)) (node (lf 8412526037914533249156) (lf 53332689952801) (lf 3211631) (lf 792708306576998408))) (node (node (node (lf 106507) (lf 9445795899922336022554) (lf 106507) (lf 106507)) (lf 93091568025198314593337364) (lf 111830139851395718072385586) (lf 6641530511643681980440)) (node (node (lf 88520954912905) (lf 103360401899580) (lf 88520954912905) (lf 88520954912905)) (lf 12953575599) (lf 70927023743041) (lf 1144050656337707128)) (node (lf 8117288054694580748428) (lf 712789) (lf 3244337) (lf 12013142086)) (node (lf 11879653543) (lf 15369789603) (lf 3539325) (lf 990866692194926600)))) (node (node (node (node (lf 548899) (lf 1152998479011299340) (lf 548899) (lf 548899)) (lf 103915460010125) (lf 136354878750888) (lf 94568201715736)) (node (node (lf 10805715085) (lf 990879886334459936) (lf 10805715085) (lf 10805715085)) (lf 12953526453) (lf 2023639) (lf 9150548914451132366872)) (node (node (lf 102265051635858) (lf 140746079060048) (lf 102265051635858) (lf 102265051635858)) (lf 106115557105825) (lf 3318163) (lf 9298276011418640646208)) (node (lf 106113677893785) (lf 12839492372788973043740) (lf 3162443) (lf 630578722004631560))) (node (node (node (lf 10000343173) (lf 792714903646765076) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 138554573168868) (lf 1080950781652107294)) (node (node (lf 1220629) (lf 96762392346666) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 114852675792889672658419772) (lf 7084333436405832597532)) (node (lf 33537319477261) (lf 15302557828) (lf 3293461) (lf 9372063014101892137072)) (node (lf 55528894308389) (lf 12913288357932669026390) (lf 3211615) (lf 8117288043145546956808))) (node (node (node (lf 1122313) (lf 792718201510559770) (lf 1122313) (lf 1122313)) (lf 8855301943827497320592) (lf 70926084202545) (lf 1008923973939626070)) (node (node (lf 14429659287) (lf 1062946276331012144) (lf 14429659287) (lf 14429659287)) (lf 139100906021037) (lf 140754603163894) (lf 963869287847215156)) (node (lf 121506572230797) (lf 6241820693) (lf 3309861) (lf 98416626106394)) (node (lf 6912548903) (lf 53332555735073) (lf 3359091) (lf 846751504118808584))) (node (node (node (lf 1206980094170578948) (lf 87966299275296) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 9002857885867424759956) (lf 8389599349) (lf 8855139800492854706200)) (node (node (lf 6789122479188201341064) (lf 120952453726278) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114325179) (lf 70926889525345) (lf 8855401024664405458996)) (node (lf 1302559) (lf 712729) (lf 3522869) (lf 120958292295760)) (node (lf 11342749833) (lf 1603340847750594596) (lf 123154966773827) (lf 720652911562194956)))) (node (node (node (node (lf 1335429) (lf 76973196574732) (lf 1335429) (lf 1335429)) (lf 846773498580074636) (lf 7315742763) (lf 963853892805378072)) (node (node (lf 11879587985) (lf 792723699739787300) (lf 11879587985) (lf 11879587985)) (lf 12953526441) (lf 8523849851) (lf 9298167903037351002136)) (node (node (lf 18143888236557) (lf 1153042459476607068) (lf 18143888236557) (lf 18143888236557)) (lf 141300197630113) (lf 3211529) (lf 9150593984532266614870)) (node (lf 123708011454609) (lf 139103322218653) (lf 3342667) (lf 666607516339306504))) (node (node (node (lf 11074117765) (lf 990873288056635412) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 1135039063399366828) (lf 131952939237488)) (node (node (lf 83418980840616371454885892) (lf 5369282602) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1126004373065261234) (lf 139105067180221) (lf 8264979100320919928860)) (node (lf 51129237020685) (lf 663561) (lf 3244315) (lf 98415418064904)) (node (lf 10773348927598900822020) (lf 6510338141) (lf 3391845) (lf 738665110377365512))) (node (node (node (lf 92919001325701) (lf 846761397710192666) (lf 92919001325701) (lf 92919001325701)) (lf 483379) (lf 62129722499121) (lf 1080987065535823968)) (node (node (lf 7895918115861830975622) (lf 96763332132912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996946589) (lf 2105473) (lf 1008923975818674262)) (node (lf 121506840682645) (lf 16443482325) (lf 3162411) (lf 87968916832288)) (node (lf 22542605918217) (lf 8657838113) (lf 3408249) (lf 1062924286098456584))) (node (node (node (lf 95118293082253) (lf 846764696245076000) (lf 95118293082253) (lf 95118293082253)) (lf 93696104730989123072213014) (lf 16980582645) (lf 1008900884732313624)) (node (node (lf 828750302635278472) (lf 140746078945350) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738221944865) (lf 70926620958785) (lf 9150666023434607001652)) (node (lf 105014166282395) (lf 794649) (lf 3440955) (lf 7986724944)) (node (lf 12416524425) (lf 15369789605) (lf 1080947480969371672) (lf 76970511908876))))) (node (node (node (node (node (lf 286725) (lf 846753701128798220) (lf 286725) (lf 286725)) (lf 10994736881380117200906) (lf 15906676901) (lf 1080949679992627228)) (node (node (lf 94568470126724) (lf 87968312770592) (lf 94568470126724) (lf 94568470126724)) (lf 1564823) (lf 16443416757) (lf 8486340027006813945880)) (node (node (lf 85231410240267290920763402) (lf 129749754937414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 96718788228421268288241696) (lf 9482770506747171700928) (lf 8855446067257749012544)) (node (lf 35736342749213) (lf 6241869851) (lf 3375425) (lf 12013387856))) (node (node (node (lf 872488965) (lf 720657309608706068) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 68727060930661) (lf 1134990678645768216)) (node (node (lf 1204243) (lf 1062939679261245476) (lf 1204243) (lf 1204243)) (lf 16711622809) (lf 2072701) (lf 9372026936926361485336)) (node (lf 51129237069845) (lf 581699) (lf 3260685) (lf 9371972933313251541088)) (node (lf 1335331) (lf 1135030266232471708) (lf 3178845) (lf 693629114774667272))) (node (node (node (lf 1105927) (lf 720660607472500762) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 13503521126143666995246) (lf 864793392700719162)) (node (node (lf 7822122132367603810436) (lf 7382630442) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860061) (lf 139104664527069) (lf 8855446047466539712540)) (node (lf 88521223397517) (lf 1486246157188874250) (lf 3211553) (lf 1062947927477813256)) (node (lf 125906229502117) (lf 8657838175) (lf 3260781) (lf 74771488653320))) (node (node (node (lf 756688309476966532) (lf 1062934181703188506) (lf 756688309476966532) (lf 756688309476966532)) (lf 1482805) (lf 17248952497) (lf 1144046256412147824)) (node (node (lf 2214797321) (lf 103360401817660) (lf 2214797321) (lf 2214797321)) (lf 4362592315) (lf 70927023808609) (lf 1144037462198173792)) (node (lf 121506572181645) (lf 16510542034) (lf 3326251) (lf 103366106153020)) (node (lf 10920724715757726105608) (lf 17181712544) (lf 3375485) (lf 1062924286098538504)))) (node (node (node (node (lf 155659) (lf 76972122750988) (lf 155659) (lf 155659)) (lf 103915728511117) (lf 16711983273) (lf 1144037459110920259)) (node (node (lf 1433745) (lf 87968312852512) (lf 1433745) (lf 1433745)) (lf 8120639541) (lf 2040055) (lf 8855301930079440338968)) (node (node (lf 837756402579759250) (lf 1153042459476590672) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691421857) (lf 3227907) (lf 9150666030031676768320)) (node (lf 10625756967207516209176) (lf 12839492374438441861204) (lf 3211591) (lf 630578717441228808))) (node (node (node (lf 2483134469) (lf 81368558419988) (lf 2483134469) (lf 2483134469)) (lf 11879702695) (lf 1639378441399517284) (lf 1080949682140479516)) (node (node (lf 10403094675) (lf 90167336108068) (lf 10403094675) (lf 10403094675)) (lf 67623924883483) (lf 70926889361469) (lf 8855193845887406506012)) (node (lf 18143888187405) (lf 1736836) (lf 3195157) (lf 9372063005305799114848)) (node (lf 15235063971) (lf 52232909938719) (lf 3293533) (lf 6936696422425988169736))) (node (node (node (lf 11208302727) (lf 8707601877799440515098) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 62129856946257) (lf 1135012668878323776)) (node (node (lf 10268893331) (lf 96762392526896) (lf 10268893331) (lf 10268893331)) (lf 103916399665325) (lf 2089087) (lf 9372026940224896368670)) (node (lf 103914386186389) (lf 1744981) (lf 3195173) (lf 98416626024474)) (node (lf 8412526040113556504708) (lf 6510321745) (lf 3285391) (lf 792708308590264328))) (node (node (node (lf 221195) (lf 738678304516898848) (lf 221195) (lf 221195)) (lf 103915996881045) (lf 2056437) (lf 7895909108658213191704)) (node (node (lf 101715631349909) (lf 1062952873400860732) (lf 101715631349909) (lf 101715631349909)) (lf 12953575583) (lf 70927023611969) (lf 9371954891426951331886)) (node (lf 8117414157133615939732) (lf 5839167513) (lf 3309873) (lf 7986610246)) (node (lf 11342766217) (lf 1876069) (lf 3359103) (lf 666609716033650700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 990868890010124300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304812884133) (lf 136355549839528) (lf 810731505474502680)) (node (node (lf 11879456909) (lf 90164651442212) (lf 11879456909) (lf 11879456909)) (lf 12416622761) (lf 13872528070710259515448) (lf 8486511163792654336024)) (node (node (lf 102265185853586) (lf 129749754937424) (lf 102265185853586) (lf 102265185853586)) (lf 141300197728417) (lf 3326211) (lf 9372062987713613070400)) (node (lf 123705863938201) (lf 12839492374438441811996) (lf 3195211) (lf 9445363544462503018504))) (node (node (node (lf 11074084997) (lf 846758099175309332) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 131957302001836) (lf 1144001176435408926)) (node (node (lf 83417800140907063963435012) (lf 990888681219162154) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138001528627387) (lf 114852675792889672658288700) (lf 8855220867485170778140)) (node (lf 51129505521677) (lf 12027736550504384708614) (lf 3326229) (lf 9372081028500401651824)) (node (lf 10773132748219717271556) (lf 12913153249393756520478) (lf 3318163) (lf 720650713478463496))) (node (node (node (lf 22541666164743) (lf 792718202181648410) (lf 22541666164743) (lf 22541666164743)) (lf 8855301943827497287824) (lf 62129856716849) (lf 1080981567977685078)) (node (node (lf 14429642899) (lf 96764405792816) (lf 14429642899) (lf 14429642899)) (lf 139101174472885) (lf 1153061709118619838) (lf 1008905284121002036)) (node (lf 121508719730843) (lf 14832804051) (lf 3326245) (lf 84670381948954)) (node (lf 15503532199) (lf 70925010313249) (lf 3391859) (lf 74772159971336))) (node (node (node (lf 147335430619140) (lf 792721500045443104) (lf 147335430619140) (lf 147335430619140)) (lf 9002839869819446395028) (lf 8121131061) (lf 7895918115857467949080)) (node (node (lf 720660063086346376) (lf 6308888646) (lf 720660063086346376) (lf 720660063086346376)) (lf 17114325167) (lf 70926889525313) (lf 8855446060660679245876)) (node (lf 52229017165851) (lf 991317) (lf 3359031) (lf 135804450734160)) (node (lf 101716705222793) (lf 1603345245797105700) (lf 131951059927051) (lf 720652913575460876)))) (node (node (node (node (lf 1204359) (lf 1152998479011381260) (lf 1204359) (lf 1204359)) (lf 1062952877965025444) (lf 7449960491) (lf 1008889889079164952)) (node (node (lf 88520417976457) (lf 846766895268331556) (lf 88520417976457) (lf 88520417976457)) (lf 12953526425) (lf 8389615675) (lf 9371954879332323426328)) (node (lf 33537319477275) (lf 7121298999747529801888) (lf 3227913) (lf 9298167937122211463254)) (node (lf 7084274890716363292816) (lf 139103053717661) (lf 3178833) (lf 666607517010395144))) (node (node (node (lf 1155205) (lf 81370169344020) (lf 1155205) (lf 1155205)) (lf 1369155862660497448) (lf 62129856897071) (lf 139649520631934)) (node (node (lf 83418980840616371656237060) (lf 120952453644330) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1548349) (lf 139105067049149) (lf 8265006121918684200988)) (node (lf 51131384569877) (lf 180325276237832) (lf 3277083) (lf 74774777217032)) (node (lf 10773348927599102173188) (lf 53332690051153) (lf 3408231) (lf 738665111048454152))) (node (node (node (lf 92919001391241) (lf 84667764621338) (lf 92919001391241) (lf 92919001391241)) (lf 1482931) (lf 70926083956785) (lf 1117015862554853472)) (node (node (lf 1253401) (lf 1062946276331094064) (lf 1253401) (lf 1253401)) (lf 139100905971869) (lf 70927023841401) (lf 1080981569856733270)) (node (lf 103914654638221) (lf 14832803989) (lf 3195179) (lf 135800424103968)) (node (lf 26940786663433) (lf 70925010214945) (lf 3449251) (lf 74774173237256))) (node (node (node (lf 774704907479523460) (lf 87966299504672) (lf 774704907479523460) (lf 774704907479523460)) (lf 1515699) (lf 16712114389) (lf 1080958478770372632)) (node (node (lf 828750302635262088) (lf 120952588042310) (lf 828750302635262088) (lf 828750302635262088)) (lf 70922862567473) (lf 70926084087873) (lf 8265006138411358617658)) (node (lf 10805829783) (lf 991257) (lf 3506491) (lf 16576659536)) (node (lf 6789194545579406164104) (lf 1941733) (lf 756690503801831452) (lf 76971182997516))))) (node (node (node (node (node (lf 548869) (lf 846753703142064140) (lf 548869) (lf 548869)) (lf 103915728511141) (lf 13208400238163494748198) (lf 123156845822019)) (node (node (lf 11745239175) (lf 990879885126402080) (lf 11745239175) (lf 11745239175)) (lf 1368215) (lf 991351) (lf 8855274908481676066840)) (node (node (lf 85232590831888008332066826) (lf 120952588042320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 96718788228421268288176160) (lf 9482770506747171569856) (lf 9150593972437638709312)) (node (lf 35736342749209) (lf 6376087579) (lf 3408193) (lf 16576790608))) (node (node (node (lf 1409359877) (lf 720657311621971988) (lf 1409359877) (lf 1409359877)) (lf 34637904994347) (lf 13429788193594314408036) (lf 864776900026302492)) (node (node (lf 1543675923) (lf 990882084149657636) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 68727732019293) (lf 6420223628153316507676)) (node (lf 33537051025421) (lf 680003) (lf 3293453) (lf 9150666047623862812768)) (node (lf 2885984291) (lf 69825498701911) (lf 3195229) (lf 6051252706886319079432))) (node (node (node (lf 4764803079) (lf 720660608143589402) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 13503584177088541573166) (lf 1080966174814896186)) (node (node (lf 7822230220957885309074) (lf 140746078945322) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 68723839311925) (lf 139104664395965) (lf 9150593952646429409308)) (node (lf 103914654638235) (lf 184725470445649) (lf 3277089) (lf 98415686582284)) (node (lf 8412526040113757855906) (lf 6510338081) (lf 3309933) (lf 74772159741960))) (node (node (node (lf 756688309946753158) (lf 84669777969178) (lf 756688309946753158) (lf 756688309946753158)) (lf 33538661720085) (lf 140753663525040) (lf 1144050654458658936)) (node (node (lf 88520954929301) (lf 1062952873400778812) (lf 88520954929301) (lf 88520954929301)) (lf 4362592303) (lf 70927023808577) (lf 1117024660526923888)) (node (lf 121508719730837) (lf 135254360342678) (lf 3178801) (lf 135802303152188)) (node (lf 10920724719606218145800) (lf 140752589652128) (lf 3391869) (lf 74774173319176)))) (node (node (node (node (lf 286739) (lf 1062926485121712140) (lf 286739) (lf 286739)) (lf 130304812916909) (lf 136355549855972) (lf 702645114417414168)) (node (node (lf 95668115996806) (lf 1153009474127659040) (lf 95668115996806) (lf 95668115996806)) (lf 4362543145) (lf 2089207) (lf 8265105198911463276568)) (node (node (lf 86871888846994) (lf 129749620605008) (lf 86871888846994) (lf 86871888846994)) (lf 106115691323553) (lf 3260675) (lf 9298239982621621616704)) (node (lf 123705863954589) (lf 12839366271999406669852) (lf 3408201) (lf 630578719320277000))) (node (node (node (lf 2483200005) (lf 81369229508628) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 1639378441600868452) (lf 963857191340261406)) (node (node (lf 14161191059) (lf 1153011673150914596) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665770) (lf 68727329366109) (lf 810742501396086812)) (node (lf 33537319477269) (lf 1867908) (lf 3227925) (lf 9372081019704308629600)) (node (lf 1017911383462019235) (lf 69825364451359) (lf 3342685) (lf 720650711867850760))) (node (node (node (lf 1237127) (lf 84667093303322) (lf 1237127) (lf 1237127)) (lf 132503030833321) (lf 62129856946225) (lf 1080980468466057300)) (node (node (lf 10671562903) (lf 990888681219342384) (lf 10671562903) (lf 10671562903)) (lf 139100906021045) (lf 70927023726687) (lf 9371954888128416448552)) (node (lf 121506572230805) (lf 6241820755) (lf 3227941) (lf 135800021368858)) (node (lf 8412526040113757855876) (lf 8657838173) (lf 3309935) (lf 846751501434454024))) (node (node (node (lf 352267) (lf 738678305187987488) (lf 352267) (lf 352267)) (lf 6936804533563976614036) (lf 2056403) (lf 8264843990133075312664)) (node (node (lf 101715094446217) (lf 103361475641404) (lf 101715094446217) (lf 101715094446217)) (lf 12819325103) (lf 70926889590897) (lf 8264979113515059462196)) (node (lf 8117414157133615939724) (lf 794711) (lf 3375413) (lf 16576544838)) (node (lf 11879653541) (lf 59930162520101) (lf 3383707) (lf 693631313797922828)))) (node (node (node (node (lf 1106053) (lf 76972122832908) (lf 1106053) (lf 1106053)) (lf 130303739076749) (lf 7449976939) (lf 864774701003046936)) (node (node (lf 10805715081) (lf 90165322530852) (lf 10805715081) (lf 10805715081)) (lf 12416622745) (lf 1153058410315284664) (lf 8855446045267516456984)) (node (node (lf 1286173) (lf 1153051255569743952) (lf 1286173) (lf 1286173)) (lf 106115288670369) (lf 3547567) (lf 9372081002112122585152)) (node (lf 123705863905425) (lf 139103322218709) (lf 3260747) (lf 5903624711100845686792))) (node (node (node (lf 1122437) (lf 81369229738004) (lf 1122437) (lf 1122437)) (lf 62125695688745) (lf 138554573168812) (lf 98967590404148)) (node (node (lf 83418980732527781374738436) (lf 103358791122986) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 138001394393243) (lf 141304224768221) (lf 8264952078723155656732)) (node (lf 51131384602653) (lf 663623) (lf 3162395) (lf 9372081032898448162936)) (node (lf 10773348927599102173218) (lf 12913288357932668993566) (lf 3342687) (lf 720650714552205320))) (node (node (node (lf 9740061028098481635332) (lf 8117360110635189665818) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8855301943827363070096) (lf 70926084186193) (lf 1144031962760986710)) (node (node (lf 14429708439) (lf 1153018270220599344) (lf 14429708439) (lf 14429708439)) (lf 106115557073053) (lf 140754603131070) (lf 1080969475228827712)) (node (lf 88521223348365) (lf 121510330785941) (lf 3375401) (lf 135800021450778)) (node (lf 11745419427) (lf 8657838161) (lf 3424627) (lf 990866690986786824))) (node (node (node (lf 147336437276682) (lf 792721500716531744) (lf 147336437276682) (lf 147336437276682)) (lf 9002857884217955877012) (lf 8389566565) (lf 8264852997332330070040)) (node (node (lf 828750302635278484) (lf 129749620490310) (lf 828750302635278484) (lf 828750302635278484)) (lf 1581121) (lf 70926621089889) (lf 9150593965840568942644)) (node (lf 52228882915351) (lf 696345) (lf 3408183) (lf 6308888627)) (node (lf 12416589993) (lf 1603345246266892324) (lf 131951059927107) (lf 738667309400621068)))) (node (node (node (node (lf 1335431) (lf 990868891218182156) (lf 1335431) (lf 1335431)) (lf 1062946280693858444) (lf 1941613) (lf 1026904287588679704)) (node (node (lf 97317584773261) (lf 90165322760228) (lf 97317584773261) (lf 97317584773261)) (lf 16711688377) (lf 17114833147) (lf 9298194924635115274264)) (node (lf 51129505521691) (lf 9445602264933595545776) (lf 3178765) (lf 9150666042126304673878)) (node (lf 8264866511433774596240) (lf 123160135106716) (lf 3211601) (lf 8117233999950018412552))) (node (node (node (lf 11074183301) (lf 1062930883168305172) (lf 11074183301) (lf 11074183301)) (lf 1369155863667154990) (lf 69826572574767) (lf 837768496401563700)) (node (node (lf 117108525703317) (lf 120952453726250) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026805) (lf 141304224653533) (lf 8855301932278463594524)) (node (lf 51131384569869) (lf 745539) (lf 3293467) (lf 135798813409288)) (node (lf 95119098552483) (lf 70925010329693) (lf 3178861) (lf 8117306057544056471560))) (node (node (node (lf 6198790635083801870468) (lf 990876586591436826) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532083) (lf 17248952557) (lf 1135030261064368224)) (node (node (lf 18143619751945) (lf 96764405874736) (lf 18143619751945) (lf 18143619751945)) (lf 9298023808194401697948) (lf 70927023841393) (lf 1144031964640034902)) (node (lf 121506840682637) (lf 16443416725) (lf 3244331) (lf 16576462890)) (node (lf 26940786647049) (lf 141302345474209) (lf 3506553) (lf 1152996279988043784))) (node (node (node (lf 85771571798148) (lf 990879885126320160) (lf 85771571798148) (lf 85771571798148)) (lf 1564857) (lf 16712114357) (lf 7895990173451506008088)) (node (node (lf 1269787) (lf 1062970465587003462) (lf 1269787) (lf 1269787)) (lf 70922862567457) (lf 141304224751809) (lf 8855446063959214129210)) (node (lf 12819112095) (lf 6376104027) (lf 3178813) (lf 129749620490291)) (node (lf 10994520702000933650442) (lf 15906676901) (lf 94568469520412) (lf 792710504929165324))))))
set_option maxRecDepth 524288 in
private def p16909 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8cc0ad88ed00d61d9c2c483df11e223ac18289750fa2025c024808f11de119c4718225082e133c19289d1088e172c2ca838710b6043c088834b09aa1c8a2c4c15b060a25d403a87d10056025c4d98834860b091c47688ef0a4e171c1c48183082e10ac21484770bba16d42b6823f047a111c174828f09c2126c18285890969177611488b883eb113c47741e983d207d414445d9935e238a0adc11711da056c41a802b00f2147c0a4885b00d623ac47788e3070e175e20b85bb864a143a268c17309160e1c475449580d6257a245c02b12a107fe03781fe840b01bc10244078916101a101c06f040512260378932890f121c24a433589121342134c325066904160368104821701b4085410980da0422083c06d020d096612c826883870b940e1407780d601da03cc06b00f116e60a189be8b07097c4c4446b8bba11aa28ac5830a2915962c185648aab160c2aa45418b06150229ac5830a6916562f185948a17178c285454d8bc615322c8c5b90b21150e2dc85428b6317a42f345998bd216ea286c5d90a19143e2f0850e8a13178428445978bc216c2235c5d708d50d162cb83448b2b16541a245938b320d12287c5930689005628780148a17142c00a45158a2a0052288c5110029143628680148a13142400a42b1891a0ac21a5c34b12b5136624784d889af123c26b427384ba09ca0d7c261035d07de24981f686cb124c1b2436789260d9a1b4c49306d1091e12388e292a301ac09080a912a124b601b892c92f7010c4bd49db81d600cc03049d7816e173e1a6832c862f258c41a424791961d9c3b281f9100a026c4d78049062e045c12388350242216c0bc810f011e0064058822f045a0a2407881f500bd0c5e47681f9100a1d9c3b285cf062e091e04d80eb136e07d40f4817d048e06722e7c8ed03f220140ad8317906a270c4eb430f813605e408781a1003a02c41878317011e08b414445b58b6a173a4ecc3f9080211c24ebc8b913ab01ac20d895e93a7133c22349d186c623aa123c17d01360c3c1238289009e023a2eac41b117114862f1852100e9057e04e815e8aef105c22341f9813e251a0afc15f00d300c403f406783f2005e033801700d109ee2588390839f03941e8818c838f09ec23585d50aed006e0e7801b038d273e00289cd8016015a4e5c967085927260fd8288938f144c29f45a784ce22b229cc5e30a71161e2c385a6938b15140c649c387da25824e0c5e30a4126fe0bc8948937b12c421549bb926e08fa4dcc29d133e03ea4dbc0490066017a4dac29d133e03ca4d9c0eb033d26c6339807b0cf926be19c87d0935b100c0e549ab86721f924d4c7a505521f1a4d3c3390fc126960ba89a3878e03940c449a1871e26042cf45c18b82178c2cf452d8bc614b24cfc285063926761ae89989337010c197499980820cca4cbc0e1016d14be2ec852e8577097c15d499586761f5a2e6c15f12ee024c2e64993812205924c8c04900620244031498f86761f620c5c2fb031526361ae83a4931716fc215498989420aea4c3c3c701ca06324c2c14500fd260e14e831c877f0efc1c845cd810600ec10e45818b9a1602294c5830a51151e2e685468acf15a411f455b8ab617842b349818bc6169a4bfc137072125f601e897b88060cba4bcc33b0fb525de049815f00fd25d601280748a7b173429e4973806e01924b8c91b00e925be1f6896d869a0cc24b5c4b1027e10ac48e807692d310ac4b3c5c70b59259613182610045246e48e842a91230f341ec88908adb16d42b6490d92ca24341e183cd123524364b2890d0776244a4b2c3c507ae0f3c483496380820d74196407380d600ac096807282fb05f40bf828892c300dc197495f805601e448e84288b8f16d42e3495d80860cc24adc0d506cd135624782f309a9256605680228573097c15c495786b211c24aac3fd0865254e294841b0b06166e2cd83448b4714a42c185a285730bc415c4497891a125a498c02b00e914762ec851c8bdf178c2e04571891a24c2135c57104d50ac6152893084b7096c15845ed8bde17b24a8c073020e14dc28f458b87da0cba2c4c5890b1617aa2bcc5ef0af115ce22e845908a6245228bc3fd065d134e28b857284d70964135449f891e127c269427784ba09da2e9c5210b0f178c2a245198a32174c23545718b0e17a42b844d5894613522bac5190aea09ea4a7c48304e909c612e827084eb097413a42af84b60aba493c41b085514c606680f886c31734298426f84ba09ba191c25f05710c26173830904f6249c2c240fd88da11bc1b040f581fa0a0c07a4321864609fc1904923868a01e44918592929b1c2c39584f90e591cc6386873109c21cca4a5c15b06ba0e7a4a4c0ad021d251e0af8945807a01fa4a1c157127d250605f893f807201fa0b2c03902ca01fa49ec03d065d24ee01e80809273082404049378a42178c2b4420180de080249ac5e10ab516ae29285638b9a16aa289c5130ac5154e2da85528abb178c2ae454f805a153c03ac06b00e924ce20e8229040124c623d8496925f007c00d892d83f2018a2eac5e90ba924ae22784289253106c21449278bde15d2492c55b1247178428f492183e6018a48fc0e9051114de2f08536923b171c2da85268a9f06e4181c5230bb2153a0fbc0d306cd07ae0fb81eb0511070e14582bf060506fe0df81c30045) (q (ReplayFast.packedGroup 6 0x4d450ac391131b26342d74a03942a01e235ec09112751aee202801a8983130421d45c9942a01da155c5c9005a280a0e3c2ab038d1abe13386ae8d6f1aec35e82bf0d6d288e01e83328e370f6c0c6469984ce19aa349c251064117ae01081ca88eb00dc19943a586e2194a1bcc16901090dce054802b06f2042a068c0c106e5033606880cd00450dee0b084c30749035606a802286f314f4292807886e7121413a436f86de0dcc34783790d250dce1be837b0e350dbe1b7837106e61a62184c23503a20c220f8c47503e1134e26985ea8bcb15e42f24a21807e030a50fc353142d287620b850e9437116c1a34a19889e10aa50bc13b0bc228562d5838e94270dfc2ca485b80de216a508c11b00ed283e0b4820d0105246e48d807884a70c4c1294a0d8292043a500c35312a1275e2d1834683cb106c10241d383a607924d6c22904050efe1bf83be931700b403a4957841202124a0c2a7040524e6287898a925f00ec49c430f82920c3a491c149073d15662cc8558923b029408748f186be255a476c461007a08441fe88ec91df009409a807891db0214199839d087504062ae89c100d6106c2ca807700ea040400282048823123420848eb87fa2672285c1a70a1523a607180b68aab15542e441b9834e06e2471c5a300f118a648e8074808b011408b8629007a0214471897b127a0ff410e48e38c52011408b892e919702444a245d99366042a022c629008a00e42ec804901220cb44a080609173171c2c9489d8836143a43dc5191401216e20d8594906b106c10042f182260bc4087428d801e080203fc15300fd07c6146848681e702a40834045906a03cc47485d906a623ac314803d127a0fb44718325008a21ec1e0837f11de07c44658a0f1256259c48f47d1842202020f8c629012a020410888ed1172105c03788f081e718a4491885b02a625140488a0d119618a4491885b02a6251401e88e3106a011443d87d1004e037c023808b011a043c01080a5016203cc44e81df00ae146c29689d681e723bc022887b106a1f4406f88cb0c5200f445c82290cd203cc14b81f113592836314892310b628260a9892f812a2512491c629007a20d4022887b01520384196834d124614ac05b8a09005e2272491c04510f614dc08388ea802b14f400a4805889e1252314c805141a06c42ec804510f618a408b811b026a04b442d88e9106a02b4077c03306ba267406280c9090603bc138462991de23ac4718325100a283431488e906fe248a314c8eb125e238c508885b029e25240c0808b06d20d8c3144a1191de23ac1928805141a0e1c491c8b9005a01ac20e892281af035c1b4492b882e24aa497c92f106927260f689c8925f1764022887b01c224bc507c9df11d924be2ec803711de2014506802d0092105c03c85230a5e258419683ed069a125405b844f014a232c0118099125d1d9e1c28107078214dc3b34273852e09ca29ac5350b5d2836504889c9417100c4ae491f8782247a504c7650bb1281e00480b6940b053c056811288df11bc15d4a038a5201d2500c5e50965041e0ba8387020d15d620e8200803f007c0e541e78aea155c0f3499786a6265a4ffc0f50c1d27f605480b693f7029408a42f185e2160a4fcc405133927de018809d00fd1446289851093eb085c01d808493e702dc03c89f186c214924f7c4bf0ae1279e23f89e680cf028403349ed80d610744ba85290b3527ae20e859493d316542d949e78532125a065c0210391031e0658019018d2796094834d12a1278e01681a700f227864928488808b176402289df87fa25824eec0f1002d276e1fe893c93a30a542428272937f027c4dbc2111275128e021840506650bce17984a309b126be02189ae86cf0d241b349b38a7a0d124d7c405065d247e1bf838e81e303c448f495186fe25424c6c52900f1262628f807882b711841fe8434808b056c4028093128a0114475817910b60e1c0ad880502e623b44c4885b00da14f445c841b068a0c944714989822e05140ab885b106a02a4083495f92fa08724adc1a7040125461dd838e8a2b106c0d385150b3501160ad88050126251447788ed12b6113c465815b100a024c4a888e9082e05140ab885b106a01b41c280a90089256e0ad8805012625140ad880511da254447488ef028a216c0368385082e238c192850f0b7e10a41f6893c808b00f447183251272227445c802f034e166c2b2851504020114112808e92a3056c40289338126251a2f4c5e9040123c628787678b4a0e3a3b2c40312c117a62b2859a8bc704a403b415b82b623a42f185e112ea20d43e8817d809205f22f1c8ed02b623a4477851f00d6105c2f145e7870211aa2f1c8eb11c616ee1bf85ba8bc304ec2eec02b00f1175621581e986860e42074c0e903d116261a9838e89a307a400b43178a6e0e1418b8106891714dc1c2810b062f00442874305870a091e054810a83eb009403c417d812e276a0adc15b02f2216c268831681db0e1c24540e781ce03b4144415b82fa23b40ad83df11e2112c477415b82fa23b40fa817d02b623b446588ef089623c418d809b034105f63b28767048e05e442d84d1106a0c144ba87d1012e03ac4db81ed03f605f2182c24702f2216c268883511d60e1c0b9815b0a3e165c18283b9076a0d8c471430591da175429385c7085612944c64247848e) (ReplayFast.packedGroup 6 0x76e3e3806b064a107403c85270a3e144c2878ae5070a0a9c0ed87a485231f843c887b108222bac2928563123e1f8a115c6370ba2184a0f0c4b115e5076e0568aaa838f0aa457240ab84ce069c037802f0a6614ac2a985130a1206ec0da8aa914ea02ac05383ef07e2076c0f0822b038d078e14881e295ef04f457ac4b107292bce53e85a514cd2bc624082768887110c10045b78b6e03ca56fc13b0bc22b7c2924965806e25921dbc4cf078a0d8c1db4aef928a00cc03080bf052d2bb60938aeb805a01e20bdc35d02f5277603789dc8b6f0ed42a085b688eb0fb423a4ae9869a11d2573c02f025e099c05a40d381a60da2572c1a714e929a64e0859f14d12b8e1ec8a3094770e1c09182a9034e107451d824695c3099c0dd43038272099c181807880fb083403e4adf8ac628022a8c4cf0e450d860dd80bd06c21542263c4bd098d2b7609a883a86af0a7407b40af86ae02bc0624acb870a0e4a02ac1b50012015405a40cb8036032c565410b8216003c1024adb841e10d256cc2a714e90efe25683be95af2a142c184328983083c26040c3815a050c06142cf859e0322541c46115051e7e264843882f7059c0bd4411826a04b43cf42898822072c12e828895ab174c03c4ad382aa043a568ca7d027e2622255c4ab08552b3e254842a959b135416f4acb859e044a4c2c44b082e12ac09c891a8857112c2154257840e26120d1c31304ad033e0d180cf0341095e1038256946704fc5194ac782aa0e82510c26d14410e7e0908a7f131105ee1cf8ac7074505d60b9817502f62172533c3c114cd2486024809712412b2610f8638958f130c1f24a8782922a1a314c62912552b16180818c95870bcc0884ab98236041a144c2930511248601a892086f72ae41bd4ac181c6049405b4abf855226b255ec2a7094a0b7a55dc967085d2ae600c8179028a043a49cc06d070a24e255bc22913bb10740d385e8939327244ee489d80de2272506c17914192a562278ab08b2b105c2ca49b381c22a5208ec7e30f4a26cc5404109823a0aa40844a7d80de29f255ac2fb15612ace0ec81ca955f01b4557442b882e10aa2eac4b1026e1752558c229047d2abe1c28a1c945b0dfc51645d9870e1762556c169043901f60b1807c95570534089418b82ea062a554c41b12b52a9e1c2812b06892a3e1c28a8e954b0bbc1184445883a11120c5c11d0315155e2e3841b154a24a20e9c55703a52a962898553037208dc4ad4a9f870a2a7a2aac41b037215542164587831a161c1ca4aa38452111a49cc417089e24e2550c00f01752a7e08f838e936701b41c389b2953b16ec2d28a2e953702c408a4a9994561f1254bc15307452a56097818c9527047415489ad138e04221dac175070e0ed24b4ca2f096225a2548c5ef0ad12a3e08e8344944302b40a68a2094ff01b453f444584521112546c14b09fd032e00c80ca951704cc09f888695130e1409483908aeb229c4858575117d2a1e0bc811083d70ffc21a417f82fe07aa542c20f1507132421d4a57841e295a2bac1a70ae92a063ce87a501e61f8a53fc3870a1d29f61bf841d0a1d29ee2308a2884c70e141bf886282130e1c0ba810884bf098c12f811294f302b40a6803f04da032253bc3cb068d28e64eb80788823124420840e782b2039c0ce463d899e18f24f5c0cf01ed2616136801a81d3168c52140a1814203a20c3c12b030d0c261478308891701b4245431780da0c5a1b9c12106e525ae03789ea8ecf047c3b3449b80d625aa249c38514710cfe009833e86f7024c4c242e985d2126a182c3df06f50b56092830484e30b541384297807a0cb2068c29701a10d2e249834a94eb10741024a73897e0e824a4c149074113462278444810b00f4042417b829e25220a3c155074504360a382b302f60432074c4d100c203a403144d1809a012c07884d0843308640404a7186fe285a537c2a5092d24b652185a314a1026604c8049125929b610e893a94d70fb42e0c44d082e1702534c3d9068d299e1bf839081e704640794a65842e10e24fec11913f9298e1f6832a94c300dc196434986920d9252fc37f0a1d2976031840b12c1176603682a9083a1762516c3bd143a169451644ff815a0432139c49d0969030624280c104e5121e148848684e30a4c2408270853f13fc14f857094b711e425a44d7893a096a17ac2f509ad126e270833589360cd20ffc9350a6e080c0ff8343001e042a181c303037511fe26183a085330a6423f82708aaf17b42ab4a598a3a015a191c2ef0645295e2648436926f08fc49b80788483090449b807694ab0e141548a39138e26b2529c3c3068d294609a8076949f08f4147823e949b05a451f4a4b827e01da524c1a70911131e2638470948f077c1204a45829624fa51fc03b147d290e1e98346948300ec1098080839f0bec09b81ce947f084c04249ad883a26b251ec2a103f9174614b826e859303840c4418780da0aa420e848a820b04140c382c8868315942e8433f867e00441a08a39055228ee29f8513040928e6154812b021501a60a98068946f16ac03b4a35877a0d1a519c4b1082e246a203c3e9080d28c62268346868b01b420d82a9068a164c29e85130216003c0f240838432020a517c137078228b61bf827a9457116c20d85c1868e1704214471b86021c6a514c3ff0875289e1fe832a944b))) (q (q (ReplayFast.packedGroup 6 0x4261548109034e271c0f243eb87d606ba0f4c9810bde07a22d7c10b0b5d1cee46b833711c113061a684c08bcb05544ff430b81c227f2183c5e504b509e61858279060d1cc6275872e859f133439882cf0e2113c6140828701f5133626684f080fb060c03e4737864a25aa39ac20b14f517a603785e88e0f1c1c022400b83be00944c5854f0a46002c52c47138a4614742978a0700ad1c3e1e885c88b130f342c446bd92be1af200dc037080607cc198801b018225ca383c33711cd134620b84d08d7729a44c546a591ca1a8e19b80448d43105c45c892a886310c449e469f92f6088a34ac41714311a1e020832c8d0b04fc5754681859e1cc427cc2cf09f113c63408731059e13c2340c4e309d6137c38944f989ea1cda167c4f909ce0b3a278c4e309ba1c3a167c4f10e690b261e382c880d3024403440ef806e02b40a7835d01de0b3c0a34673828a27da074c0e90b4919c61f68a228cd308a45288301137519360b1893e8c97042c2cd4645882e113c4de45d587a6116c521859f130217bc2ea432187ce0c84325464188aa0d1a2fdc151147d13f603b85270a4a171c2b181e983d210b2167c167015a0b3c502403f807e13f438384eb0e5913f627484fd0e2900fe27c84f709c61c2a01ac03f04da073200fc035003e01922bfc15713ed15060948078892f0f54562403b8076255a16ac47d092d042e2a08565021504064e08075000e040200ac1a7055200bc054833f002a0b522adc0050911152e10581ef0d75148604989428107057404145158292097a02ac00b00a910fe2ad823c84d70ef4538405b82f61d1419c877080b30cdc0bd826a8047016c02c802284bb010c10a825c887b190432282c30c99104616181e4881314440f24391826601da1b0c02f15c105b6106816c85bb08340424261869a298212ec26104ba10140e6426b86761cea0e1c28b057e09ac0e1417b809225920bac07b0cf103a629b84928193083c0f783ff14f60b7400d408d81920234053809901d2047619d878e81d3113420b809900d603a43ec8a770b3e27044b187d7026a0d8450940e9889a03a4012896311fa29dc290859e820f25b41d740c9814e20240468041014e23d404c87d5004a01ac20b8175008a04740bd889f11e623bc09a837f07821724293851f0a4a143c1a685c70aa6041c2b18013159e21741c888fb015a053423280c90c0a099421281ba82eb23d404c87d5004a04cc204807911e614940ba854713451026099806b082e28bc2d285af14be14a41b0438f8b7e1694214896f071d041e29b8a7f0022041a1f8c0ad056e2aaa1d7c13715e90b2e52f851e811b029c04c808d05961e6c1d7878e81d303a447743af80e627042cf8ae286c3001c03c42cb8676023605380990faa029c41b80a71012026407a80a700e614942b185470a3e14dc2938513025a01ac06f841711ea03cc4d183c71402261c42e88f306c2119404682cb0bf619cc34b850f02aa0e6c1d780450d461a9416082f30d0d0b2e09680730a4a158c47a8a0111e6151c4c389a302e6147c29b80f310ba0f1c29385c701be0bdc20b83f105960fb42018409113e10442168045094a055456185048597266c197889f00321044165810e811b0894046860f0c3a22ec0aa839b008a1894160820287e304b41f8843d0cd205541cc804506561044201889e887b10f421f86710d4205541cd82f3008a1a7c160868487e31a0421e869486c323d41e388fb07ca0bfc33782cb82aa01120edc5ab0729029e04c807d06720cdc3d8407d814e0c9404c833903b602540b2803900fa1f4452283370fc21f1c02287e5151e1e920edc339014e0cdc04c8791008202640ed85170fc9076e20b809912c61f8409a806b03b6100c3de802d00f2147c2dd87e283b702644b187e1026a0104198834d07a20b2c022811d0f7a00b40ed42cb896228dc1ca42578082145a0f0c3fd08c22b6a08ec1ef0806095a082c03900f9029e19b810513f6047404a8325013220943d887590eb621bc4398047004e01bc20e81a7128a00f449d811704220834445804504ce0784423807f1112221c1bf84b1143a17a428a85bf0a9615fc0538acf036a0c2416541e1834e01bc1f841058132041419c879c820b27ec08e8095064a026408281e10f8e1f84098893b042208343f2804509622bcc3f141e193f6047404a8325004e037c4a2893b052e24f408b8211041a0d341f6804503c222ac4618267034e0d820f0c1e104ce02f4299852f0aa616a40dd81a7117e28bc4604105812a026419c87bd0f8e04144a241e1912e229c0f088a893f7047448fc095125d160619c8790823b25ec08e44c1894a0e5208ec099023a0cdc19c87bc852311941fe84c0823b0ce419b80990f2204742c080990fc21e741a982908b0302642c087e48c6f083c1fe8a828ba30a9c0b989fa8b0302643d8879d025a1e743d880f501c20ff4230832b150a0d6c022827704ce19ac1ce8432823b02643c88325023a02643ce87910f6201cc28f841700d61f8452f87e2823b1e743d88417025a03d40708411008a1e740708325023a1f8c0aa83630cda035c29ec34b021d104603985230a5e04b4016826715ce02f4007834d14c60c0a1eec3dd08a20d1a1f8c0a9055214342af8ae4820b045c5078153008a1e9413380a905522b942af85610a5e14f42c0810515cd) (ReplayFast.packedGroup 6 0x133636384e30d910b3e2668599059e13ac277871480ab154c29780548f6b136c1f047b386761f223d7c02b10511eb60198958802b01bc00a46e38eb2214c41880e91161134e10d843a87cf099c09c83e6863b0ef41bf89a1146909ae468826b10610b16162859e81d302a40744125869a1b8a074c0e902490a3e133831d051e134c29147ab86920e8a3d4c3850252280a1f3c3e701751e9e3f087b102621e7228bc0190a2d1e7e016802b1055049e033812710411c3e19b870e8f2f05e40a1476b86721f1a387c3390f95160619b858083b7076c2f0468b826a1c3a2f1c3d101ca1a2a162c9c10bc5079609482b48203270403a80050aba17bc49381e5058a04023b0c52f04ca02e21afc9c10aba0d7a1f8c3f111e229e210ac2150f3d1d5e19d87928bd700642f54753883a2a8a3a7c3e10cb50bc600c82f08d4716ec28f8a5084a7083c12944fd89620ebc35184fc8e9b0d7418246e384ce04e405c43bf827e0efa351c3ed15d11a4e111863a8d03051404f8944881301bc0d384088cd705a4465416d812a05b2334c3d30241088604e82208907120c511464d84fe09ba285c02f0a1514360498221896629b2095c123015201b40d382a90a1a14ec123410b8256042a00dc9df0442006a213c42701e303c41d744278962109c1c54629843e1b8230aca6b12c105d633581750c2917061ec85c08b2b0e64511456181220132282c2fb1365079e17581e689ff0d044e94491883610b21acc35907e22762113c02f044d10b6258803d052e0cbc1a683ed13960eba1c5c4b112fd0d864d88620844f04bc1b04165845220d20a0c02f0615048619b833b0f5e026419d83370f5e10b444181650fe221d4442897b12c221b41f68120820315742f789270202216c41a81e50716089c0a0442d93be10b214dc229000a20d20b2c33b092213fc2ca841f02ca0cdc43a888510e20a6c43f897d00990a6e22d8945022e24ec28285610872054443c84b1053515862ec887907ee084c411886d149215842b181248bb30cfc553416589fe251408b893b007a165419d87b70f5e1ea419286290f66059403f81690f2e10e43d680a90bb21ed2314c7ab0f52107c314843902a2257a314caa7070a1eb428a82130f4d1656216833713be220a282c37f110113fe048842d86760cdc3d744118b5214bc05c410b883a0e14154810b0af90de6106837884f704fc13d41bb885a10440dd4491813212443db443f8452077c21f4143828613fa14ac339101109d6242829504e9134e2978aa08967024c183436184ce2a841b042e391e60eec47a40bd87320e5c17140b9817a000c05c43dd91c60f7224ec4b707410b36015806700f1030616680c086070b1c181448f8506267a16cc2d90d250c0e23c825909a612ca02ec05d14790b96246848f0a090abe24e82e505820aba147c02f060506560ca828e81430584050457d864a1a0227cc0990d4513ae27584f88ab700ac4c24191853a064202ac00100a90e7e015839e8a87114c334451580de2ada27cc44909f1135e0988996811b060c046430f864a1652145c515061d09661458258884704d42114469890a09da1f3c00f03690c7609c8aea824b0e14092858885cf0b9c18e86e509c61b8a18ec4e909ee1baa173c6e70dd21394370429b852e24f41a683ed15760e4a147c39907cd064e0c9898283cf0a6c126831c8283135c0a085430af903f61d080fc83a30b9c0e8828f03cd0fde048864c84830bec099824087e70fcc23483f688ff08a4244823d055706945594121855624aa01ac2150069019e090855b00ce0ad63d283370f4502861ef847e80cf1d34090806710aa00ac4ef896110ca0fb4314886680cf04e43a680450ec204b4090843906261d5c3a98117006e25843a7806712f6028419683f9080203441aa8471056a0b7a3a7c037098e0e5c196474d81321dac4ef8761025a048421c802b0272045c3a7874d077225ec2d1886b109a11743b8c9d713151d3e1ef874d866e21643a6874f098d168e03a85a314351dae090876a898f00dc4b0832d07f20d5426383a08ed70cdc4294761827604843adc861066e217a2adc33b02420ce442e44bb82c628fa213c343084d020e049808285bb054416e41e383a208dc0f1447d813628340bc801d011d10fe21f8a488873211c19b8844819b033407b416d927605b44a2440592a601d21afc55b00e900d6251840506be0d6401a81ad087212ec2384191832227aa12cc479058e096206cc47d14dd035606c80d48e2f127c21b467193ea1014251839d14c903c61a68670809b24ec5568944809703c4026804b139103c6030806303da03c2340c06f083a166a321c6490132016432187408caf14bc2dec0a90eb5166626686810e2d0fd604a893a87d30fa42de859907e9192602c87608a0f00ac48d44d989b2141a321c3390ed518d632182bf0c910c1e0ae894485db00ac18342eb85da0bac317463195ba2092183c13b0bc227c405e4273893a0c1c139462f8092023a1d5c3c311210ea6022813d025620821d3c631075218d41d3862e87530ea41d586568923029c3d74413891a124420946318cc2194c1d88630845b12c427e405180a208b4047475b804e0d4c56047598eb20112211c5bb0846299a3acc33711911d162ae885b0452004c41a46a38d461f3a0dec02900ad06de0de8005036d)) (q (ReplayFast.packedGroup 6 0x85c0f58235812624ec259895e842f057410b815d046a05740f5845b041d07ae0ae81eb048509361f183ab0cb507ae0f5815d049a084410b424d82ba07ac10b809102420f8c19b890311fa116c1e9865a83d705740f58243866e23420f5c15d03d608d619b890283d7057422d81ea842f0cdc4c741eb92f60cdc09088a30d7620320aec913121e05740f582170966173210bc90f03d6236c4448911089e08443f180e5048622a452689630d4a20f407a812f06c108464be856083d7236c40b81eb07be24442278417046a1df43bc803712c62584196883d07da0fe42008355092a11c408b849c83d7236c40b888912f622a44c585271222171c227892b07da26744b0883d01ea1f8c05180df0c410576487821103d605744be88a882bb243c483815d0fc600a446d81df09661a94258824c82bb25f433989f70afe22a414b886304c6045c0ae883d069a1a9401780a904ce12c405d8535072507ae48388db111207ac3f182170d4a12c417d8137053a09c4454429d880625741a683d101ca161a138c4b103be00a4126c93d07da1554460421791b607ac3f1821711522444121c44f09d1085e3f18889120e084c25d83e301ca03d41e8867a83d725f4454896107da24440f5892a842308444888217046b1f8c19c88f4842f243c46d844f041f248404b820e84232444483890f11b6205c4448a510a4e171c322804512560fb422785130ada04d410888a900861d94051863b0c5a0b6c23f88c08423241c46d88171112294429385c70d2a12bc2538645008a24ac1f68417089e15b4294813500d61ddc3bd89e307de08443f180a3148e18ec2fb862d05a2191c157857b0bce166a108c8171112241c01b8331069a0f8c10883d10dc108464838889026a1ddc3bd83e307a21a2c362838105ae0b4423587050dfe15ec157420f843e18ea105c02b061507ae2df8935149223020f1c20b1451056e10581ea807f00fc26d89df0b56056c0f188eb041e133c4aa84c904220f14395869d08a61f2c07188328423136c15884cd053a0c7c14280f8841f078c47584db0b56277c01f87e710820f14071895509921314022820f0422085c251881b069a0e7415d4211808a09dc11a41e389b624340ad84db0b5600fc0f184cf0e56114c27989db04ae200456f883283c700fc48589db0585056e1e2815b007e25542628637008a23ac26d85ab07fa277c20f8211041609dc11a84cf0e561c9437c82710e5a133412682430d9e1bb40d981e30ab20fca138c29f0ae21c2c13f82bf0b061c0211ac4db0fce210445680e304ce1a0c37c86f50562138c37b421182b600fc31b88eb09b60b1c107c045108207ac37085a7088d056e26d890d007e056c26784db0b560ff44ef82350e4a183416c820f0416084402282e7049a09c436786f903661fe445388970f7a009456842e789b61334385847b0532132c37c84a1057e1c0216cc03f09b6056c163c4cf09d9056e485815b07ea0b0e40d825715be210211ac7350876083c022815b099e1cac392872f046a13bc256824d0e5a229c367829903661be20adc2111216206c107820b008a0efc456403f92aa00fc25c84db07c200fe1e4803f09b6255424f872b099e0cdc4ef833b0fb900fe01f845d08a2056a15dc139058d056e4ef833b0f9900fe1e484db03c2056c1fe85ab07ca00fc39584cf0cb60b9c16188eb11da1314370820b05b209dc15d84e685cf0d5c21d403f89b6056c1f285ab03c20f2426f845107920b0c476803f05ce136c4f382ba85870bfc26682c304a20b9a17fc4db094a0ff44ef83c913ce0a7c15884350a96084427d850b100e207c3c982ff0bc5137e26d85ab07fa10ec1f284de87bb00b41ee415b8792136c0ad84cf08a20ff42d5872b12aa14ec3da4055805201520adc56703c2136c2d5815b12aa14fc25c87b48a7f082c4df83c90cb609442738299057614fa1abc65b04a20d5a2b3c9bf03c20f2426d815b0b3216ac01f895509730e5c513403f91d6082c26f803f0ace0aee25c89df053e27bc13f82bb0eae23ac4ef833b0fa61e845138139073a1ada2ccc15b03c2136c2d583e10b3116ae24f89548b33082c1e4853f09bd159e2668251058514fe25289df137e0f243ab84fb93be0cec3e987eb0f820dfc09f84fa89bf08d4128866109be197a11ac2350e621c2229dc3970655142e3fa889304ae2b7c41344fb805a285227bc22906be159a163c4db0d8a0b1c36080d90cdd13d641b80df0fa913ce485845311b113b638b86e4888f136c38b803f0da9091e114844682571fec52487f682472834033405584ce0e1c09582a90246091c29f80550a7513a621f88c0888f10742238a48807f09bc14c8293007d111e1a08446877f262c2d583be89cb0e5c25144cd807e139c26684fb09da1cca266c4e7007e1c44272870c858f133427b84e90d950b0e16182c70cc6139433242c38cc21974271865a84bb01bc285401b92fa006a11ac4f5058500d612e803483a308d40e844eb95be20da05fc0bf06dd1386090887c84d723343ff826b119d123e1e283d711b50d5e395872909c21c12163c4f709d2199a11cc48f06ad08de11b86bf0d5a08d435a4237858e08e411b86a8858f1a9c11d86b28587137c279870a85830b0416382c30df90b0637782c10de110f621e863505820b1c31f44e7807e253439384e70e09) (ReplayFast.packedGroup 6 0x17d432d881107be048c40540af8306116c19b80af07861dc450d85a30b3e001c01589c100ee040444a40af8786286c2cf85a30056001c0c1845b138201dc0808117006e05f408e80eb133a0d7405780c706ca071405d417d8786286c2cf85a30056001c0c1845b138201dc0808337117a286c2cf89c100ee168c003802b0306116c080811d01d60cdc5258129109e288445b411d866e20b2050c00b02ba028408e817c8327258c07a417d8786116c051824d067605f44ce83ed14561e320bec78b01ea1e240708620823b002c05083370146116c0ae824d02420f2c2d180250056258c3cd40a18016028408e897b0016028422d815d06761f0c1e18770823b0cec3ca40a1801605744bd8337023a0cec05083c307be116c3b885a30dc200ac111874d0f31028622d83c30ee2286c2d187bf0b3e001c1bf885b0f71002e050817d019a002c0f8417d846a0286005815d103225ec455802d0142222c47b81f1006e05f44b18961065a20fc1f6834d078e0d8c09680e10b6e01e443285270a4614942a9852f0a8e089c05b82c90e0e02940b98ad282fb057400580a103e200dc40c888b1212173c0db40a1801625ec455891702ba05f448488f703261f9401b836312c620fc19680a1008a088c061c2670185064e005819282fb20640f88adf02fa20fa0f8c9ab11ed07ae282802b15a9064e19c88f6817f04fc05f40d586920da451181c101a9055e09f85c8817f28dc13d40bb8db219f41b686dc80f70bac0c9400d84c206da005c00b12fa0032032c37f077612c41c6400d801601940ae807b001a24cc05f80bb02ae0214259821c817707ec19c883701c60d4c1dd84b3008a12c409e826708220e52006c7d50f7a003449987e0801b12cc022800d0a421e72006c02f06a604f41338a010b4a16a40f5852f001a02ea03dc00b00ca057403d80bf03e201ea10bc12f0d3107c619c88f9089e10fc45d40bf8672227a03dc07b12c61ec43ea836301ea1e74070829706921f9c227869080f71ec41e387d506c60f8c3f081f10e821d0c49e829706921b6c329807b017e1b0c022811f06b21e920f8c7b101ea1e743d380e10c3a19ec03d866e83db01bc20d85570b2506de1bf868a8247113c20b85f714bd002e4bd800a81bb12944a440c386b60d2413b86d2801707b4032815d024607c44b180410672202444f88f305c625d41bf85270a4a154c2b1827b008a05642c581df036e002c13280dd0186031c4f2885c83e31e443ea87bd00d6262c016851f03d61f840f8899c83d708ec2dd412380ca048c3f4833911f5048e0f6806502ba085c0f58295004a25d4291851d0a5e0ce444f883703be038c02b800b00120fb4195832f069a006409180b683d70ce40f542178f221f543de879d00d6262c56f851f03f6085c1ad8241070e02843d28045044609dc0a481390d5d0906192850f0477106c3b5421787be1e4449183050f4a01141c389a906e507c64c5852707da155c3b541ed80ca0574051829d03da100c0f8896307c60f1c2f8865b0cb2108421281fb06fe08ec19c8217101108ee3c886a30fa9085e0128a2483e303d40f883e3078e187407280e10f3907c6201804306660d241e381f101ca188430e861f072e109431241f18faa1e741b180e10c3507b60ae8065053a028c0f683c107120f8c56441ed80ca07b44b181fa83db0194051815d01ea07ec14e828f01c21884309822303da0d2430d81f1084a18941ce84c30c1e04b440e41f1853a0d8c0f841ed80ca028c0ae829d051e03d410b832b07da07b4120840d078e038430e86110a0208ec30b429d8f62090e19c84e084830904121828f8f3a0ce441b424381c20dd431142418ca20df430c421781ea193c1bb862083f7269c47941f190121f5444f84f5001507b640e888f0fd222bc42180df00150196032823503d902fe25882fb026e1c7438186c3053e02fa0f6c065019b24f44be8037012201244c88aef00c207b40fd83eb019901963b2806481ef04e4147406581ee113c40d815d00ca03dc2278037115a24643c38785005a07c4075884115be242c4b083df065a0fb41fc8401069a0d5423880a1096e01144a48127051d07c601b81d98092025c030406582ba03dc03280dd089e22344568217078e262c11d852503e2151c4b1818d025a2102032c0f702ba00dc024806503b2085e2278037111a22b4016898b0a4607c4297896312c20cb442083ed069a04b407080b7001e153a0f8c5250ac6147c035888d11f2108c48541eb83d623ca0d7c3630d220df438f40f781ee00dc04b804900c2018c0698961081a06bc32a40f78eca03da0d7c3710cc503de01b8217065a05741a4803712c60cb402480d102f60d544b0840107f20fb41c4805301ee09040d781f10bb616c41438223057a090c404881d0e920d8c26184710de61c8424c8a5a84871e7c03a85270b8e10a42178419048612d2143c3710db907c61b881f0835f1c7c1b1833c81ef00dc4b1804912c20fe42068065054a03dc0668287035d09062c885df03e20d8c404824109c107c638f81f10de509062c885df0b1e16c43cf80750a4e171c214842f0832090c25a82bd0482088c24386e6848711e423986fa81a3034413a8064842f085c1214271843e1b9a121c88702ba0f8c1e38628842f05741dd83e30c5107ae275880882bb07ac121815c83d7)))) (q (q (q (ReplayFast.packedGroup 6 0x246c25484650fbd043607587c5083a26bc04d81290f7600b403c85270a26256c112846104a503ae3e787c5019304a41c2806b01d501ee3ee878f019204340908135011a1f6c148807b0fbe0f743dd410d8e7e026c0bc831300a21f6456f879b015a043407340c98fba1e3c03587cf027e04743ed80c9000e28b43ec412395d6249400e411d8f1e1f3c09f87dd0712047409083fd0f8a26bc3dd8a510a4e144c572832f054e006402081710225047604d81790f8a01dc2938513003a04064d787ba81ef0cdc3ee40f3858a0d1a077c385143d03ae20e82a9067e192a047c329064e023a06fc535153d023e28c860b0b0a09e200ec41d12b62b9411282a7011e007408a409f813e0c1a06cc095136d032e065838a81ab04c420883ae81a70484334849081970aa42d740c9889a28ca03dc0c9040e1cd41ff81ef0195017e02481e700f6017a062c771114a1dc43d785a2818722744c4401f806e007c04b804914b902fe01580f6817b09dc14c826f052611b426c40bb84ce04e405a409d899e091a049c9bb00ed007e4ef801e80b700ac09c89368097167c2ae812a803f007c006897b00b6057c04e804b08ba007c049880f114a0f5c3b84093866e012a02dc09d0096117426d809707ae1d3a025c09d0ae625ec00f809302be1e0c02d8037013a136c05d8161017e258c263804b12c20cb41cb827f061a02f4167894f159902fe00f88f7012602ec0b0815f0f06016c01b809d09b6131c19681970692243c05e81ae8177007c049815f013a1c1c11182fd0dae1a4c0cd86e1078a243a049c01f121202741e78097013a136c3a7401f813a024c26d81f30806282c20a89e701b2007a049c221017e030c05d80c3017e024c04e80c3017e115c19b898b1382167c52988d0818702fc04e80c30896237a061c0bf1002226c4c580c3017e226c400802d12c20fb44b18833006e0cb41a680f7008a0584466809d09b6149c28f85c70b2e10bc21484a5068602f43d588db091e0d8c1d984dd0e3d030e05f88011136236404e898b0a4e171c56788de817b058424689e705aa09f418884c7043e02f205fc09d08b2083a050c337120102764ef800b8006002c006c8dd066e234a005c00b001a000c04e8337019a1eca04ec0cd017d0036005800302ba003405080c7013a057c4fb8673060e233c08b88570eb20c941c38345116902860ae80030016003419d800d066e1f2404e857f0ce60c1c3714093866e2262006c00d0f96024c4a389451286236408b81451066280442a86570b51003604e815f11b20c1c339875910aa23341928aa71165002e001800b0176002c00180c702ba000c050800b001a0f0c09083370186258c418812d005628e422688d48187048419b80370786233c1f180c31132282c1a681b681870cdc1bf8a1f106204d44c581b70a3e0dac2cb83b5018a214a006c00d0016000c063400d80061cec050800b0c86003418a84c305ca030a02cc13b0b11003601b800d01d60762006c337119e09ac1a9883080170284001873b02ba200402c8877001a1f2c051800b12c620cc096807301be147c29b80f30bca2152005c05902ba000c39d80a1001a1f2c43b880111b20dfc477851f119a0c94005400d90ee200400684c3119a0f1c1b18963106604b403980e1005616dc291852510aa14bc2a38155028e0b241a68173123a02da006c8771002003446c40c5829a02b436180d30692031202cc00301421cec0ae805910021f2c01280d511b2130c1ef8305069a0d74563883310aa019c07180a913e503563e588cd06fe2004012806b064a101445940598006028439d815d0ec6190c02c88d901870f7c0b084c680b320041dd837f143e20cc0758059080607cc136801e80b32334400837f064a226c02c898a8143000c39d815d018602843ac83370ffe0cdc43a83cb072227042cf8a3111a9028605080c3018f0cdc3d940a1818602841ef809707861a7c31c40c3814202fc3ac8037119a0d8c4bd89630446226c19680c3106502be1ef85b9029205e40578a0c817f1f2c19c88cc815f067c0d083190a61028605780a101770cdc3ff40a1815e1d6419b80a1119d02be400875911b20dfc1dd80be81430dfc1de80be80b3147c005c89d1165000e0ae800b00060164050821107860cdc407897b01762292050c0590142033405080af00b1028602c815d0016000c050833711fe203c45283bd01771dc422a89048143282c1a680a102420cdc47f81b7101d0286505834d03e6100c19b88ff101e0ef41bf8a17107203ac00f826d02ae1c1a02cc00300160cdc4bc40038006016410880590006028406640af92fa0882050c00302ba002c02c822108b602841f183ab0122196a050c03d13ee15fc04e893b01aa045c22d83370bee19541e18a1b0cb6167c0c789810c660eb442d88bd140220b202cc0030016057402c893302420f2c19b833b127a0fb454c40598006002c0ae80a1066e2654090845b14ee167c2f7898107960164213893d07da28ac14b8337116e29dc2cf8981066e0f2c1a6831d153e04c43af884f06b220b2050c2350007002c0ae80a1015e000c0908337079618544084003815e0284005845b02ba0cdc05d8121079629dc49687710b46167c4508003005614e455c882901de212205dc765014102be0ae800b014202bc22d833710260f0c529859d012e) (ReplayFast.packedGroup 6 0xb440cf801d03a10e864c6895087230404524819a800711242b98002824f03fc2de8126871f02a452a81b6871b04f41c542d785aa292416740ab815602e202fc2d700bd0e2e01388e880ff12f403f40038466000a1c4c02b07cd07361d2865c839307244e881cc8703094c56f827c86fb11041d94011940216942d4801114f90de6258813d072616942d4850f002314bc00880b686ef2b2c15a437593be0c3213bc9e3036d085e252842a817700b405d415382a6011410b82770902121454b436d81ca0384129436b81c2085a065c0e101950d8619c814686bf25f406e435b8672048a1acc70f027d049e0fd8abf04f5001e003812686af001c3cf4263800e098a1a3c0070c610d1600383a8867f001c2ba433d800e2a2a19dc00715010cde00387548667001c3a84331800e1d02194c0070f010c9e0038914863f001c3a1431d800e1e0a18cc0070ee901160038044862b001c3a34311800e206a186c00710310c2e003876c860f001c44642ff800e1dfa178c0070ed10bae003879085cf001c3f942e5800e1fba171c0070ff90b86003881c85b7001c3ae42d9800e1f9216ac00711550b4600388f6859f001c46142c7800e243a162c00711150b0e003883e857f001c46f42bb800e2362157c0070ec50aa60038814853b001c4844299800e1dca14ac007120d0a4e00388168523001c489428f800e222213ec0070fc509ee003882e84f3001c41e426f800e2102135c0071075094e003879c849f001c3f6424d800e210a123c0070e95090600388248477001c4194235800e2442113c0070fcd0886003890a8433001c46d4211800e21da107c007111d0826003888683f7001c41041f9800e21420f9c00710c907c6003886683cf001c42541d9800e218a0ebc00710d10746003885c838b001c42a41b7800e1f1a0d7c007116506a600388be833f001c45d419b800e23020cbc007118d063e003887282ff001c462417d800e23e20bac00711e9057e003883682bb001c3ea4157800e227a0a3c0071011051600388f2827f001c466412b800e1dba092c00711f5048e00387e08243001c3f4411d800e1ec2086c0070f95040600388a881ef001c44d40f3800e22ba076c0070f7903ae003886e81d3001c44b40dd800e229a06ac0071055034e00387f8818f001c45640c5800e2002050c0070e9101ee1a98af680970d4c13380e101a9001e069897b018e031419b807b0096258c003801f0242235448280a107b2168a062c0c7000e007c19b80cd102201ee19b800713be01ea050c02d0f5d01ee4bd80c700f60374003407b818e012c003801f024201ec4b0896307da0284469880f07b20312050c007003e1704090407f82aa0adc170404b8096028419b807f000e026406ec01f019901fe00380990096233c4058007003e04841ec86410b3e0d7c45e404b800e277c19b804b000e026400f812111aa241403f80cd102101fe22d892c80970cdc02580070132007c090807b00fe24b406e407f800e01fc04c807b0122001c00f893b0862093206ec00700f6007c33481210ffe200c32082fb0b4215b455887fa80ff001c04c807b0096007c09080dd125a01fa06ec0070132012c35e407f800e007c09087ff10061754407404b866e001c025809900f6001c04c801f125a048203dc455089a034c469404b800e00dc025807b01d2037203dc0070132007c334807b0122251452081511132229444a88490c820e1403f407b800e026400f86690ffe203c22a86410b3e16842f7855d0b6a01ec3fd40e981220862025c1b1000e026400f80cd000e007c33487ff0096190206ec9af0fed034e4ef8006818f0264003405b926a0e3a003c007066e0cec1e187d8800f0cdc19d87dd000e016c50d859f0b4217bc2ae85b50f8a016c003845b149201ea03fc7450b3d01ee494892708ee059422281a900e70fa4203405b867603ac19b89db0676040419d878f0fba001c4c585270a2629243e2404385fa016a01dc15300fe0bc41d0401d8836010a003c0c70676001c074801d12c60cdc0fc80f502421e6c1ec80e100e60824201803b0b2a19ea039c1f902421e6c01e83790f9e034c06e87ba803b001c19d80e9003a03dc09080a7011a1e3c3ed89af11d60ff431b87bb0f361f3c03980e10a4614bc092832a803b0cec07b80070676007407483370f1e1f143ed89af0f76026c47586370f3601ec3e7401d81ee03a419b844d0f1e1f144b1879b003a25ec3dd401d882e026c03d87cf062605843ec80ed02f211f4057801d044a13fc3ef40ed8e7a1ce420b87a300ce0b34076839f0a4e05dc2ff86010c0a144c1278aa903a217f203dc07b02721e8c0bc812281d70cdc3ed40e9866e1f5a03dc07b15d90376133812f01c205d2069c27706b6120a065c2670cf1023e0bf81a080f724940e3405981ba25c2003c007018d010e08f8385019500e601c8a8d12b2075c55240078676001c19b83f5041a13e406c87c50fb6034c3e283f5041a13e429086810f3603a43d14007866e1e3c32187dd00f61e8c00381210cd202343ed87c5019203cc3e7845105221f7a003c18301d60af4189810d0fb6023c3dd8043040e0f340948385023a001c2ff807902b214943cd856300b1047620b844d070a2abc1c7408f882e1134094873d0e7200b408e891b00f212bc25484a70a3e023c557411d805a)) (q (ReplayFast.packedGroup 6 0xefc16c40f185f604dc1e880f1138901ee1868311049e19144b3807a80cb0b140d682410b8a0d4c2b18065051d02160b88093008a08b415580cd008a024c0b8822d055625f41e88045043a02140a581cf003b007419341cf87a20b5c2a281cf05b20fa40db42d7826e157407882d685570c341888417089e25a4149422d808a0b9c18382c50962076c0488a4509c210e4192893883b7090c08e4171812605c406280cd06b205c64ef81db02e20db4022813713b6028c1ee41db93be05c404989db008a0bec09b83d105d6028c0e783210a8a26041f84039811200e20b8c093020f276c1734093808a0cf40b88093020e0844006823b07a212c40ed4107808a041c1e882fb00ee149c29285c70a8e26cc13786450585041e183824107ea0b12049c04501260844006804107a201dc116852507da158c0834093808a01dc293851f0a4a171c2a38563035a073c155809307820c9a049c2fb07a21914168859700d6000c163809306fe16ec1b1837c85570b643228226835b0c1c32282c482e30114038825702e20cf44ef80a301ea183c1b6811d030f038c12040098012061a09dc041024f149c039c513044206a4114833f04da06e2004c127001201cc09d82ab035a12cc06242ab803e12cc17541ad89660c44227897b035901b620b82e5028e0b8c0368385064a06e42c94277870a0c9428a41dd8a420d820dcc229089e171c2b68513125608f424483ed055506b625980d3087e0b8a09dc4b3061901ce0048127003e06b41c0897b07f2009403980c704de25d40ef80e306a604ec3894073837201cc11483c280e725d429385c7125616d42b68417004a113c4b884af067208f40ee81df00e613420dcc2d5058604ec1c741ad8b72007c0dc810d044e05640d681b705b209b40f282b5037b113c11484f700ee0bdc293851f0b8e07fc55e8694837308142dc81b9001a009403581c5070a04a403c851f0bae04fa0dcc5b9004a05640d6826d00d606e41c285410a4e14a428981bd04ee105c2cd427785a215f416741bd80260c941688165033d06e601281f303f2105c2278975045213dc4b8852705ee1294289894105bd06b600f81ad01da043411385b903ca09da0d6c205004a056403881ad01ee00344ba85270a26087c0d78ae5054e1e5c0e28385025217fc06141ad8b7225d429385130a520f0c52481e702ae0e142be40838a1e105c1df4009824e0024041801f06b500462c581b88013007c0048227057e06b401281df1316148c28e852f04ae09bc07183530276281c0de4009935e002407b83d3005a095c11d80e306a604ec0d780110431002600f8257001203b412983770bc100264ba85270a26002452483e6801325d4291852f0a3a03a413d81df01c60d4c09d81bd00120e2a1bbc5270a2629240db41278712049c0c3c01f0289049e02283f3024e0c44193837b027b0fec0f84127808a0fcc00f8187024e03141e9823b001a0dec0718353004e105c0e2806d070a0de2093c045080212c432285c50ac6049c175825306f60d4c09e8376824f011432285c50ac6170c29785bf126a049c1bd824f07b20a4a093c12703f60d4c1c6840783f2003c244440185860c341bd81f30152295416741878a420c340c385b905c9061e29080c5008a19142df818705c50fce02283f3064e1004202c26f15be08d2200c3fb0b7207c21fdc5d902fd0fe611d8adf04310fd620b84b1089e141a1f9c04507e60f4c006802514661124225800a87e7011400f83f305b2105c227849a87e701144ba85270b8e19141df43ef840a089a1c7c9e3059d0e264d78388851b14b42ae828d016d0e26022801f071e089c15f8221018e0e24188837b0a4207c413780a90b7a14ac29b849302fd0e260ef86850a4e148c2a9852f04ae09bc1a98388871f01141f7838f01ba034c07b837b0a42079c06a80a914aa03a21c7c01f028a011400f83f307ea0bac086825306f60e3c15a43f5808a0d841bd83c3079a071c2af852f0b7a0eba1f9c01f0a420d6a1f8c3fd08be2664260895487df011400f83ef07e2051400f86850a4e144c524835887e3007c06e80f701da0f9e1f3810087df011400f81a901d206bc0db868503be149c29185530a5e289c12b834d071209ea1f5c095141d0fa6227864515222ad21f3c02506fe27b403a801313c10f76022817105f6189c4da860e87ab047c0fd43018bb20b8a04fc3d50601005604f8045002a0b3a1ecc35300c90f5e22484590015076e09d835303b50f4e00f810c879f007c13e43cd867207421c1cadf075d0d6e2c08146828b0d6c0a24303867205d20f4c96304f1072e4b18252835b26bc06340f1930212c407881e8804702b402083f104da28841fd81ad0046072a0c4c35302620f440708a1f05da17840c483830a4a06c42a38563092e0634181839487970f8c30e83c9878e0f4414a43c38672067a180c3010952161a1a1c327046a031c0bf8045021207c2148c3c707b60a42025c3d106860f0c20d8a9d0202012c13c401d82fe00740f843c387a2057c025815686870f4413d804b01d1081619c817c83130b54161812d005603841e885e1143e149c2918525059e0d0c289852f0a8e069c26b81890ba208121e0c13307a213f21dfc33905a10ef608f813505c90d1e0968346876b0f4421643af8672057a1d5c33902ad0ea61c2805a874b) (ReplayFast.packedGroup 6 0x39c18f83390255000612b8033013200040ee82ea8003056418980b3030602641f7826300260b640f281b704fa057420b83bb06c60c9439b857d018616342d98565000a000413484430765004e01183bf004a098c01a83390026074201ac17503360c940614013877e105c012823307760ce41e182f10616030c03c87a90026180430185ff0a4e147c1a883e1040e154c289848b062e136c0ab8201038605dc18481b4806716e40228033061a0c041724033808a02640198227056a03240db4033806604f41934033878603241e6402382520f32004c0090072008c0668023057608840918033053a113c0d4843f06bd00ce4ed802384120aec11082a9004609ac1a380e1005600cc14e8417089e24c44b884950a4e149423b85130a8e1c6c01a82bd008203fc0d484f7135a0be4139404185760824154826b053a24c4291852f04420d1c015875b02d602a405a8265037a06a201ac2bb04120aa4011826b126214942a3804507921412019c9df0412008c13580e101ea03c2011c2bb05520c641108299006a0514019805b053a0104022802301ba049c4c54041889e082417d804080b7277c0a2403585760824154875b006a00cc02d829d1422149c03982a904120aec3ad8a110a4a151c02283c903160a5202dc9df0069010627b81a8806b0824154875b02360aec110812301ca010401a829d0276284201ac2a905760c6401a80dd13c606a2020c0a3008a05bc17d860f1372189a01cc00900ca00e410883d1008208ec1a9813101c2016c02e81c502a2232c07a80de80bb02a43b3821880b708440628353005604c41d082188083024c00682bf00ca01040e283e300b608640a6821107a2105c1578649018a0d6403581350046180c0b880f68083010402dc3f706b1010610883d1018a0d641c2811f04c2172201cc00900ca0174020803902a2232a01cc0090072016c202831080b70024049803900ca017402d804100da113c01b80ff07a2014c15e806f06a604c4070809f00f60b8c114808301a602141ca8a01094e021c05c85330ada16d411e8a4f088a074c0b140878452113c20b8265037215240c682f904b215bc2bc85ed04b60cd410183410ea502162d685a90ec206e2041c229089e105c0178a49051a157c49a85690a5e16fc11e80b9036610a203dc0930072017402d804100da01bc015893115be149c29185130a5e135c0078165033501be20b824f04f601ac09a80770a4e147c28984890026297c13c406d81060b0a020c05d019a00e402e805b07a20104188826f01de07c2020c0930072017402d806f006e02b41e8808506a6038403681f905ca01ec1768265008101b60708353006e0f441c28a9f143e16a43b0806c810b02b4127808703f501be1e882c303e603bc186405b8482033402d405d8072024c03280f500de0f441b6813701e202140a885fb128a052c113826f018e077c09883e300b9052e1b680f5089e037c09880d504a610fc13d40df87c619ba042c03900de0f44042822704de07c41a980df0b7902160328093007201bc05680f506da03c401e83d1010a084c0d640ad82620f52042c3e30cf5020e0c4830c80df024c01c8065060e0b1408e844f0106063c03784390bf6052a037c09300720c1c162811d031e01bc12083850b7a14ac2eb84e08107090402dc08505cd00e60498065007201240bd808307a20fdc02d8311026a05fc0d281f107c602b20d2c135064e01dc29285630a4e0f4454f834d034a282c06341a5805a11d42ab405b812600e403283f701060f440bd804900b61eb41f181a50356105c056813501420b8c149802304520dfc10f86070bd102b63d680ad029a1ac410f81bf0046070420941ab863a0c341678023026a278c16a405b87ee0f4401982bd077a06ac0e7805b04da01b61e883bd00da016e172838505c6113c20b80d300b629220e7c03300ee149c29285c70ac624ac1f681db04da01040e781f883b701ec0e7c96d153d06ae1de83d106520bfc18681f3059e150c52883850452149c28f85250b92144c0ff8563069e0d4424482ad151206ac43d4163889e08fc1748576810f0e1450885c90a4e0d342e384751255020e049803902f6019418382db058a0fdc173818f0452020c0948439004603ac10f828f07c60eec1bf860713b9020e1fb82e70066278c075826d0083073c03b4039812601940ed83d10106058c4a28a3f00820f8c10282d9044e06dc076827d082e08a40d3837f0bd218240438038840b000c102822d07550106020811f03e60ad40f881f903ce09de227843e808301041f781ad87a206b416c81b701da0ad420b844f075229220d6c1ad0756113c116c43f078506b616a81f305a209dc167405d8cde1aac278805c810701940ed83d10146020c0a683e30c5604d41ad40838126010403281db010609b40d6830d00da0c420d6c3ef035a0b640db8a51039f06e429341ad91de149c19c82d10372067a041c3ef06b601ac1de80a301260f441f182630be606b447780830a3d06b603582d901da09f420b817185962baa0a5c43f01d5024e4ef825701260db407a89db01e1041e0cf89e302ad01ee03d81f881e3028c1e54093820e095c120808595be0a3a03dc9e303cd01960498065018a05c410882bf001a105c1da804480cb05c40498045010a01941e8807b019a01141b680f1026f))) (q (q (ReplayFast.packedGroup 6 0xd74129802b073e0ad454382f300b20f7c2338551005901de02f82ea80e3007c086404b825a19ba00fc02305b2000400f807700960bd4122824b044e09f431e802c8097012c23e82b502ba089c13e8325070e017c175806b00ee00b404d8417099e175c18785bf0b6612ac022816106260edc0b981a1077201c203bc465003f003413e811d0136007c05782b5044e105c02f82eb02ba0c941cf81ca803f0574016822704fa105c006811d0136017c175806b06620c7c192801f05160ad41c38a7f0b2616fc2da84ab0082011411281610626033c0478254803f0c940168227089609f42678417001a047402f82eb00d60ee41b1801f070e0ad40a4817908fa14f417a872280e30d8c00f406d89ca078a011c023135e03b2011c06d021a003408e8015044e017c175800111d6094c01183fd11d60054038807389922552038c1b1008a134c09c8267097e127c578802d00df00fc267839b0d7101b6006811d002a089c0008461036e23ac1fe863704a6011451d82b5150e11f41778ad680d3193405e405f800224cc025c00d023900ce1a6806701520e2a016c121001a006c107401f93d20eca00dc099003d00561e7809904f9003e02980f4801b012c000805f04be00cc038802d0036012404c8a61001a011401b835500da003c096824712f625844ec821f01a201fa007c033001e017c025802d002a09bc13d89e312f6035200ac01b14c20d34070802b0bba149c29185250a2614bc2a3897b016e0294087817305920052007c01b0096017c04c8033005a0afc11d80e1025a02640158a61069a06bc03c85270a46144c29780b7014a003c042405f803602640198071005a29841a6818300de017c0e2823b0152038401589f280bf006c0c1803300e200b4037805f01c201a2036c9df0035017e0c1807100de29841a6896107da017c4ef82c280d300ac530834d00f2149c29185130a5e27f405b840703e1012e00d802d0066045c0068045000205544ef804b12c1017e03b85270a46171c297892b04de082c0f8404b87da026402581af059e05fc13d84171009012e1f6897b013229841a683570096017c0e2823b15d627c40a0405f80f2278c2938073064d012e07b82d5018e035422789d48067006c0068045000219ac00d8375006625ec06940338036012401b8a61005a06c4068841f000225841aa831501420264006804503062764019806f043e01fa019c3150002006c4b080a114c20d544ec8049006e00b40d880d10002003402284bd003600b412780e114c20a4c1e3814706920d8c2db82e502aa0adc088866d03220b7a016c01b14c20d74000401b805a006c006804500020fac019402d830600040258193005a258c1b6402d801a0114000802d05d6060c051860f00ee059c0aa851f0a6e0cea025c02d05d6000409681ca805b0004006804500960484261802c8097060c000801b052e0d7407a836d021a0b6426d845907b6119c0c183e50d2d00b649e801b00020034022816903060484005827d052e0d7407a836d06aa06dc4a2810d063e0cc44ec815d069203f411383630a0608a4344866d0cfe0614044867480370034022801b07fa00040db810d044e1324219821504fa03b403d804a8047117c043401b801a0784022400d8306008c00d8001001a03b4086802d0ce227e41758253026601f413e402d803600340768a0b0036043411382d905f600041a6835d06da094c09781b7005a15a454a402d8452105c2ae829b0519006e00682bd01320124000801b013203dc074802d00d2079c0638a93020100b604c80f714c2034c099835d01aa01f4080400d8002060c0498a61013200344c98069119600c4048839d0102017c15e81b114c211a421e82b9064618ba006ca6106ba026415e81b114c211a410d809d005a277c15e8183058601b4006402d826600b204ec2bd0306093c062806d84ce032c17d82390da100b6530834d005a01e429385c70aa6144c4e1802d017e01b413d40938306008c049896303620af40c1836d01ea094c0a982670146086c1154093844e0ad4049810d036e2a4c13e40938306008a043c12100f606da042cad90225020e20f83d680fb0f1c0f5407b88a60272039c5c71256155c0bf406f80de0b9c033824080df01bc1728119049d01be033811b03f501b620d81a7037501960af80a704dd0176046817c80b70a3c04682348097117c0904041882e112c4e9401d803e089a00ac39104690026297838a8003002404c81450012026400080d9003a00541bd801301ea0f441b6891f05ba01141f185f9009600e619380a705a100560048001003a00540c1816c802b0024000801d01b2026400984b3123e01141a28015096200e415a81f106660cdc0fc81fb03a2079c0718353064a011c13380aa80730e1401c835301520e4c2d285a90a6e14bc249838d036d00e6137815f021609ea00ac2d903e60b0c16882d5008e005200ec0d9012a291404a8105008a148400983d1074a029c00e40018002002201ac2e7061a0234188403381320b640468226800300040198023067200d40af8adf000900d60118013026a0094343834d07420012019c311014e051a011c099044e029c0ae4013860e029c2704005851e08d403e81748003000404c835b01320e041c183028003026c11986430132095c0198313000205e40a182b300a2) (ReplayFast.packedGroup 6 0xa8c1588045004600ec01f82fd007a00540168016807b008c11a806908a6038c346403b93b6008c25f82e100ca04e411b839d144d00e614f8012805b0124016403193b610dc21983ff007500b6011800d005a014402f8307031e114c11480428027004c00cc3fd006e0cba009c01307fa1052009c9db135e0ff41958055081e0e5c0ea801905060a84009402f806225da008c01112fa0164017824300d900be008897d00b2063c01e8047128a24ec02680390412054421c838509c203ac2c5832500be00bc0f68022808f004401182cf00d60b14259837b126601140f9829d01522954193401180220efc00640298672016a008c00d01ca25f400840278452113c11e85690ad6157428e89cf02c9004600883c3001900460068071004e00a401e802304ee011c28d854d0021011e0068057008e05f2013c00d004603a4063804f089e08a4013823d0ad215ac2ae851d139a0592038c00d0046014e0ef83aa80a300341734041850209fc020404980a6014200cc0530031007e024801e80c7018c00f4017802e007a01bc037003d00c6018801e80df025c00f406d8122007a030c107004501364ed804c8007000c011405993b60162024c04900c1018e0248062800b0014011406b80420b0a034c02104f10196010824c80bf0084120405b8042057a027c02101a9012e0108053009500ce00682c4804700cc027802300b500ce0068023867200ca00dc01b00450016002808280bb0014138401d800a007202dc00507a50166002850c80ab0014269400b800a002a026c0050099014600280a2809f00141084041800a08c201dc005043500e6002821c806b00141114033800a04fa00cc00503f9004e1b3836e800f087c002c013000200e42648045097e127c23080350066001400c88eb15e2001c01d81f103ce07ec0eb826700dd00ee04c801f008200ec1e14041806a02641d5801e8077004c00080390992011447580330132007c01d817d04de0c9402a403b94760eba01cc01308c22552019c013000200cc4758278806b26bc00940338132007c002801900ce07d429385130026118411a801903b2000431b815b008a066c0e381008027001400c8099003e00d40ec80010072148c009852f0202258c505803304f100e600280350002006416681e8802700d40cd81a7000a004c11a801903b2026400f802500d6149c28f851315ca05d419280470bae040c28440358132007c19c803b006a00e4270403b806a0164010815f0152026400f80e3000a0064033817d00020e1c0098025059a0dcc2938523054e171c297838b016a0d341328a0b02ae02ec022831302c20c1416f8217024900e604c801f000a009402f4035803201640e8402192c60002009c099026d001601a8021000a00f44bb8000800b02544978039000a025400c8013127608340228343014e13840cf81d10212055a01ac9db004301640a34019800200ec0bc809b00a216e45438a0d08fa052400c8021016208bc02d803503de068c5058403039217ac14480c1033900d6032803b08fa089450680a50b720dec01a8099003e01741928047009e0b84188830d05c6093c0698293008209742e5404f80ca016c01d847d044a28341a580a5006a2a1c26a82a702f20264027801e80cb016c01d847d045e2a1c1fe8ad6809f0094035805d064a011c027806900da01940cd8409020101b60cb840901e501a616782d5083a069c288820280cb133c035844b00821b3439185cb075a0c3a02ec17d024a05d40cf82d102ae01041a08aa880b700ec506834b016200d454384d5029211f42dc8179013602641228249033a03e4152805902fa04940ba84cf0dd60dc436f40598132008a027c32702fe1024063403b8002013c2308013006a026400f83e500760162027c001006a026400f83e5000a00ec19c8013006a049401f804e806b00d4000404b86da061a01ac03500f6026400f896301ea012c02d846300da289c1cc8a5708d20194022836b0755016e5048099009601ec00f80598672013e02e8038809701ec009403580f6004c03d803b009e29cc02c83c712c6026400f80e5006a03d4025807080b3016c163404f80b2022c0278155008a026403d814f01ea016401d801f00ee04541a58013000a03941e3868f06c605f4046803908c612fc4d784370d3601a412882c080ef0bcc04c801f06d2004c00280e5078e19dc34e83b10d1d013e0aa809900f6053c07a8285009e060405880db00ee11bc1b2405980f6026402c814f01ea026400f8013000a03941e3861c80b301640c0807b0132007c06b8013000a03941e3861d01f60a940e6405980f6043c088834b00b2001203dc09b02f20c6c000814907be068201dc09507d600ea03bc181153501c612082c3011a09ba02fc11b00f2174c4d2405985e60e9a011c339003f089c000802300be0bac16c800d023a09f402c8417003e248c15a807100f6094a038c01f000200344a5811c803f09f400f802300be0bac08682d900d6016403882b5070e01f4129899907da01dc350407d80e20ad401182d9082e017c175827d00f70e7c03bc32502b901c613e80010046003408e83df005a133c00f846700be0bac08682d9010601644b18a870292094c17983a30ab61ba4169804480b3007c0118071000201dc0ae8325001a0b6413e82270106047420b834906c6)) (q (ReplayFast.packedGroup 3 0x18c00f8355081a102c13a81f7000a0b441b1800300150016006835503ee25ec0178009000a001a005c009001a002c00a801d099e0f1426d802f0e321b743918195072e06645668034800f001c143805c801b0024008800d00a2017c015807500120044028800d00be00ac01b8033031e008c293832f12f60fb42ab80ea801300644ed80090042003c009804b0092117c1f2861d05220a3c1e2820e8013006401480190012145c506400993b6005c01280670672074405480790036148c1a680088037276c00b84a3067201840be4017828e0d8400d8050802701cc0188039097e004c2b88041097e12e44ed80130ae2) (ReplayFast.packedGroup 1 0x44bd80030052000c01180530006038c0028023067205f4013819e800b00241df8003806e0034037800900420054196832f12f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16909 : (runProg 6 (evenMask 217) (s16909,get4 s16909 0) p16909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h71 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6974 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1065 u22 22),(R u116 (R u98 Z2581 98) 116),Z4147⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7456 u99 99) u111 111),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u91 Z1380 91),(R u121 Z2979 121),Z4972⟩,⟨⟨Z628,(R (R Z7785 u99 99) u119 119),Z628,Z628⟩,Z1626,Z3309,Z5692⟩,⟨(R u71 Z761 71),(R u37 Z2281 37),Z3602,(R Z6619 u104 104)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7180 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1145 u85 85),Z2754,(R Z4747 u8 8)⟩,⟨⟨Z396,(R Z7533 u99 99),Z396,Z396⟩,(R u91 Z1428 91),(R u121 Z3138 121),Z5050⟩,⟨Z676,Z1656,Z3373,Z5833⟩,⟨Z827,(R (R Z2379 u102 102) u109 109),Z3694,(R Z6762 u119 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z7270 u104 104) u119 119),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R (R Z1227 u8 8) u22 22),Z2821,(R Z4827 u8 8)⟩,⟨⟨Z501,(R (R (R Z7607 u85 85) u104 104) u111 111),Z501,Z501⟩,Z1504,Z3199,Z5158⟩,⟨Z694,(R u37 Z1883 37),Z3449,(R Z5998 u104 104)⟩,⟨Z916,Z2439,Z3811,(R Z6804 u119 119)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z7371 u104 104),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 Z2898 116),(R Z4888 u8 8)⟩,⟨⟨(R u44 Z578 44),(R Z7666 u104 104),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1551,Z3268,(R Z5490 u22 22)⟩,⟨Z713,(R Z2166 u108 108),Z3522,(R Z6462 u104 104)⟩,⟨Z1003,(R (R (R Z2482 u104 104) u108 108) u111 111),Z3866,(R Z6857 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7001 u99 99) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1133,(R u116 Z2675 116),Z4395⟩,⟨⟨(R u71 Z334 71),(R (R Z7463 u104 104) u111 111),(R u71 Z334 71),(R u71 Z334 71)⟩,(R u91 Z1393 91),(R u57 (R u27 Z3012 27) 57),Z5004⟩,⟨⟨Z642,(R Z7805 u104 104),Z642,Z642⟩,Z1631,Z3317,Z5736⟩,⟨(R Z799 u8 8),Z2329,Z3619,Z6714⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7206 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1152,(R (R Z2776 u22 22) u38 38),(R Z4760 u8 8)⟩,⟨⟨(R u1 Z411 1),(R (R Z7541 u104 104) u111 111),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1455,Z3172,Z5077⟩,⟨Z680,(R u37 (R u1 Z1678 1) 37),Z3380,Z5848⟩,⟨(R u1 Z842 1),Z2389,Z3745,(R Z6780 u85 85)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7311 u99 99),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1236,Z2859,(R Z4847 u8 8)⟩,⟨⟨Z510,(R Z7634 u99 99),Z510,Z510⟩,(R Z1521 u22 22),Z3204,Z5177⟩,⟨Z701,(R u121 Z2093 121),Z3473,(R Z6072 u104 104)⟩,⟨Z932,Z2443,Z3817,(R Z6820 u99 99)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z7376 u104 104),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1329,(R u57 Z2916 57),Z4907⟩,⟨⟨Z596,(R Z7706 u104 104),Z596,Z596⟩,(R u27 Z1560 27),Z3272,(R Z5505 u22 22)⟩,⟨Z717,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3546,(R (R Z6569 u99 99) u104 104)⟩,⟨Z1021,(R u57 Z2490 57),Z3875,(R Z6862 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7007 u99 99) u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1137,(R u116 Z2695 116),(R Z4735 u8 8)⟩,⟨⟨(R u71 Z380 71),(R Z7474 u111 111),(R u71 Z380 71),(R u71 Z380 71)⟩,(R u27 Z1403 27),(R u121 (R u91 Z3040 91) 121),Z5032⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7810 u104 104) u111 111) u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1644,Z3325,Z5749⟩,⟨Z809,(R Z2353 u38 38),Z3658,(R Z6723 u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7229 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1196 u85 85) u119 119),Z2792,(R Z4777 u8 8)⟩,⟨⟨(R u65 Z443 65),(R (R Z7569 u85 85) u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1470,Z3178,(R Z5095 u22 22)⟩,⟨Z684,(R (R u98 (R Z1762 u97 97) 98) u100 100),Z3417,Z5869⟩,⟨Z883,Z2401,Z3750,(R Z6785 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7324 u85 85) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1241,Z2867,(R Z4873 u8 8)⟩,⟨⟨(R u91 Z546 91),(R (R Z7655 u99 99) u111 111),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1534,Z3234,(R Z5432 u22 22)⟩,⟨Z705,(R u44 Z2129 44),Z3493,(R Z6261 u104 104)⟩,⟨(R u27 Z941 27),(R u44 Z2448 44),Z3825,(R Z6831 u104 104)⟩⟩,⟨⟨⟨Z247,(R (R Z7414 u85 85) u99 99),Z247,Z247⟩,Z1355,(R u121 Z2945 121),Z4916⟩,⟨⟨Z608,(R Z7711 u104 104),Z608,Z608⟩,(R u91 Z1591 91),Z3277,Z5601⟩,⟨Z723,(R u44 (R u36 Z2231 36) 44),Z3564,(R Z6590 u99 99)⟩,⟨(R u116 Z1030 116),Z2559,(R Z4021 u8 8),(R Z6937 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7013 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1141,(R u37 Z2708 37),(R Z4742 u8 8)⟩,⟨⟨(R u71 Z385 71),(R Z7503 u99 99),(R u71 Z385 71),(R u71 Z385 71)⟩,(R u91 Z1424 91),Z3105,Z5039⟩,⟨⟨Z672,(R (R Z7817 u104 104) u119 119),Z672,Z672⟩,Z1651,Z3341,Z5819⟩,⟨Z822,Z2368,Z3668,Z6750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7262 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1210,(R (R Z2804 u102 102) u117 117),(R (R Z4806 u8 8) u22 22)⟩,⟨⟨Z482,(R (R Z7580 u85 85) u104 104),Z482,Z482⟩,(R Z1494 u85 85),Z3192,Z5126⟩,⟨Z688,(R u44 (R u36 Z1827 36) 44),Z3443,(R Z5993 u99 99)⟩,⟨(R Z906 u22 22),Z2435,Z3763,(R Z6793 u85 85)⟩⟩,⟨⟨⟨Z175,(R Z7344 u99 99),Z175,Z175⟩,(R u57 (R u27 Z1258 27) 57),Z2874,(R Z4883 u8 8)⟩,⟨⟨(R u91 Z558 91),(R Z7661 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1541,(R (R Z3263 u111 111) u119 119),(R Z5477 u22 22)⟩,⟨Z709,(R u98 Z2152 98),Z3509,(R Z6317 u104 104)⟩,⟨Z989,(R u44 Z2453 44),Z3854,(R (R Z6851 u99 99) u111 111)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z7435 u99 99),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u27 Z1363 27),(R u57 Z2953 57),(R Z4953 u22 22)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z7774 u99 99) u104 104) u119 119),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1614,Z3282,Z5637⟩,⟨(R u71 Z752 71),(R u44 (R u36 Z2240 36) 44),Z3589,(R (R Z6610 u104 104) u111 111)⟩,⟨(R u116 Z1034 116),(R u116 (R u98 Z2570 98) 116),Z4093,(R Z6951 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6983 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1066 u22 22),(R u116 (R u98 Z2583 98) 116),Z4163⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z7458 u99 99),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u91 Z1381 91),(R u121 Z2981 121),Z4984⟩,⟨⟨Z637,(R (R Z7788 u99 99) u111 111),Z637,Z637⟩,Z1628,Z3310,Z5725⟩,⟨Z777,(R u37 Z2284 37),Z3613,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7193 u99 99),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1147,Z2755,(R Z4748 u8 8)⟩,⟨⟨(R Z405 u104 104),(R (R Z7534 u99 99) u111 111),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u91 Z1429 91),(R u121 Z3144 121),Z5052⟩,⟨Z677,Z1658,Z3375,Z5834⟩,⟨Z829,(R (R Z2380 u102 102) u109 109),Z3696,(R Z6770 u99 99)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z7271 u104 104),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1229,Z2824,(R Z4836 u8 8)⟩,⟨⟨Z506,(R (R Z7609 u85 85) u104 104),Z506,Z506⟩,Z1507,Z3200,Z5165⟩,⟨Z698,(R u37 Z1885 37),Z3456,(R Z6000 u104 104)⟩,⟨Z921,(R u44 Z2440 44),Z3813,Z6805⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7372 u104 104) u111 111),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 (R u91 Z1296 91) 121),Z2900,(R Z4898 u8 8)⟩,⟨⟨(R u44 Z580 44),(R (R Z7697 u99 99) u104 104),(R u44 Z580 44),(R u44 Z580 44)⟩,Z1552,Z3269,(R Z5491 u22 22)⟩,⟨Z714,(R u44 Z2175 44),Z3524,(R Z6464 u104 104)⟩,⟨(R Z1011 u52 52),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3868,(R (R Z6858 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7003 u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1134,(R u116 Z2686 116),Z4539⟩,⟨⟨(R u103 (R u71 Z335 71) 103),(R Z7465 u104 104),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R u27 Z1395 27),(R u57 (R u27 Z3014 27) 57),Z5005⟩,⟨⟨Z643,(R (R Z7806 u104 104) u119 119),Z643,Z643⟩,Z1632,Z3319,Z5737⟩,⟨(R Z801 u8 8),Z2339,Z3620,Z6716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7207 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1163,(R (R Z2777 u22 22) u38 38),(R Z4761 u8 8)⟩,⟨⟨(R u1 Z415 1),(R Z7543 u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1456,Z3173,Z5081⟩,⟨Z681,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z3412,Z5849⟩,⟨(R u1 Z849 1),Z2392,Z3746,Z6781⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7312 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1237,Z2861,(R Z4852 u8 8)⟩,⟨⟨Z511,(R Z7635 u104 104),Z511,Z511⟩,(R Z1526 u22 22),Z3207,Z5191⟩,⟨Z702,(R u121 Z2106 121),Z3488,(R Z6204 u104 104)⟩,⟨Z933,Z2444,Z3820,(R Z6821 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7396,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1330,(R u57 Z2929 57),Z4908⟩,⟨⟨Z602,(R (R Z7707 u104 104) u111 111),Z602,Z602⟩,(R u91 Z1584 91),Z3273,(R Z5507 u22 22)⟩,⟨Z719,(R u44 (R u36 Z2225 36) 44),Z3547,(R (R Z6570 u99 99) u104 104)⟩,⟨(R u116 Z1022 116),(R u121 Z2523 121),Z3879,(R Z6872 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7008 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1138,(R u116 (R Z2697 u100 100) 116),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨(R u71 Z381 71),(R Z7477 u119 119),(R u71 Z381 71),(R u71 Z381 71)⟩,(R u91 Z1421 91),(R u121 (R u91 Z3041 91) 121),Z5033⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7811 u104 104) u111 111),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1646,Z3326,Z5750⟩,⟨Z815,(R Z2354 u38 38),Z3661,(R Z6729 u119 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7230 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1201,(R (R Z2800 u102 102) u117 117),(R Z4780 u8 8)⟩,⟨⟨Z459,(R (R Z7570 u85 85) u104 104),Z459,Z459⟩,Z1476,Z3180,Z5104⟩,⟨Z685,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3418,Z5870⟩,⟨Z898,(R Z2403 u39 39),Z3752,Z6787⟩⟩,⟨⟨⟨Z141,(R Z7334 u99 99),Z141,Z141⟩,Z1251,Z2868,(R Z4876 u8 8)⟩,⟨⟨(R u91 Z548 91),(R Z7657 u99 99),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1535,(R (R Z3258 u111 111) u119 119),(R Z5435 u22 22)⟩,⟨Z706,(R u44 Z2130 44),Z3495,(R Z6262 u104 104)⟩,⟨(R u27 Z945 27),Z2450,Z3833,(R Z6837 u119 119)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7415 u85 85) u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1356,(R u57 Z2947 57),Z4917⟩,⟨⟨Z612,(R (R Z7770 u99 99) u104 104),Z612,Z612⟩,(R u91 Z1592 91),Z3278,Z5628⟩,⟨Z724,(R u44 (R u36 Z2232 36) 44),Z3570,(R Z6606 u104 104)⟩,⟨(R u116 Z1031 116),(R (R Z2564 u34 34) u52 52),(R Z4023 u8 8),(R Z6938 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7014 u104 104) u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1142 u85 85),(R u37 Z2710 37),(R Z4743 u8 8)⟩,⟨⟨(R u71 Z387 71),(R Z7504 u104 104),(R u71 Z387 71),(R u71 Z387 71)⟩,(R u91 Z1425 91),(R u57 Z3106 57),Z5040⟩,⟨⟨Z673,(R Z7836 u111 111),Z673,Z673⟩,Z1652,Z3352,Z5820⟩,⟨Z823,Z2371,Z3670,(R Z6755 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7266 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R Z2805 u102 102),(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z484,(R (R (R Z7597 u85 85) u99 99) u104 104),Z484,Z484⟩,(R Z1495 u85 85),Z3193,Z5131⟩,⟨Z689,(R u44 (R u36 Z1836 36) 44),Z3445,(R Z5994 u99 99)⟩,⟨(R Z908 u22 22),(R u44 Z2436 44),Z3776,(R Z6797 u99 99)⟩⟩,⟨⟨⟨Z181,(R Z7345 u104 104),Z181,Z181⟩,(R u57 (R u27 Z1267 27) 57),Z2875,(R Z4885 u8 8)⟩,⟨⟨Z560,(R (R Z7662 u104 104) u111 111),Z560,Z560⟩,Z1543,Z3264,(R Z5481 u22 22)⟩,⟨Z710,(R u98 Z2160 98),Z3517,(R Z6319 u104 104)⟩,⟨Z992,(R u44 Z2454 44),Z3859,(R Z6853 u99 99)⟩⟩,⟨⟨⟨Z287,(R Z7436 u104 104),Z287,Z287⟩,(R u27 Z1377 27),(R u121 Z2973 121),(R Z4959 u22 22)⟩,⟨⟨(R Z616 u108 108),(R (R Z7775 u99 99) u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1620,Z3283,Z5647⟩,⟨Z753,(R u44 (R u36 Z2241 36) 44),Z3593,(R (R Z6611 u104 104) u111 111)⟩,⟨(R u116 Z1035 116),(R u98 Z2577 98),Z4107,(R (R Z6962 u85 85) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6984 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1067 u22 22),(R u98 Z2586 98),Z4175⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z7459 u99 99) u119 119),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1388 91),(R u121 Z2982 121),Z4997⟩,⟨⟨Z639,(R (R Z7794 u99 99) u119 119),Z639,Z639⟩,Z1629,Z3312,Z5734⟩,⟨Z780,(R u37 Z2285 37),Z3614,(R (R Z6622 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7194 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1148,Z2764,(R Z4749 u8 8)⟩,⟨⟨Z406,(R Z7536 u99 99),Z406,Z406⟩,(R u91 Z1430 91),Z3158,Z5053⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z3376,Z5842⟩,⟨Z830,(R Z2381 u102 102),Z3742,(R Z6771 u104 104)⟩⟩,⟨⟨⟨Z88,(R Z7298 u99 99),Z88,Z88⟩,Z1231,(R Z2829 u39 39),(R Z4838 u8 8)⟩,⟨⟨Z507,(R (R (R Z7610 u85 85) u104 104) u119 119),Z507,Z507⟩,Z1510,Z3201,Z5174⟩,⟨Z699,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3470,Z6018⟩,⟨Z927,(R u44 Z2441 44),Z3814,(R (R Z6809 u85 85) u99 99)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7374 u104 104),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1307,(R u116 Z2903 116),(R Z4900 u8 8)⟩,⟨⟨(R u44 Z583 44),(R (R Z7700 u99 99) u111 111),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u27 Z1554 27),Z3270,(R Z5493 u22 22)⟩,⟨Z715,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3525,(R Z6502 u104 104)⟩,⟨(R Z1013 u52 52),(R (R (R Z2486 u104 104) u108 108) u111 111),Z3873,(R Z6860 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7004 u99 99) u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1135,(R u116 Z2688 116),Z4671⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R (R Z7466 u104 104) u119 119),(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R u27 Z1398 27),(R u121 (R u91 Z3029 91) 121),Z5008⟩,⟨⟨(R Z665 u69 69),(R Z7807 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1635,Z3321,Z5747⟩,⟨(R Z803 u8 8),(R Z2350 u38 38),Z3644,(R Z6718 u85 85)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7218 u85 85) u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1180 71),(R (R Z2778 u22 22) u38 38),(R Z4764 u8 8)⟩,⟨⟨(R u65 Z437 65),(R (R Z7544 u104 104) u119 119),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1467,Z3174,Z5084⟩,⟨Z682,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z3413,Z5851⟩,⟨(R u65 Z866 65),Z2395,Z3747,Z6782⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7317,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1238,Z2862,(R Z4857 u8 8)⟩,⟨⟨(R u91 Z541 91),(R (R Z7652 u99 99) u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1531,Z3211,Z5309⟩,⟨Z703,Z2117,Z3489,(R Z6258 u99 99)⟩,⟨Z934,(R u44 Z2446 44),Z3823,(R Z6827 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7402 u99 99),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1350,(R u121 Z2931 121),Z4913⟩,⟨⟨Z603,(R Z7709 u104 104),Z603,Z603⟩,(R u91 Z1585 91),Z3274,Z5571⟩,⟨Z720,(R u44 Z2227 44),Z3550,(R (R Z6571 u99 99) u104 104)⟩,⟨(R u116 Z1025 116),Z2541,Z3880,(R Z6909 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7010 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1139,(R u116 (R Z2699 u100 100) 116),(R Z4738 u8 8)⟩,⟨⟨(R u71 Z382 71),(R (R Z7492 u85 85) u99 99),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u91 Z1422 91),(R Z3074 u52 52),Z5037⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7815 u104 104) u119 119),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1648,Z3327,Z5751⟩,⟨Z816,(R Z2355 u38 38),Z3663,Z6730⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7240 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1206,(R (R Z2802 u102 102) u117 117),(R Z4783 u8 8)⟩,⟨⟨Z480,(R Z7572 u85 85),Z480,Z480⟩,Z1477,Z3181,Z5111⟩,⟨Z686,(R Z1791 u39 39),Z3420,Z5871⟩,⟨(R Z904 u22 22),(R Z2404 u39 39),Z3756,(R Z6788 u111 111)⟩⟩,⟨⟨⟨Z149,(R Z7335 u104 104),Z149,Z149⟩,Z1252,Z2869,(R Z4879 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7658 u99 99) u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1539,(R Z3260 u111 111),(R Z5436 u22 22)⟩,⟨Z707,(R u98 Z2148 98),Z3496,(R Z6263 u104 104)⟩,⟨(R u91 Z971 91),Z2451,Z3835,(R (R Z6848 u99 99) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z7425 u99 99),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,Z1357,(R u57 Z2950 57),Z4929⟩,⟨⟨(R Z613 u108 108),(R (R (R Z7771 u99 99) u104 104) u111 111),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1597 91),Z3279,Z5634⟩,⟨Z728,(R u44 (R u36 Z2237 36) 44),Z3572,(R Z6608 u104 104)⟩,⟨Z1032,(R (R Z2565 u34 34) u52 52),(R Z4033 u8 8),(R Z6944 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7015 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1143 u85 85),(R u37 Z2716 37),(R Z4744 u8 8)⟩,⟨⟨Z390,(R Z7514 u104 104),Z390,Z390⟩,(R u91 Z1426 91),(R u57 Z3112 57),Z5041⟩,⟨Z674,Z1653,Z3353,Z5821⟩,⟨Z824,Z2374,Z3689,(R Z6756 u104 104)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z7267 u104 104) u111 111),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R Z1224 u8 8) u22 22),Z2813,(R (R Z4812 u8 8) u22 22)⟩,⟨⟨Z485,(R (R Z7599 u85 85) u99 99),Z485,Z485⟩,Z1500,Z3194,Z5141⟩,⟨Z690,(R (R u36 (R Z1841 u34 34) 36) u52 52),Z3446,(R Z5995 u99 99)⟩,⟨(R Z909 u22 22),Z2437,Z3786,(R Z6798 u104 104)⟩⟩,⟨⟨⟨Z184,(R (R Z7362 u99 99) u104 104),Z184,Z184⟩,(R u121 (R u91 Z1284 91) 121),Z2879,(R Z4886 u8 8)⟩,⟨⟨Z565,(R Z7664 u104 104),Z565,Z565⟩,Z1545,Z3265,(R Z5484 u22 22)⟩,⟨Z711,(R u98 Z2161 98),Z3519,(R Z6320 u104 104)⟩,⟨Z995,Z2455,Z3861,(R (R Z6854 u99 99) u119 119)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7453 u99 99) u104 104),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u91 Z1378 91),(R u121 Z2975 121),(R Z4962 u22 22)⟩,⟨⟨(R Z617 u108 108),(R (R Z7782 u99 99) u111 111),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1621,Z3284,Z5656⟩,⟨(R u71 Z755 71),(R u44 (R u36 Z2243 36) 44),Z3595,(R (R Z6612 u104 104) u111 111)⟩,⟨Z1036,(R u116 (R u98 Z2579 98) 116),Z4127,(R (R Z6963 u85 85) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6990 u119 119),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1132,(R Z2618 u52 52),(R Z4343 u22 22)⟩,⟨⟨(R u71 Z332 71),(R Z7462 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1390 91),(R u57 (R u27 Z3003 27) 57),Z4998⟩,⟨⟨Z640,(R (R Z7803 u104 104) u111 111),Z640,Z640⟩,Z1630,Z3313,Z5735⟩,⟨Z783,(R u37 Z2291 37),Z3615,(R (R Z6624 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7200 u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1150,(R Z2774 u38 38),(R Z4757 u8 8)⟩,⟨⟨(R u1 Z408 1),(R Z7540 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1447,Z3166,Z5074⟩,⟨Z679,(R u37 (R u1 Z1677 1) 37),Z3378,Z5847⟩,⟨(R u1 Z836 1),Z2388,Z3743,Z6779⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7299 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1232,(R Z2830 u39 39),(R Z4845 u8 8)⟩,⟨⟨Z508,(R (R Z7611 u85 85) u104 104),Z508,Z508⟩,Z1513,Z3203,Z5175⟩,⟨Z700,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3472,(R Z6070 u104 104)⟩,⟨Z931,(R u44 Z2442 44),Z3816,(R (R Z6810 u85 85) u104 104)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z7375 u104 104) u119 119),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1324,(R (R Z2909 u104 104) u119 119),(R Z4902 u8 8)⟩,⟨⟨Z592,(R Z7702 u99 99),Z592,Z592⟩,(R u27 Z1558 27),Z3271,(R Z5503 u22 22)⟩,⟨Z716,(R (R Z2219 u108 108) u111 111),Z3545,(R Z6504 u104 104)⟩,⟨(R Z1014 u52 52),(R (R Z2487 u104 104) u108 108),Z3874,(R (R Z6861 u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7006 u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1136,(R u116 (R Z2694 u100 100) 116),(R Z4733 u8 8)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z7467 u104 104),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R u27 Z1399 27),(R u121 (R u91 Z3038 91) 121),Z5029⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7809 u104 104) u111 111),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1640,Z3323,Z5748⟩,⟨Z807,(R Z2351 u38 38),Z3653,(R Z6722 u99 99)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7219 u85 85) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1182 71),(R (R Z2779 u22 22) u38 38),(R Z4776 u8 8)⟩,⟨⟨(R u65 Z441 65),(R Z7545 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1469,Z3175,(R Z5089 u22 22)⟩,⟨Z683,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z3415,Z5852⟩,⟨(R Z878 u85 85),Z2398,Z3749,(R Z6784 u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7323 u85 85) u99 99),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1240,Z2863,(R Z4872 u8 8)⟩,⟨⟨(R u91 Z544 91),(R Z7654 u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1533,Z3219,Z5402⟩,⟨Z704,(R u44 Z2118 44),Z3491,(R Z6260 u99 99)⟩,⟨Z935,(R u44 Z2447 44),Z3824,(R Z6830 u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z7403 u104 104),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,Z1354,(R u121 Z2940 121),Z4914⟩,⟨⟨Z605,(R (R Z7710 u104 104) u119 119),Z605,Z605⟩,(R u91 Z1590 91),Z3275,Z5591⟩,⟨Z721,(R u44 (R u36 Z2228 36) 44),Z3563,(R (R Z6572 u99 99) u104 104)⟩,⟨(R u116 Z1028 116),Z2548,Z3881,(R Z6924 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7011 u104 104) u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1140,(R u37 Z2703 37),(R Z4740 u8 8)⟩,⟨⟨(R u71 Z384 71),(R (R Z7493 u85 85) u104 104),(R u71 Z384 71),(R u71 Z384 71)⟩,(R u91 Z1423 91),(R Z3101 u108 108),Z5038⟩,⟨⟨Z671,(R Z7816 u104 104),Z671,Z671⟩,Z1649,Z3339,Z5752⟩,⟨Z821,Z2367,Z3666,Z6749⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z7257 u99 99) u104 104),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1208,(R (R Z2803 u102 102) u117 117),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z481,(R (R Z7579 u85 85) u99 99),Z481,Z481⟩,Z1483,Z3187,Z5120⟩,⟨Z687,(R u44 (R u36 Z1823 36) 44),Z3441,Z5872⟩,⟨(R Z905 u22 22),(R Z2407 u39 39),Z3757,(R Z6791 u119 119)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7337,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1253,Z2873,(R Z4882 u8 8)⟩,⟨⟨(R u91 Z557 91),(R Z7659 u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1540,(R (R Z3262 u111 111) u119 119),(R Z5460 u22 22)⟩,⟨Z708,Z2150,Z3508,(R Z6264 u104 104)⟩,⟨(R u91 Z973 91),(R u44 Z2452 44),Z3837,(R Z6850 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z7426 u104 104),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,Z1358,(R u57 Z2951 57),Z4930⟩,⟨⟨(R Z614 u108 108),(R (R Z7773 u99 99) u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1606,Z3281,Z5635⟩,⟨Z737,(R u44 (R u36 Z2238 36) 44),Z3574,(R (R Z6609 u104 104) u111 111)⟩,⟨(R u116 Z1033 116),(R (R Z2567 u34 34) u52 52),(R Z4035 u8 8),(R Z6950 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7025 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1144 u85 85),Z2753,(R Z4745 u8 8)⟩,⟨⟨Z393,(R (R Z7531 u99 99) u104 104),Z393,Z393⟩,(R u91 Z1427 91),(R u121 Z3132 121),Z5049⟩,⟨Z675,Z1654,Z3372,Z5832⟩,⟨Z825,(R (R Z2377 u102 102) u109 109),Z3690,Z6758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7269 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1225 u8 8) u22 22),Z2815,(R Z4826 u8 8)⟩,⟨⟨Z498,(R (R Z7606 u85 85) u104 104),Z498,Z498⟩,Z1501,Z3198,Z5144⟩,⟨Z691,(R u37 Z1882 37),Z3447,(R Z5996 u99 99)⟩,⟨Z910,Z2438,Z3810,Z6800⟩⟩,⟨⟨⟨Z188,(R Z7364 u99 99),Z188,Z188⟩,(R u121 (R u91 Z1293 91) 121),(R u116 Z2896 116),(R Z4887 u8 8)⟩,⟨⟨Z576,(R (R Z7665 u104 104) u119 119),Z576,Z576⟩,Z1549,Z3266,(R Z5487 u22 22)⟩,⟨Z712,(R u98 Z2163 98),Z3521,(R (R Z6416 u85 85) u99 99)⟩,⟨Z1001,Z2477,Z3863,(R Z6855 u99 99)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7455 u99 99),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u91 Z1379 91),(R u121 Z2976 121),Z4971⟩,⟨⟨Z618,(R Z7784 u99 99),Z618,Z618⟩,Z1622,Z3303,Z5689⟩,⟨(R u71 Z758 71),(R u37 Z2278 37),Z3598,(R Z6617 u104 104)⟩,⟨(R Z1063 u22 22),(R u116 Z2580 116),(R Z4131 u22 22),(R Z6973 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16909 ok16909)
