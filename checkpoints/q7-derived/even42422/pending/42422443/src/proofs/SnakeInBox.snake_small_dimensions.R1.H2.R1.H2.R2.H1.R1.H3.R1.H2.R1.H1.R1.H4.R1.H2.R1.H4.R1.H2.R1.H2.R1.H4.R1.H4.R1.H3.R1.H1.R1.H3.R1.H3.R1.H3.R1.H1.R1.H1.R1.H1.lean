import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 6936768489915630878746) (lf 57349)) (node (lf 99517145063587) (lf 6420223628153316507676) (lf 122060555403356) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 136352864600136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 8117306059743079727116) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812111379) (lf 3260753) (lf 8560172043696106668064) (lf 1812111379)) (node (lf 97318524477583) (lf 9150620974244193681436) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315628109) (lf 1153019920293822476) (lf 7315628109) (lf 7315628109)) (node (lf 110016824868412175078228012) (lf 9445804899425009385484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 102815008776339) (lf 878294296514854936) (lf 127554355527716) (lf 102815008776339)) (node (lf 1466519) (lf 136350717116456) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951382) (lf 1112485875990003748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 7231970431693979353102) (lf 1040503) (lf 1040503))) (node (node (lf 88521357582479) (lf 1008913531800387648) (lf 891820483728162884) (lf 88521357582479)) (node (lf 106115557187765) (lf 1144052852273938476) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 1112518865097424988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 87970862596116) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 8191237158922709663770) (lf 1409392645)) (node (lf 11745419427) (lf 1026906483658686492) (lf 9445804943405474496604) (lf 11745419427)) (node (lf 1026932878649893058) (lf 9298185957018279116896) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755017) (lf 7231970430594467725324) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 127554087092256) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 10603560990) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 16577052686) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538449985582) (lf 5903651735997144842254) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 8117450194722365145136) (lf 51129237069837)) (node (lf 8120639529) (lf 1116991671687872556) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 98418102501424) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 9445615749340171108366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 130855037943876) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9298023803242437673012) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 8190993956846249820172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 8117360107336654782484) (lf 2105473) (lf 2105473)))) (node (node (node (lf 122891) (lf 3359035) (lf 8707863086577828479002) (lf 122891)) (node (lf 101716705222821) (lf 7379535384781250838556) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 9298276031209849946212) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 891789697402585100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080579607) (lf 3162479) (lf 9445804910420125663264) (lf 2080579607)) (node (lf 1482931) (lf 1008898681950535720) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 16577101844) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 6936696425724523053070) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682651) (lf 878300894658461736) (lf 120958090969136) (lf 121506840682651)) (node (lf 12819341499) (lf 1008916274136809516) (lf 12819341499) (lf 12819341499)) (node (lf 121510733455517) (lf 135802840023108) (lf 121510733455517) (lf 121510733455517)) (node (lf 9372081034554964132026) (lf 122055320911886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910173) (lf 15435874315) (lf 1062958370958999622) (lf 106113677910173)) (node (lf 12819226783) (lf 8486457139288823463994) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 8559955859918876213260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002305) (lf 999880487445594132) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13825720463) (lf 3342661) (lf 96767761055776) (lf 13825720463)) (node (lf 33538393350181) (lf 9298113862040845713436) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794253) (lf 806241099718197260) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 127552744914956) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929301) (lf 3187075) (lf 107763145932836) (lf 88520954929301)) (node (lf 6936804533563976614036) (lf 9150422822457658785832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 891811143248035872) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 8117306060842591354894) (lf 8389566517) (lf 8389566517))) (node (node (lf 6936696433977169445004) (lf 878307492533633076) (lf 8781532987974186729532) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 1035951066443415596) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 135804584968272) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 9445777878926756741134) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351843) (lf 1026904284635430936) (lf 14898937936) (lf 1351843)) (node (lf 141300197744817) (lf 9371954901322555981888) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132901) (lf 7231844329804901122060) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 9445732846229017837588) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3424537) (lf 96767358402586) (lf 90119)) (node (lf 98967322140834) (lf 8412471988117571960860) (lf 140752253354076) (lf 98967322140834)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 8781388846397831544844) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3539285) (lf 8117459193125526880288) (lf 10403111059)) (node (lf 131403519221903) (lf 9298275991627431346204) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 693632411363393550) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 6493920524759159963662) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 981886983952629915) (lf 954870333587488792) (lf 8191345250811324891172) (lf 981886983952629915)) (node (lf 1368215) (lf 1026916379263352876) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 1112497970618089508) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 8117414147233648443406) (lf 2089207) (lf 2089207))) (node (node (lf 122608365609119) (lf 1135014321366990912) (lf 9445624786226239815748) (lf 122608365609119)) (node (lf 139100906021045) (lf 9298113871936450363438) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 1153051258992459884) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985919) (lf 8707583860102396117012) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630683653) (lf 3506473) (lf 10335420442) (lf 4630683653)) (node (lf 1384489) (lf 1134992876326191132) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 136354475212896) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 8191201122429109239820) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108257235091) (lf 3375461) (lf 8191345248612301635616) (lf 117108257235091)) (node (lf 4362477613) (lf 8264952079822667284510) (lf 4362477613) (lf 4362477613)) (node (lf 7449731087) (lf 1044933529370951694) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 7231817309306648477710) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521685) (lf 13087506460) (lf 8781532981377116962864) (lf 51129505521685)) (node (lf 12416622745) (lf 954865381221548076) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605853) (lf 1112510066051481648) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 8191246159524894654478) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 1026943873429831776) (lf 8707854102468317904964) (lf 35736342749209)) (node (lf 8523358271) (lf 9298113875234985246772) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490593) (lf 9445372553860781031436) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808609) (lf 8117414150532183326740) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 81000834017453136196747268) (lf 3522875) (lf 6936714450018637217824) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 9150422815860589019164) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 8560181039900245147660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3309935) (lf 96768029491236) (lf 10671562903)) (node (lf 1482805) (lf 1116985074618040360) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1112518860265586708) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8117288046444081840142) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 13087604776) (lf 130853695766576) (lf 103914386186381)) (node (lf 16845873339) (lf 1117002666804314156) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218701) (lf 1112510067393658948) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492541) (lf 140747018862606) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 122059079008326) (lf 123708011454623)) (node (lf 35738221944865) (lf 9298167921729048674362) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930430971941) (lf 6493947545257412608012) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751809) (lf 1153002877057892372) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2214715405) (lf 3260743) (lf 8707655924293503942688) (lf 2214715405)) (node (lf 59927477755949) (lf 9371909845535072895004) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 882803942651101196) (lf 1925327) (lf 1925327)) (node (lf 1958123) (lf 8191345237617185357836) (lf 1958123) (lf 1958123))) (node (node (lf 12416393365) (lf 3416479) (lf 891802891542118436) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 116559507521576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 16577200160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 8781388847497343172622) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414155484147122316) (lf 1026927929504596020) (lf 8560181066288524214332) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 1144037459110920236) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 135805524607056) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224522429) (lf 6936669407425293664276) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1859747) (lf 123155503644696) (lf 17180917840) (lf 1859747)) (node (lf 141300197728441) (lf 136352327729216) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079461) (lf 8117288045344570212364) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 7305631313796454940698) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 7231970438291049119770) (lf 286731)) (node (lf 125356406538405) (lf 9297915703657241051164) (lf 140752387571806) (lf 125356406538405)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7305703363693911605260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3195229) (lf 990879885126402080) (lf 1220629)) (node (lf 16040583343) (lf 7822176178857304195102) (lf 16040583343) (lf 16040583343)) (node (lf 15906480269) (lf 806241099852414990) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598604) (lf 666610815545278478) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143888236565) (lf 1135014318682636312) (lf 8707908128071660404772) (lf 18143888236565)) (node (lf 4362543157) (lf 1135002771930857516) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 1112516662316040228) (lf 6376087579) (lf 6376087579)) (node (lf 70926621024313) (lf 7305793436785970806798) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 122606218076303) (lf 1135017070347386952) (lf 1044942872669454404) (lf 122606218076303)) (node (lf 139101174472861) (lf 138550143057966) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 6051171644292049518604) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 90169885884436) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 1062934181703188506) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 95667980976156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98531217821735768159698950) (lf 9372063005305799114848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 882782498147827724) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525703317) (lf 3228009) (lf 9445723845626832846880) (lf 117108525703317)) (node (lf 105564995961000) (lf 109961766567966) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040845519) (lf 1153057303823384590) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8117261024846317568014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537050976269) (lf 878294296917508126) (lf 8191246178216592326704) (lf 33537050976269)) (node (lf 16711688377) (lf 1135009369000722476) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 1112518862144634928) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 9530114062) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830105) (lf 1117015865977405536) (lf 8781650085962545086532) (lf 2214830105)) (node (lf 8523341855) (lf 125356405981236) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564941984) (lf 6493920523659648335884) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 8117450179329202356244) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13691486349) (lf 3440961) (lf 90170691190816) (lf 13691486349)) (node (lf 15637815465) (lf 8265042150715703230492) (lf 15637815465) (lf 15637815465)) (node (lf 745549) (lf 806222408020246540) (lf 745549) (lf 745549)) (node (lf 1117020816129196200) (lf 990868890010124300) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429708439) (lf 3252619) (lf 8707655926492527198244) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 8264925063722461151272) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879364) (lf 16577151002) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 8781370833098833657870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682645) (lf 123158389325868) (lf 8707854091473201627184) (lf 121506840682645)) (node (lf 16845856923) (lf 1026937269984591916) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 1112518863486812228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658288700) (lf 8781641049076476379150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454617) (lf 17047249022) (lf 140750776959046) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 9298194943326812946490) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307766132963) (lf 693631313797922828) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564759124410560) (lf 130851816718356) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 5436088335) (lf 3195211) (lf 8117414157129253093408) (lf 5436088335)) (node (lf 59926403915789) (lf 9150593952646429409308) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173398220994) (lf 9395658764) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792478821) (lf 9445723834631716569100) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 32437673631771) (lf 3359103) (lf 990882084149657636) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 125355600674856) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653250196) (lf 1044933530578911264) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549861) (lf 7305703364793423233038) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 1144021519816441908) (lf 127555966140476) (lf 52229017165851)) (node (lf 35738221912093) (lf 1135032458745249836) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 16577708126) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 84672327663636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528357437477) (lf 6198817663272125448220) (lf 1044957166320730192) (lf 55528357437477)) (node (lf 106115288670369) (lf 116561655005256) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229092) (lf 8781370831999322030092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 8560009910810986151962) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 7305793443383040573466) (lf 1335443)) (node (lf 6912598055) (lf 864776894657429532) (lf 9445732885811436437596) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 9298167937122211463254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8191147079233580695564) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3342685) (lf 1071944679627030560) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 954849988058644510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376005711) (lf 882803942785318926) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 8559955861018387841038) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 15944730714125) (lf 878300893853155356) (lf 8707709976285125509168) (lf 15944730714125)) (node (lf 4362543145) (lf 1008905279020367916) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 882803945067020336) (lf 14832853147) (lf 14832853147)) (node (lf 13872496543863466164280) (lf 8191237152325639897102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191075032088930599054) (lf 1026937269984591883) (lf 120959433146436) (lf 8191075032088930599054)) (node (lf 9298023808194401697948) (lf 9297996781644673400884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 7305550241306580729868) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106302) (lf 7231916391796985692180) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1638568) (lf 3359031) (lf 127553684439066) (lf 1638568)) (node (lf 11342766245) (lf 7084360458003596869660) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789314) (lf 9298194966416557129828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608659657) (lf 8560172032700990390284) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 954862087250813074) (lf 3244397) (lf 9445732852826087604256) (lf 954862087250813074)) (node (lf 12886352040) (lf 9298167906335885885470) (lf 12886352040) (lf 12886352040)) (node (lf 6510223437) (lf 1112496870032703508) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 8781343811501069385742) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736280076) (lf 1008913529518686238) (lf 999895880608383024) (lf 85837127663781805736280076)) (node (lf 9150449853405299277976) (lf 1116998268757737516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121517887267174711324) (lf 1112510066856788028) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816747) (lf 1062927584633421838) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362346521) (lf 15301640259) (lf 9445795923012080205892) (lf 4362346521)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421270592) (lf 108861583835156) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 3154239495) (lf 3195205) (lf 8707601881097975398432) (lf 3154239495)) (node (lf 15704899746) (lf 8265096193911231774748) (lf 15704899746) (lf 15704899746)) (node (lf 876635) (lf 1112473779751305228) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 1071933684510752780) (lf 7449960547) (lf 7449960547))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 8191201135623248773156) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 9371729708147047514152) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 1112485875721568288) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 7231862345302922264590) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386137229) (lf 136352529055788) (lf 7305793462074738245692) (lf 103914386137229)) (node (lf 35738222026797) (lf 1008923970718318636) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 1466448) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180253) (lf 8781650056275731136526) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453079192) (lf 85772107743256) (lf 8707908146763358076998) (lf 1008911880453079192)) (node (lf 106115691421873) (lf 9298276008120105762874) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681061) (lf 8559982881516640485388) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157563659344150720) (lf 8707854076080038838292) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 5436219405) (lf 3342667) (lf 882793493264105504) (lf 5436219405)) (node (lf 11879702695) (lf 125354795368476) (lf 11879702695) (lf 11879702695)) (node (lf 5436448781) (lf 999897532962947084) (lf 5436448781) (lf 5436448781)) (node (lf 13429788191944845590604) (lf 8707908114877520871436) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87421711769747) (lf 3539327) (lf 1071946878650286116) (lf 87421711769747)) (node (lf 1515671) (lf 126455112319016) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 1071955128343183392) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 8191147080333092323342) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 1116999922454822970) (lf 8560280145480326545468) (lf 88521357615255)) (node (lf 68723570810925) (lf 16912449580) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 16577822828) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513899808129212) (lf 6936696429023057936404) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608610) (lf 86871887822876) (lf 1071984262045827152) (lf 88255274414894044227608610)) (node (lf 7121298999747529801888) (lf 8486529204579442917448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041038983332) (lf 7231862344203410636812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326223) (lf 738675006653104154) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 7231916395095520575514) (lf 155653)) (node (lf 125905424130211) (lf 6862945485923151052828) (lf 127558113624156) (lf 125905424130211)) (node (lf 9445602263833815416992) (lf 138551887888456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 8191093036038052151308) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3293521) (lf 8707745996286051516448) (lf 10134659219)) (node (lf 131403519221927) (lf 136349911810076) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755149) (lf 1153057303689166860) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944442740780) (lf 5682263785514463297550) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 120409073901723) (lf 878300893584719896) (lf 129753378816036) (lf 120409073901723)) (node (lf 1564839) (lf 138549740404776) (lf 1564839) (lf 1564839)) (node (lf 1108003719927611542) (lf 882803944261713956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 7305757407988951777294) (lf 974951) (lf 974951))) (node (node (lf 122606352326807) (lf 1035935129564659776) (lf 108864805060676) (lf 122606352326807)) (node (lf 106115557187741) (lf 105564793733166) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 1153042462899437660) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 8117288049742616723476) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8781532969282489057306) (lf 2483134469)) (node (lf 15503515811) (lf 1035913683047645212) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276696404162) (lf 126458870415456) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500754985) (lf 7305757406889440149516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 129753110380576) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 1116979577059901470) (lf 3288719401) (lf 3288719401)) (node (lf 5302181903) (lf 990890333842407438) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538181550126) (lf 6051225688587089690638) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 51131384569883) (lf 1008913529384468508) (lf 8191237171017337569328) (lf 51131384569883)) (node (lf 8120639513) (lf 1135006070465789996) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 135801497845808) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 891790796914212878) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1318945) (lf 14362894422) (lf 140750642741316) (lf 1318945)) (node (lf 4362592315) (lf 8412616116499787612212) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976316379168) (lf 8559928838321111941132) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023841401) (lf 8781442893991406600212) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 221195) (lf 3391803) (lf 9445732849527552720922) (lf 221195)) (node (lf 11879653541) (lf 7822257242551085383708) (lf 11879653541) (lf 11879653541)) (node (lf 57729796874311) (lf 9372063007504822370404) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 108861046964236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838675991) (lf 3211631) (lf 6936768495413189017636) (lf 5838675991)) (node (lf 1532083) (lf 1026913080728453160) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 990890334245060628) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7231844330904412749838) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 878304193193394216) (lf 122057602613296) (lf 86322065875085)) (node (lf 105016045559963) (lf 1026930672914726956) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 13154803780) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 127552879132686) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954589) (lf 15436636262) (lf 1071965570347958342) (lf 123705863954589)) (node (lf 17114325167) (lf 116560715481146) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8707529812508821061644) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1044916484390387732) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13825851535) (lf 3162439) (lf 8117360113933724549152) (lf 13825851535)) (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925325) (lf 1112485874379390988) (lf 1925325) (lf 1925325)) (node (lf 1941739) (lf 129751768203276) (lf 1941739) (lf 1941739))) (node (node (lf 10268893333) (lf 3219847) (lf 8117450188125295378468) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 9297996775047603634216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 1112497970349654048) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 8191093037137563779086) (lf 7852564565) (lf 7852564565))) (node (node (lf 8117288054694580748428) (lf 954870335466537012) (lf 9445615774628938547260) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 15033172012) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 127555362160720) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 9445804900524521013262) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235063971) (lf 10200907800) (lf 15570108496) (lf 15235063971)) (node (lf 141300197744801) (lf 125357211287616) (lf 141300197744801) (lf 141300197744801)) (node (lf 134705812644037) (lf 7305631306099873546252) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326211) (lf 9445777882225291624468) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 8117360110635189665818) (lf 155655)) (node (lf 125355601207458) (lf 8486258964412544385052) (lf 127558247841886) (lf 125355601207458)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 9445471633052583362572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3359063) (lf 8707755003485306273824) (lf 14161207443)) (node (lf 11745419407) (lf 9372062967922403770396) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 806232303759261710) (lf 13758931085) (lf 13758931085)) (node (lf 138554371817700) (lf 6936642382528994508814) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 981886983818403986) (lf 1008913529116033048) (lf 8707854084876131860516) (lf 981886983818403986)) (node (lf 2023591) (lf 1035923578652311596) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 98417297195044) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8560136005003482988558) (lf 2023655) (lf 2023655))) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 13153992772) (lf 87421577519247)) (node (lf 139100906021021) (lf 8486511175887282241582) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1153057310265835630) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 8781370836397368541204) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 990876586591518746) (lf 4630814725)) (node (lf 57727649128485) (lf 6862972507520915324956) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768226848834) (lf 138553498501216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731139051561) (lf 8560136003903971360780) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339626131) (lf 3457381) (lf 8560280130087163756576) (lf 99516339626131)) (node (lf 4362477609) (lf 102265185058846) (lf 4362477609) (lf 4362477609)) (node (lf 14966972615) (lf 1112516660839645198) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 7305604285601620901902) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 33537319477261) (lf 1116999920441557020) (lf 891809488611885104) (lf 33537319477261)) (node (lf 16711622837) (lf 1008908577555300396) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 1112511165563125808) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 8560181040999756775438) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793625) (lf 15033171979) (lf 9445723865418042146884) (lf 53328528793625)) (node (lf 4228341807) (lf 8486511179185817124916) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474209) (lf 5682263784414951669772) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 8560136008302017871892) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1278093) (lf 3309885) (lf 7231862355198526914592) (lf 1278093)) (node (lf 15637749925) (lf 105563585773596) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 138555109113976) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 8781541968785162420236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429659287) (lf 3482023) (lf 8117360116132747804708) (lf 14429659287)) (node (lf 33538661720085) (lf 1134999473395957800) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 806232304564568090) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 8191075022739054264334) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 140749300564016) (lf 121508719730843)) (node (lf 138001394393243) (lf 1135017065582231596) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 1112511166905303108) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 8191345238716696985614) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677893785) (lf 16644595832) (lf 127556637229126) (lf 106113677893785)) (node (lf 70922862567473) (lf 8486529196882861523002) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731139018789) (lf 6936669403027247153164) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224555201) (lf 120956211920916) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 3288457229) (lf 3293511) (lf 8781442900588476366880) (lf 3288457229)) (node (lf 59926672416781) (lf 8412724189696705167388) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794243) (lf 1112496869495832588) (lf 1794243) (lf 1794243)) (node (lf 1925347) (lf 8560280119092047478796) (lf 1925347) (lf 1925347))) (node (node (lf 12416458905) (lf 3441021) (lf 108862657576996) (lf 12416458905)) (node (lf 466983) (lf 9298113868637915480104) (lf 466983) (lf 466983)) (node (lf 1098999269653364884) (lf 990890335050367008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 9445471634152094990350) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414157133615890572) (lf 13087703092) (lf 12617121852) (lf 8117414157133615890572)) (node (lf 35738221977645) (lf 1035953265466703916) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 135805658841168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 7231817312605183361044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 125354526933016) (lf 999920069864292432) (lf 1351717)) (node (lf 106115557105825) (lf 138551351017536) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497435301) (lf 8191075021639542636556) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 720660608143589402) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 8117414153830718210074) (lf 286739)) (node (lf 1368103) (lf 783712100156801052) (lf 129757942218856) (lf 1368103)) (node (lf 55531042054213) (lf 138552693194836) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 792710505600253964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29139004497941) (lf 3244381) (lf 999887084515360800) (lf 29139004497941)) (node (lf 16040452239) (lf 9150341752166807830558) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 1112485874513608718) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 138554371768524) (lf 81373390077966) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 18143888236557) (lf 878288799225069596) (lf 8781695104366632828964) (lf 18143888236557)) (node (lf 3825639465) (lf 837768490630152236) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 1062947929356861476) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259515496) (lf 882783597659455502) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 122606218043535) (lf 1144024269602144328) (lf 1062957271447371844) (lf 122606218043535)) (node (lf 139100905971869) (lf 139649654702126) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329681) (lf 6493893502061884063756) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824383) (lf 8117306064141126238228) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13490266265) (lf 3473717) (lf 1153006175592775706) (lf 13490266265)) (node (lf 10920940896786848227366) (lf 9150368772665060474908) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023060679) (lf 9372081019704308629600) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 107761535320076) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136316053) (lf 3309929) (lf 8560289137286418513952) (lf 117110136316053)) (node (lf 11879694504) (lf 116558836432926) (lf 11879694504) (lf 11879694504)) (node (lf 14966972559) (lf 806232304161914900) (lf 14966972559) (lf 14966972559)) (node (lf 958547) (lf 8191048001141289992206) (lf 958547) (lf 958547))) (node (node (lf 51129237020685) (lf 878300893987373086) (lf 8560181059691454447664) (lf 51129237020685)) (node (lf 12416524441) (lf 1008911876090232876) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726983244) (lf 882808893070671932) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599019) (lf 990869989521752078) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342732825) (lf 1135030264486920288) (lf 9445732872617296904260) (lf 35736342732825)) (node (lf 12953575611) (lf 9298185932829023305780) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668512) (lf 6936642381429482881036) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889394241) (lf 8191237155624174780436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13691486349) (lf 3522881) (lf 8117306070738196004896) (lf 13691486349)) (node (lf 15637881001) (lf 8412616103305648078876) (lf 15637881001) (lf 15637881001)) (node (lf 876621) (lf 1112467182681440268) (lf 876621) (lf 876621)) (node (lf 1117020815994978472) (lf 999876089399083020) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 963857191877664914) (lf 3375481) (lf 7231970443788607258660) (lf 963857191877664914)) (node (lf 103916265447589) (lf 8412499016312405999656) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 806234503990509600) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 9445453619753585475598) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638221) (lf 125357412614188) (lf 8560289146082511536176) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 14227767340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 1071964475467087940) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 9445723835731228196878) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 864779649745649816) (lf 1135043458626453624) (lf 8560280150977884684358) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 136351925076026) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108474425541) (lf 84671790792716) (lf 128108474425541) (lf 128108474425541)) (node (lf 9482770506747171569856) (lf 140747421515796) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 5436219407) (lf 3244363) (lf 8560136014899087638560) (lf 5436219407)) (node (lf 59927477723149) (lf 9298167905236374257692) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436448837) (lf 12013633548) (lf 5436448837) (lf 5436448837)) (node (lf 59930565189677) (lf 8560289126291302236172) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590831888008332066826) (lf 3383707) (lf 999889283538616356) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 9150611973642008690728) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 1112516662047604768) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 792711605111881742) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 954870335869190202) (lf 129754989428796) (lf 52229017165839)) (node (lf 68723839311917) (lf 15435874348) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 15570722920) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 8117261028144852451348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894308389) (lf 7895918118056491204636) (lf 1071978764487606352) (lf 55528894308389)) (node (lf 141300197695665) (lf 117661166649416) (lf 141300197695665) (lf 141300197695665)) (node (lf 8707908163813707907236) (lf 9445453618654073847820) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 8781370839695903424538) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 882790194729222170) (lf 1597587)) (node (lf 11342766243) (lf 900805692213264412) (lf 8707908158857985982556) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 126458199326806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755045) (lf 8560081960708442816524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 1153009474127659040) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 963857187447603230) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 98415820800014) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 8707529813608332689422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537051025429) (lf 878304192388087836) (lf 7305793455477668479024) (lf 33537051025429)) (node (lf 4362543129) (lf 1026919677798285356) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 1112496871911751728) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 8560172033800502018062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843104918) (lf 14228676692) (lf 122058944790596) (lf 8191210140627843104918)) (node (lf 1135012671898730652) (lf 7822284277342989189172) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555735073) (lf 639588118269378572) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099733975230) (lf 7305703368091958116372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13423149208) (lf 3408183) (lf 129752707727386) (lf 13423149208)) (node (lf 128104447402149) (lf 98966515908636) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865442498) (lf 9371981942711529554020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608659625) (lf 8707745985290935238668) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 954862087519248530) (lf 3260781) (lf 8707908125872637149216) (lf 954862087519248530)) (node (lf 434227) (lf 138549069316126) (lf 434227) (lf 434227)) (node (lf 6510223433) (lf 98416223453204) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 9445426598155821203470) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397525) (lf 13087522846) (lf 1044931877553176624) (lf 88521223397525)) (node (lf 1531963) (lf 1135012667535654956) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715324264476) (lf 1062952878165819452) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816731) (lf 1071934784022380558) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509830169) (lf 15302418532) (lf 13288210502) (lf 6509830169)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 81373255860236) (lf 15772459235) (lf 15772459235)) (node (lf 14167680482238152835136) (lf 8117459186528457113620) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 3154370575) (lf 3227973) (lf 8781388857392947822624) (lf 3154370575)) (node (lf 15704998062) (lf 8412670146501176623132) (lf 15704998062) (lf 15704998062)) (node (lf 99740291233317385855844362) (lf 806232303625043980) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8255299691) (lf 1152998479011381260) (lf 8255299691) (lf 8255299691))) (node (node (lf 1261038683667218452) (lf 3473785) (lf 8707709969688055742500) (lf 1261038683667218452)) (node (lf 134702859460773) (lf 7822257249148155150376) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785941) (lf 846775146974248992) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 7305649321597894688782) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572181645) (lf 138551552344108) (lf 107764756545596) (lf 121506572181645)) (node (lf 35738222026781) (lf 14362001452) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 2023504) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 9445732842930482954254) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453062808) (lf 711652306961285144) (lf 8781695123058330501190) (lf 1008911880453062808)) (node (lf 106115691421857) (lf 123158187999296) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 6051252709085342334988) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162371) (lf 8781641052375011262484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5436219425) (lf 3178833) (lf 107762877497376) (lf 5436219425)) (node (lf 12819243183) (lf 9150611967044938924060) (lf 12819243183) (lf 12819243183)) (node (lf 6241755205) (lf 1112511163147206668) (lf 6241755205) (lf 6241755205)) (node (lf 13429788191944845590572) (lf 8781695091172493295628) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 102815008792731) (lf 3211649) (lf 1153011673150914596) (lf 102815008792731)) (node (lf 2023609) (lf 9150620980841263448104) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 1112519960582537248) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 8560081961807954444302) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615247) (lf 1135014320964337722) (lf 8707854098070271393852) (lf 88521357615247)) (node (lf 68723570810909) (lf 17046683692) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245099679) (lf 16577839214) (lf 122610245099679) (lf 122610245099679)) (node (lf 9335178535360133824700) (lf 7231844334202947633172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 9150296715071022415900) (lf 1153049056546455632) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 125357748158536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 90170288537626) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 7305703371390492999706) (lf 286725)) (node (lf 125906229436579) (lf 7822176177757792567324) (lf 129757136912476) (lf 125906229436579)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 8560027917512914272268) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094675) (lf 3391829) (lf 8781532972581023940640) (lf 10403094675)) (node (lf 105015240155279) (lf 138548935098396) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315496973) (lf 806225706689396750) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639781) (lf 5903624714399380570126) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 837756402579759250) (lf 878304192119652376) (lf 130852890460196) (lf 837756402579759250)) (node (lf 1564823) (lf 900815587817930796) (lf 1564823) (lf 1564823)) (node (lf 1108007568553853078) (lf 882795694904606756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 846754800640425998) (lf 974935) (lf 974935))) (node (node (lf 105014166282383) (lf 13087801408) (lf 8560181070686570725444) (lf 105014166282383)) (node (lf 139101174472891) (lf 8265096203806836424750) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 1153057309057876060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 8191075026037589147668) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 9445615755937240875034) (lf 4630618117)) (node (lf 15503581351) (lf 10469343260) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839618) (lf 9298194964217533874272) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273269289) (lf 103363488743436) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321931657363) (lf 3490145) (lf 130852622024736) (lf 86321931657363)) (node (lf 4362477615) (lf 1134993975837818910) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 1112510063769780238) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 6493947546356924235790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 1026927927893983260) (lf 8560172052492199690288) (lf 18143888187405)) (node (lf 12953526453) (lf 864793387331960876) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 12013928496) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 108861181181966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022470681) (lf 1117010368419266646) (lf 8191345268403510935620) (lf 18144022470681)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 8707502790911056789516) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 7231970434992514236436) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1155085) (lf 3440955) (lf 9445777885523826507802) (lf 1155085)) (node (lf 128104984289445) (lf 8412553052910864777244) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 8117459182130410602508) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838725143) (lf 3260783) (lf 7231916400593078714404) (lf 5838725143)) (node (lf 1466531) (lf 1035920280117411880) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 1112510064172433428) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 720654011073822734) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 954870334661230632) (lf 127555160834096) (lf 103914386186389)) (node (lf 138001528627387) (lf 1035937872303685676) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218709) (lf 16577495108) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607277) (lf 129751902421006) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677910169) (lf 1117019164512288870) (lf 1153030364848586822) (lf 106113677910169)) (node (lf 17114325151) (lf 9150539925943575281722) (lf 17114325151) (lf 17114325151)) (node (lf 59930430972003) (lf 9445399575458545303564) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358772929) (lf 1062930883168305172) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 113261375897743) (lf 3211591) (lf 8191147090228696973344) (lf 113261375897743)) (node (lf 59926672416805) (lf 8265105201110486532124) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695939) (lf 846775145632071692) (lf 1695939) (lf 1695939)) (node (lf 16040943843) (lf 130851279847436) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780631) (lf 3375485) (lf 8191237164420267802660) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 109962437656616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 98417028759584) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 8560027918612425900046) (lf 7852564533) (lf 7852564533))) (node (node (lf 8117414157133615939732) (lf 963877534721294388) (lf 108864268189756) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 1117015860944044076) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 135805256138832) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653533) (lf 5903651739295679725588) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1116976278525018136) (lf 15838576720) (lf 1368227)) (node (lf 106115557171377) (lf 9298185939426093072448) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 720652911562194956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 6051252716781923729434) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3522841) (lf 8191147086930162090010) (lf 286727)) (node (lf 1026919682362613922) (lf 92369446043676) (lf 129757271130206) (lf 1026919682362613922)) (node (lf 1728707) (lf 9298185950421209350228) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 6936768482219049484300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3490135) (lf 8781541979780278698016) (lf 14161240211)) (node (lf 16040452263) (lf 9372080982320913285148) (lf 16040452263) (lf 16040452263)) (node (lf 15906611405) (lf 1112477078420455438) (lf 15906611405) (lf 15906611405)) (node (lf 130307833233612) (lf 7231790287708884205582) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 981886983952621714) (lf 13087473688) (lf 8781641061171104284708) (lf 981886983952621714)) (node (lf 2023575) (lf 11677319212) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 135800692539428) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 8707709957593427836942) (lf 2023639) (lf 2023639))) (node (node (lf 122606218076311) (lf 963880284506996808) (lf 990899676335702084) (lf 122606218076311)) (node (lf 106115557138589) (lf 9298167915131978907694) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051153) (lf 5460875833932270125068) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887615) (lf 7231862348601457147924) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 999883785980477466) (lf 4764852231)) (node (lf 89464347826477860678582308) (lf 7822203199355556839452) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 8707709956493916209164) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3359079) (lf 8707854082677108604960) (lf 117110136283283)) (node (lf 106114751783081) (lf 9297996769550045495326) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 1062947927880466446) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 693632413309550606) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129505521677) (lf 1135014318951071772) (lf 108863462883376) (lf 51129505521677)) (node (lf 12953526441) (lf 1026922976333217836) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 1112516663121346608) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8781541969884674048014) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346527) (lf 15033172035) (lf 8560289157077627813956) (lf 4362346527)) (node (lf 4228341791) (lf 123157382692916) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668572) (lf 5903624713299868942348) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023611969) (lf 882786896194338836) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13691486349) (lf 3350935) (lf 7305649331493499338784) (lf 13691486349)) (node (lf 12416589993) (lf 9298023790048298139676) (lf 12416589993) (lf 12416589993)) (node (lf 127556839325892) (lf 139654620758136) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020816129425576) (lf 9445624755439914237964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3359091) (lf 8191147092427720228900) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 6862972514117985091624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1112485875318915098) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8560009904213916385294) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 107214463729708) (lf 8191345257408394657840) (lf 88521223348365)) (node (lf 12819325083) (lf 1144024264971190316) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717661) (lf 1112516664463523908) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 8560280120191559106574) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863938201) (lf 16913031292) (lf 129755660517446) (lf 123705863938201)) (node (lf 70922862567457) (lf 125356808634426) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162274341) (lf 7231817308207136849932) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956119745) (lf 127553281785876) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 5435940877) (lf 3342663) (lf 7305757417884556427296) (lf 5435940877)) (node (lf 33538124849165) (lf 8486511165991677591580) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 98415686582284) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 8707854071681992327180) (lf 2056427) (lf 2056427))) (node (node (lf 828750302635278484) (lf 3506557) (lf 8117459195324550135844) (lf 828750302635278484)) (node (lf 466967) (lf 123156577386536) (lf 466967) (lf 466967)) (node (lf 1098995421161226388) (lf 1112510064977739808) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 6936768483318561112078) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1116999922052169780) (lf 120958896275516) (lf 1302559)) (node (lf 35738221977629) (lf 15301640236) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 140754065293392) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 7305604288900155785236) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078338083) (lf 126454038577176) (lf 1071977664975962192) (lf 29140078338083)) (node (lf 141300197728433) (lf 139650862661696) (lf 141300197728433) (lf 141300197728433)) (node (lf 134705543946405) (lf 8560009903114404757516) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 87971265249306) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 8560136011600552755226) (lf 548883)) (node (lf 3154452519) (lf 810733698323677212) (lf 140753327095916) (lf 3154452519)) (node (lf 97926681115943860034904130) (lf 139652204838996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3277149) (lf 1044923081460154400) (lf 46731190542357)) (node (lf 131403384938639) (lf 810734797835304990) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 846775145766289422) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8117234003248553295886) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477275) (lf 878294296783290396) (lf 7231970450385677025328) (lf 33537319477275)) (node (lf 3825639449) (lf 864790088797028396) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 1112519960850972708) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 107761669537806) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365592719) (lf 963886881576763476) (lf 1071964470836330564) (lf 122608365592719)) (node (lf 864795044787683484) (lf 7084387492795500675124) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 53332689952801) (lf 6936615359831718608908) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 8191093040436098662420) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1376408) (lf 3506485) (lf 120956614574106) (lf 1376408)) (node (lf 10920940896786848227364) (lf 9297942725255005323292) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 963883583378350274) (lf 126459138850916) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13282196222757233557544) (lf 8117450174931155845132) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 810733705035423890) (lf 3178861) (lf 8707863089876363362336) (lf 810733705035423890)) (node (lf 12886352046) (lf 9150539910550412492830) (lf 12886352046) (lf 12886352046)) (node (lf 16040714383) (lf 1112485874916261908) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 8559982882616152113166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569877) (lf 878304192522305566) (lf 11811815472) (lf 51131384569877)) (node (lf 16711622825) (lf 1026926274868150316) (lf 16711622825) (lf 16711622825)) (node (lf 105180088500219139439820828) (lf 1112496872717058108) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599003) (lf 999877188910710798) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346525) (lf 1144037463741677664) (lf 8707908145663846449220) (lf 4362346525)) (node (lf 12953575599) (lf 126455917625396) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652128) (lf 7231790286609372577804) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926620958785) (lf 8560172037099036901396) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171471) (lf 3547567) (lf 8191093047033168429088) (lf 1171471)) (node (lf 8560118009301034123428) (lf 109961632350236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745551) (lf 1112470481216372748) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 1044912086343876620) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3408249) (lf 7305757420083579682852) (lf 1253401)) (node (lf 103916265447573) (lf 9150368779262130241576) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 1112479278651703328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682637) (lf 548908) (lf 8781650074967428808752) (lf 121506840682637)) (node (lf 1548349) (lf 1117009263874179116) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 1112519962998456388) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768221) (lf 8560289127390813863950) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008894837821505688) (lf 1144050657881211000) (lf 8781641079862801956934) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 138550948364346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425509) (lf 8117261023746805940236) (lf 128108474425509) (lf 128108474425509)) (node (lf 1157564759124213952) (lf 8191345242015231868948) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 3288604685) (lf 3260747) (lf 8781496943784004911136) (lf 3288604685)) (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 6241787981) (lf 16577036300) (lf 6241787981) (lf 6241787981)) (node (lf 68726792478765) (lf 8781650055176219508748) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590957989897477251082) (lf 3441023) (lf 1044925280483409956) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 9298185926231953539112) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 1062947929088426016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 96766553096206) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 1008913531397734458) (lf 130854501072956) (lf 52228882915351)) (node (lf 68723839311901) (lf 1117019159478976556) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025097375) (lf 16577790056) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131196) (lf 8707556838504631844884) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894341157) (lf 8264852999531353325596) (lf 1153043558988234832) (lf 55528894341157)) (node (lf 141300197695649) (lf 8412724213885960978504) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003056068993060733092) (lf 6493992581253686394892) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 6936714446720102334490) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 107762474844186) (lf 1597603)) (node (lf 11745435815) (lf 954848888547016732) (lf 8781695135152958406748) (lf 11745435815)) (node (lf 125908377215173) (lf 139652339056726) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 8707655913298387664908) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 120957017227296) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 1008893184392396830) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 135799216144398) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538450182222) (lf 8781316789903305113614) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51129237069845) (lf 900827138327379996) (lf 882802289357127728) (lf 51129237069845)) (node (lf 8120705081) (lf 1035926877187244076) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 891811144321777712) (lf 16846151899) (lf 16846151899)) (node (lf 141303956185273) (lf 8707745986390446866446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104910) (lf 1135023667417153620) (lf 127556503011396) (lf 8191210140627843104910)) (node (lf 1135011022429913244) (lf 8265006135112823734324) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010313249) (lf 78074720927756) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881518900173848766) (lf 792714903646765076) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13423149208) (lf 3506487) (lf 8191345245313766752282) (lf 13423149208)) (node (lf 11879653543) (lf 9297969746852769595420) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 136354743648356) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 8781532961585907662860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087519273109) (lf 3309933) (lf 8781695102167609573408) (lf 954862087519273109)) (node (lf 483379) (lf 139648580960286) (lf 483379) (lf 483379)) (node (lf 12396644407632502292552) (lf 135799618797588) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007251) (lf 6051252710184853962766) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 1116999920575774750) (lf 1062946276331094064) (lf 88521223397517)) (node (lf 11585104751533025091634) (lf 1144019866924613676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218715) (lf 1112497972765573188) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816699) (lf 1152999578523009038) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092321) (lf 1117018065000661092) (lf 999907975236288582) (lf 6510092321)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 8117234002149041668108) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002361) (lf 9932767252) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 81605370723245044522893318) (lf 3260741) (lf 7231916398394055458848) (lf 81605370723245044522893318)) (node (lf 15704998050) (lf 116558702215196) (lf 15704998050) (lf 15704998050)) (node (lf 1695949) (lf 1112477078286237708) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 120955675049996) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261038684137005078) (lf 3506553) (lf 7305793448880598712356) (lf 1261038684137005078)) (node (lf 134702859460757) (lf 8412553059507934543912) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1112492472791433248) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 738668409583337486) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730837) (lf 13087653934) (lf 8117450201319434911804) (lf 121508719730837)) (node (lf 68723839311931) (lf 1144031961552699436) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 120958292295760) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105067049149) (lf 8707908115977032499214) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1335331) (lf 810731499300421656) (lf 9445777909713082318918) (lf 1335331)) (node (lf 141300197744829) (lf 9150593972437638709312) (lf 141300197744829) (lf 141300197744829)) (node (lf 134706081112293) (lf 6493974566855176880140) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195139) (lf 9445723839029763080212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1225005489071439884) (lf 3211601) (lf 8117450185926272122912) (lf 1225005489071439884)) (node (lf 11879702671) (lf 9298185919634883772444) (lf 11879702671) (lf 11879702671)) (node (lf 7315497029) (lf 1112516660705427468) (lf 7315497029) (lf 7315497029)) (node (lf 13429720636300764741676) (lf 9445777877827245113356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 120407194837147) (lf 3309953) (lf 120957285662756) (lf 120407194837147)) (node (lf 1564851) (lf 9298194933431208296488) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 1153019921635999776) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040562678857908) (lf 8707655914397899292686) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282395) (lf 1144021520219095098) (lf 8781641074365243818044) (lf 105014166282395)) (node (lf 68723570745373) (lf 1135043453861691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612319) (lf 17181892736) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872510601273245884) (lf 7305631310497920057364) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88255274414894044026257412) (lf 9297870667660967264284) (lf 1071986461069115472) (lf 88255274414894044026257412)) (node (lf 9445602264933595545760) (lf 9298185943824139583560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616135) (lf 738667310071709708) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178773) (lf 8117306067439661121562) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 792718202181648410) (lf 548869)) (node (lf 125906229469349) (lf 8264898035527627112476) (lf 130856648556636) (lf 125906229469349)) (node (lf 581699) (lf 8412724220483030745172) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 8707601870102859120652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3490133) (lf 108862389141536) (lf 14161191059)) (node (lf 131404458762415) (lf 139648446742556) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738501) (lf 1112470481350590478) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 6051198666989325418510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 981871590655615122) (lf 878307490654584856) (lf 140748495257636) (lf 981871590655615122)) (node (lf 2023615) (lf 1008901980485435436) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 1112496871106445348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 103363622961166) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326799) (lf 1116999922857476160) (lf 8781541999571487998020) (lf 122606352326799)) (node (lf 103916399665309) (lf 116559910174766) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 1112519965414375528) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358985967) (lf 8560009907512451268628) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 108861986488346) (lf 2483200005)) (node (lf 1035923583082487970) (lf 1116978477548273692) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1630279) (lf 9371981940512506298464) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 8117414146134136815628) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190675) (lf 3514795) (lf 140748226822176) (lf 99516071190675)) (node (lf 3288703017) (lf 1144001175226777630) (lf 3288703017) (lf 3288703017)) (node (lf 6375989263) (lf 1112511163281424398) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 6936669404126758780942) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537319477269) (lf 1035935127148740636) (lf 8707746005082144538672) (lf 33537319477269)) (node (lf 12416622761) (lf 900822184887795756) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057755) (lf 16577331248) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315186360) (lf 8117459183229922230286) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846493) (lf 1144031966183538774) (lf 8560280149878373056580) (lf 2214846493)) (node (lf 4362592287) (lf 116560312827956) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 8781289767206029213708) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 103364025614356) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 3020136461) (lf 3506491) (lf 6493992592248802672672) (lf 3020136461)) (node (lf 12416524453) (lf 102265050841116) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 138553901154406) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 8191246158425383026700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893331) (lf 3285391) (lf 792723699739787300) (lf 10268893331)) (node (lf 1466515) (lf 11274649640) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 1062947928283119636) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 87970459942926) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230805) (lf 963877533915988008) (lf 129754184122416) (lf 121506572230805)) (node (lf 12685107355) (lf 13422362668) (lf 12685107355) (lf 12685107355)) (node (lf 123709890928797) (lf 990899682174271556) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 130851414065166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954585) (lf 1135033563021803622) (lf 120959567364166) (lf 123705863954585)) (node (lf 1581121) (lf 117660227125306) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 5903651734897633214476) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224751841) (lf 1071938082557263892) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 113261375897743) (lf 3227975) (lf 8560081971703559094304) (lf 113261375897743)) (node (lf 33538393350157) (lf 117658213859356) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794255) (lf 1112492471449255948) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 140746884644876) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780629) (lf 3391869) (lf 8707745998485074772004) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 8265096200508301541416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 135800424103968) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 8707601871202370748430) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117414157133615939724) (lf 1008913530995081268) (lf 8117459208518689669180) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 1135030259721961516) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 129754385449040) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653501) (lf 6493947549655459119124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 1134990677302935576) (lf 15972810832) (lf 15235080355)) (node (lf 106115557171361) (lf 126456722931776) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079493) (lf 87970325725196) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 6936696432321592819738) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 8781442897289941483546) (lf 548871)) (node (lf 125356406513826) (lf 9150341751067296202780) (lf 130856782774366) (lf 125356406513826)) (node (lf 1859779) (lf 126458065109076) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 7231916387398939181068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 10738073632) (lf 7748434236364146507923)) (node (lf 12819226767) (lf 6420223629252828135454) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 1112479277443743758) (lf 14832738445) (lf 14832738445)) (node (lf 138554371817676) (lf 7305577264003856629774) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 8781650068370359042084) (lf 1286173)) (node (lf 9076653869361316282518) (lf 1116988373152940076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 16577232932) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 8781496933888400261134) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 13423370312) (lf 999906875724660804) (lf 105014032031887)) (node (lf 139101174472885) (lf 9150611976940543574062) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 5903597691702104670220) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 738671708118220820) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 1044919782925271066) (lf 4764917767)) (node (lf 10920940892388331929636) (lf 8412499009715336232988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 98531217785703672605851654) (lf 9298276029010826690656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 7305793435686459179020) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339658901) (lf 3211625) (lf 8781641058972081029152) (lf 99516339658901)) (node (lf 105564995961000) (lf 8486403080700132130846) (lf 105564995961000) (lf 105564995961000)) (node (lf 13893165199) (lf 1112518859862933518) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712428351662) (lf 84671925010446) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51131384602653) (lf 1144021518205829148) (lf 8117459201921619902512) (lf 51131384602653)) (node (lf 12953526425) (lf 1116994970222805036) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 1062947930162167856) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 9445624756539425865742) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509830175) (lf 15033983072) (lf 8707863109667572662340) (lf 6509830175)) (node (lf 8523341883) (lf 9298167918430513791028) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095008) (lf 6051198665889813790732) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590881) (lf 107762072190996) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1671309) (lf 3375425) (lf 738678305187987488) (lf 1671309)) (node (lf 128105521225897) (lf 7822320292945868685340) (lf 128105521225897) (lf 128105521225897)) (node (lf 647245) (lf 139654889193596) (lf 647245) (lf 647245)) (node (lf 9150634525732254580904) (lf 9395896332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642899) (lf 3391859) (lf 8560081973902582349860) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 7822203205952626606120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 882803943590625306) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 8707583856803861233678) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638229) (lf 107215269134380) (lf 8560280138883256778800) (lf 103914654638229)) (node (lf 16845889723) (lf 1008922871206674476) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811344076) (lf 1062957276212330564) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419772) (lf 8707854072781503954958) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123708011454621) (lf 17046683659) (lf 130855172161606) (lf 123708011454621)) (node (lf 70922862469153) (lf 9150611983537613340730) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280612) (lf 7305604284502109274124) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410592) (lf 129752305074196) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 3288604687) (lf 3162443) (lf 103364830920736) (lf 3288604687)) (node (lf 59927477723173) (lf 123155772080156) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 135799081926668) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 8781641047976964751372) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3539325) (lf 11006509092) (lf 1269787)) (node (lf 516135) (lf 9298167911833444024360) (lf 516135) (lf 516135)) (node (lf 9003002017000365523092) (lf 1112511164489383968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 7231916388498450808846) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 1135014320561684532) (lf 122058407919676) (lf 18144022454287)) (node (lf 68723839311925) (lf 1117018059967332396) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 14765416540) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664395965) (lf 693635711844433940) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 29140078370853) (lf 139648178307096) (lf 1153042459476590672) (lf 29140078370853)) (node (lf 141300197728417) (lf 8412670170690432434248) (lf 141300197728417) (lf 141300197728417)) (node (lf 9003074085041039229124) (lf 8707583855704349605900) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 8117288053041151606810) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293467) (lf 8707709964190497603610) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 837755296490553372) (lf 8781650099156684619868) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 123159664394326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 8117360102938608271372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 3293533) (lf 1062937480238071840) (lf 46732801155093)) (node (lf 131404458745999) (lf 900806791724892190) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 1112492471583473678) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 8191020979543525720078) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51129505521691) (lf 878297595318222876) (lf 103365904662576) (lf 51129505521691)) (node (lf 8120639541) (lf 900818886352863276) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 1153057305299779620) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515448) (lf 8117450176030667472910) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7010483411371519295630) (lf 1008922877850550356) (lf 1153029265336959044) (lf 7010483411371519295630)) (node (lf 1135012671898730676) (lf 7822257255745224917044) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010329633) (lf 7231763265011608305676) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 8781388850795878055956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1638552) (lf 3522869) (lf 122056126218266) (lf 1638552)) (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177416278210) (lf 9150621013826612281444) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835916005) (lf 8191237151226128269324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954848893111279762) (lf 3195245) (lf 8781650066171335786528) (lf 954848893111279762)) (node (lf 105564995961000) (lf 123155906297886) (lf 105564995961000) (lf 105564995961000)) (node (lf 1071978770998018190) (lf 882803943187972116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023669) (lf 8707556835206096961550) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569869) (lf 954870333990141982) (lf 990888681219424304) (lf 51131384569869)) (node (lf 16711622809) (lf 12885426220) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726917660) (lf 16577429564) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 1044913185855504398) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830173) (lf 15301640203) (lf 9445777908613570691140) (lf 6509830173)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421467232) (lf 9445615752638705991700) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2080497671) (lf 3178821) (lf 8560027928508030550048) (lf 2080497671)) (node (lf 12483674274) (lf 9298059818845317169180) (lf 12483674274) (lf 12483674274)) (node (lf 876623) (lf 806229005090111500) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 1062926485121794060) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261025489527685140) (lf 3424633) (lf 103365099356196) (lf 1261025489527685140)) (node (lf 101716973625493) (lf 9297942731852075089960) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509764628) (lf 806241101060374560) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131109) (lf 6936714440123032567822) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719763613) (lf 1597484) (lf 8781695110963702595632) (lf 121508719763613)) (node (lf 35738222026805) (lf 1135023662652096556) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 16577511494) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768189) (lf 8707863079980758712334) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1008911880453079196) (lf 1144052856904466556) (lf 8781650087062056714310) (lf 1008911880453079196)) (node (lf 96718788228421268019740704) (lf 139650460008506) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307497681093) (lf 8191048000041778364428) (lf 130307497681093) (lf 130307497681093)) (node (lf 1157564758855778496) (lf 8560280123490093989908) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 5436088333) (lf 3293515) (lf 7305793446681575456800) (lf 5436088333)) (node (lf 11142328850567662002214) (lf 8486529180390187106332) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315529805) (lf 1112510063635562508) (lf 7315529805) (lf 7315529805)) (node (lf 68726792429613) (lf 9445732841830971326476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957988797898440714) (lf 3506559) (lf 1062939679261327396) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 9371972902526925963304) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 1112518861070893088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 8117360104038119899150) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 13087752250) (lf 140750105870396) (lf 52228882915343)) (node (lf 33538661785629) (lf 16643981356) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 15839158380) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 6051252713483388846100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 8412426952121298173980) (lf 1062977062656868432) (lf 88253503491431971867082756)) (node (lf 141300197630113) (lf 123158724870216) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074083391570215076) (lf 6936714439023520940044) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 7231862351899992031258) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 13020446866) (lf 3227941) (lf 8117450182627737239578) (lf 13020446866)) (node (lf 15503532199) (lf 1008892084880769052) (lf 9445777921807710224476) (lf 15503532199)) (node (lf 954875284611965122) (lf 125359358771296) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273498665) (lf 8781442889593360089100) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840614172431630340) (lf 3277151) (lf 122056528871456) (lf 83418980840614172431630340)) (node (lf 3288719405) (lf 1026907583170314270) (lf 3288719405) (lf 3288719405)) (node (lf 6375989319) (lf 12013649934) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 9445399576558056931342) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 107763951239216) (lf 33537051025421)) (node (lf 3825541145) (lf 12080021548) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 1112497971423395888) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 8781532962685419290638) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 129755526299716) (lf 8191210140627843072142)) (node (lf 1135012671898681500) (lf 8412580087702768582708) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010214945) (lf 8117206980551277395980) (lf 70925010214945) (lf 70925010214945)) (node (lf 9408965512754617893054) (lf 96766955749396) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106507) (lf 3522871) (lf 8707854079378573721626) (lf 106507)) (node (lf 15637749927) (lf 7084387479601361141788) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 138553766936676) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 9445615748240659480588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3342701) (lf 8781713116566119088160) (lf 1237015)) (node (lf 417811) (lf 900812289283031080) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 12013699092) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 6493974567954688507918) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638235) (lf 1144021518340046878) (lf 1071953475720052784) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 954873077803057196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 107764152664132) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 120955809267726) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357631641) (lf 1135032463510175844) (lf 1044943972181082182) (lf 88521357631641)) (node (lf 17114325179) (lf 8412670162993851039802) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002337) (lf 990873288056635412) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11678236815) (lf 3293509) (lf 792721500716531744) (lf 11678236815)) (node (lf 128655344124066) (lf 9150539909450900865052) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679555) (lf 1112479277309526028) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 122055186694156) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261038684137005076) (lf 3539321) (lf 882795692287361060) (lf 1261038684137005076)) (node (lf 134702322458773) (lf 102265856147496) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 882803943993278496) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 90169483231246) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730829) (lf 878304193998700596) (lf 8560172059089269456956) (lf 121508719730829)) (node (lf 33539064504365) (lf 1026943867054456876) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 135804450734160) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 8781695092272004923406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 837753097467297816) (lf 14764703824) (lf 11208532131)) (node (lf 106115691323553) (lf 9298167925027583557696) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132933) (lf 6936696424625011425292) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227907) (lf 8707863083279293595668) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204243) (lf 3244369) (lf 8191237162221244547104) (lf 1204243)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 5167947789) (lf 1112518859728715788) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944845393964) (lf 9445795892225754628108) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 102814874558611) (lf 878287699444989976) (lf 122056797306916) (lf 102814874558611)) (node (lf 1466535) (lf 9371981909726180720680) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951430) (lf 806241101328810020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 8781442890692871716878) (lf 991351) (lf 991351))) (node (node (lf 122606352326811) (lf 954870336271843392) (lf 8781650081564498575420) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 1144050653250650156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194702) (lf 1062970470351863900) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 720657309608706068) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608580) (lf 9371657643955939688476) (lf 1153052355081388112) (lf 88255274414894044227608580)) (node (lf 9445602264933595480224) (lf 126457259802696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 90169349013516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 8191093043734633545754) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p38081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffe47187fea63b10242a784df09b24c729d5c70d01a2140a400c8d11001228e46b88a2901f203c4708856a75319b49d3c66b0da14e960f4801ea747123c02753378a264cda98ec66508e1475e386931c8ccb199c33286d0a37b23348e184a52379233624d849923ad221646688849e4739040358f22a743147c084539f83d2097a9cec7950b094e6e35d86c70ef54e663c586aca72f1ba43bd52a7890e4a9a9cac40f0da14e4e3348470a7230cbc1fc538f8b1e14da9c6c0e9061d4e2e0738036a713133429c538783c208223fac84d0fe94e1614980629123238c44848bb91764e0e9378536a703144c2c2537f85264df633492b8a6f71bcc3ba5379810a1df29bbc66904bd4dd628f8106a6e7123c95153718e1a1c242c4536f88c211749b6c70d0e1215fa9b5c46305164da60f28258916722cc20c536782ae076a144c28900c5205646388148ec7078412f47578eae1d8c3685365888e10da9b1c5c921c14d860f0820aa6bf19fc9aec8bd112d4d6e1f183f5061d4d6622f9357858e0b1400f5355a48a19fa9a9d2010b36427a9a8c0eb006d4d3e3c587cea69b1244029534b881648f418784370872086c255801f098e14029a4c25301d200ea9a3c48709c2107a934c48d24d14d1601c8037066603b29a1c181030a0c3a9a0c48500420124922867c917b228445e45878916014a2c1c58708ce160a99fd1e11e8201b472f533d819e140296cc709077e4b623cdc7090f354cee16080af06520b9299cc2f905ea068299bc5a70aa921e643c845aa66b216443e533387720fea391c7070e454a463839290a5ef0cb401a48f1a5ee23c2998c8e3116d496e383925aa65f0cdc92d433f857a03c419f532d857a0cfa479c8f311e14cae6c980771de54ca638383350e414c9e288817701e54c960e783fe90b3238c42c532390c622d2990c0f3263f491c3f552918c924a4298ec4c10a054c6e3fa884d10c1236644d88e110f520c646c8830a633025c167484191e6210298bce891f3a01b46d8531580da41e2989c1211ed54c4610f8612a61f3dec6da81131ed54c362e886d0a617067416752d58e0e0cd496a52dfa5be0b3a984c7070c8a1c82983c6c90eed4c161e186aaa60702cc2a853018dfe1b6427a871911174bdc44552ff8dea0b9a41bc1351ba91f9e3f38836859f0aec16752fd8e121cc43cb52fb91d2221206dc7e501b54be6160838f064a1bd417252f791e6234a977c3210dfe4bba413c8cb104d4bd642888d791b2235a979c6f10eed1f963f288dc85d30b0417452f18e621dd2977c2330e324bb641388cb11b54bae160832505c94ba619086ff05761b6c0f78719059a067641788d483330664182819ca5cf04746e34f699ed204847d448538fce214a972d2d701b9202646c8808a5c71c1c37592db05ee1c82970c7070dde0cac39052dfa5ba0362466c8e9100d1fa63f488cd0d694b764178806a5b716e4309482f91d220ba96cc73d0f3520e63f4883905e1209646c8824915b23cc45652d79012236442852d58dd21c827b2c12d1ec94b4e365830ea5a31cc436852cf8df20b9a966c84f07a14b2e38483c30f361e743658283061d4b26069830e901704840898f828fcb1f9440552c785861c2439e86d085c70b0417142e785820b9a962d1270e8e4482961c72d067b0af419e52c191e6222a95fc7310f314af633192b8a57705440ed52b983c2096295bc09d10ba200e46388028efb146408342e185820b823bcc77d0d721de295ac70d0196130428052b38e0e1bac94352b18de21dec957c6c70be14aae38392aaa55b1bcc3bd52818e0e4a022fcc70b044616fc30845f38d721b2427544038be61aec2fc43ff88060bd41ff52ab866a1bb439252a997d2312c3d38c4ca54f05442708550a54b021408352a382aa0132950c6f70bdd4a7e3e283b90f354a760a6804c87e70fcc1f0830e9167217c31887e18fc222ca94dc491009d4a6645c885b91a2216a94bc30307f5056e247815b00991c9e1988726886f102c21b52958e0e4a42949c48b009d4a4619a8726a5174a2c182879c89e322dc47188ae89d313a435e84f0a51f1ae436484e6a51b0b1c066923ca5171c2428086c90f2d4a2610f8614a50f0cd43925285816613b2941c3370e4d4a0619b8724a4ff08942dc8610a4fb1bac38f527b80c2018c01c803701a20f04199923ca4f309fc355527788fa171c33e5275864a0ff2939c53724e31fc4937c8c7112949b620285cd083149ae202847d0b9a00ac20c52698cc611c2933c0e7016949960158405083207f4931c85f1047228441152618a361b4292fc34302fa041292ec51f08e1496e3748722a4b300ac11585cb03f5495e13e8062a4ab094401c5253807200dc928c33304a9218e4708862a49f0bc441688f3107149361218038a497092c01c523f878a1cc491f47f791c21fda924c0e5061d491e470880ea48b22f445087f2a4871fbc40fc8d1103d49062e4867c914b229c45244f5897e13d291fc7090aee1efc3cd40a5814a007a91ec70b043e0c3a91dc3bf0e7a0d4a91cc4b500cd48de101801ea46b122c21052338196140c91284ab006610da918c32f039603b2352c7090d4a48be1128616a45b311430f8b00a45718746005229843e1842913c311057607d41b582cca44b032c280522386220d5c1e945ff8b6e17fa389c6ff0e25) (ReplayFast.packedGroup 6 0x12242f59491888e1082a47c3bb2785523624485e70d221bcc212548b87ee16a415a82b904f648cc072818328a518be31981f10c5d52263798776a90f144c2559268a90b12242ef868ca9071a442a68424a8db51b4a3c5481849600d2a3fc447006d51f63c5857ea8f712d49c254798102047407954778e7e0d4aa3ac30f28e7033400f5471810203caa37c48f00a119d624087470d0519c633885388ce7133c01484810cea19cc29c8895287d51b6407943ea8d7215c286883aa4bb12c492e5469a7864e7aa33c421083e519637b85f0a8c74ad421a546183ba0cec12e47df84b2096c0ee833b0fbe204c07b545f81aa0272a2ec45d0099516e447853483db02840f687e2a8b311bc353545784fe0adaa2ac3f703a5514e1fb81d8a8a304ec952544f84f60c3aa26c43d0071512e12882b6a893077c00f544784fe510aa22c4dd0da1510e1fb82b691f3212447c544182660084024532182764c822edc5db0bda1b42a1fc4cf083550f600981faa8771e2c3ea543981ca48caa1bc8c90d3d50d62238038802b491c28680f3002a20eaa19c50d2863020407b542f8bfa10baa16c42f0d3e50ae464886aa853090c15c5427848600d2a12c48709c210929e7d233279d508e28888e6a7b709e418753cf861e0a0c15b539d895a10d29a0c46904b14c9e2578066a643021405b528b8a2a145c2ed86d0a50b19a412d46058c0a10da919c23d049a0c3a915c4af00c1488e2438420a37b102ca0848b3880a22ca47ec03f268123a6260923291cf008499048e389624e72470c043264d202e08c880a91a31bec94248cd8e124a2a2ffc7030bfd18063818600882f101420b441b880a106a20ac40508291066202841889eb1c1427a47178dfe1c5a38ac6ff0e291c6637f871889ef1c1427b47858e021e123c1c7010f0510c6203843081ef010c07b40f5808603d2215c407085510be203842e9197186c91540f3808603ca166c2bb05990b4615d82d080bb010402e442d880e10b2460c3a32445012601f8048916304ec9e748a7909a46f242ac4b527b5213624b88cc90932154424480d90aa20323f1c84d0fc5206642688188ff321343fc486f91c621ba00bc8e3002d2236453888c910f229c443481b914e206a3fdc8a70ff522ae46588aa8d6b23a435a48a191d2239a421c8e91085226e45088fc9097228442547df91a21f7a43bc8d11161219e46888669077238441d47db91c21f6a43ac8e1118121ce470889a88b721d422d487190e6116a437c87108b520f643b845a907721bc22d42f1907a0bc23eec83b05e1005e3ee80168fc71f8c00b47df8fbe005a3edc7db002d4fd623e93f4a65f1c1c99753118e164c4299ec4c726794afe38492bea6130cd498452e38c6e4b8a96dc70b25b54a7e384929ea4fb1c1c93e47278e0e1c9a943c707250d49fe385927ea5131c2c944443b881610ea3cbc7090f2d1e7e384879e8f331c243cc44cb881a132a392c7070e491c8638387208e3f1c1c38f441f8812107a3cec7090f39023e163808e85cb0b0417246138e16184a917c70b245d185e38586168c1f1c2c30752278dca489a914c70b2451184638586108c2b1c2c30a4439881610e221ac40b0869170620785c0884b102421244238812108a210c40908414896386922489ff1c3427f45078e1a141a280c70d0a0114163868504a82b1024a0a53e5896a4f929a3c409268d4ace32292b2a46b102491a542184fa05ec032941f88d24ae2463c4af24ad23162b688c5113f231c44f5321807e04640409321009150763068226a8370b5c05a541984121be49755417848a082aa0ac48709be17b42125413895a11c29f0c51727c150460f0801ea81f093411e817d02f20c3aa06c0eb049a00d2a00c0e7006a093411e93432802074aa05c45d08ce1542a04c281061d232645088c8a80f174c2f186d0a80b09f40f08257257211a4336835300c9500e3c086a0851312d41445401a6860ab402f53ff81ce00d29fec3df050e0ada9fdc6570d414fe62fe862ea7ef12c428985a70b014fd620c93f3a53219f2951c48725454fc6036916aa7df094401e53ed8de21dd29f5c66927d309fc12c53e78e9a14da124c249061d4f9614a8062a7c7062c18753e18a2a1b428ded1bd093e12848f953df865e0c9405c53dd84a60c3a9dbd3dd02564eda9eecde5023e3faa41fc2f110aa20fa9cbc7d5272e1f5a408c8e310214f6e14993baa7b34f64091812f1fd54f66848811520554e7e335939ea7af194c32885b90c2d3f9e7f38ddf1b96045c7134fe79fce044c09690129fcf41c40908fe68fdb238c3f653d5881a11c28b1d15d0e8e458a9e9d3d3024604d474153d39d2a046c758523b858648ea4c5c98113161ea44c34895912a231c42e53d1899e3a4a81ed03d1cd2048c6eb503d823e04dc81e53cf82f64de29e6c73b0f354f2e3a6867ea7930a3c18753c7817205a21a9c2c3077a0d4a6e3cdc7025604540978dd4a78b0a4c91c4dc7a78a04dc0918dc6a78b37a408f8fee9177115c22a844f0e9a22ea941c70725054f0e1618352a783078412e45038e1a140a9dfc32f00694ef612388cf81d200d245dc8bb0cfd1ad646786b4a77719a435653b98526019a9dbc1151ba14ed6204844b268d4ece03a8e58a763366c03a8ec4a75f03249a253ad912221f245bc8b711c621f298ec4872639)) (q (ReplayFast.packedGroup 6 0x554636d9550ac67188c53f563190822392b17c47f2a0d58b623784672c571c2c38486a6ac531184029562784de37d25e6cc3f179a0d8c5d8539fa6ee4e7c16293e0ac4b11142219182ac47588c580862b1879588e316862715e158865728bfb0c5230029dcc51908ce0a4c9dc94772509587e32b849b1075587609f95e0ac3705b42c0561982421434079561782da0762b0ac87d10b252e2b09c25d04b20eec146830eac23142c24c886e8ab300b421745538aa611842ac560f819200dab06c03700720874928560ba4de14eab04c7810ad9581e0af8050a6ab12149aa8048ac0b0fac15a56038312060c919560182821df2216c02d085957fe28f817f0b0157f6223927aabf750cc05083630a7157e63a68538a8f31434a3c55f78cc60972afac8950a7157ce1f781daabe3206444c55ef8fd60122af6c27d00bd57ae20b88950a6957a60bc94c2abcf039c1ef83eb07e253ac04194c2abcb05ec03055e388e6105aaf0c46308c2577e1a3810b2bbb006412e46718ce2106aaedc03700720324919545da8ba018aaecc0852baf0d1c08555d58f3a1e5c17a95d38d721c8aae8c649250d1a4e36b87128d171a2c2318692ab9f18b49774221803e4d5c110830eab9b03040d580dc8e6b1ccc39a84708c0b112430255cb8812121c23855c9891e05542a855c7a5664aac21155c58fae1f543749286ab871b6c38c55c18e5e4cb2adfc3b3278556f60e7838d07f956ee36f831b06de4c62adcc6d901b256de3f28716ab6b1bd439b93c305ea0eec95e82e287ab0ea41ea55b38d721af42b88501060a1e6aad8c3a707a956be35b86c509d956b61c9933aab570304ad4c09701b1569e07d8352ab4b197434755a38e621e6a9c7c50b271d56869b98e20ab3f144c2588470a82f07842f2941690e3101c43854218b1a12f2a02d4212809567639b825cab370f143cf55998b3212f2acbc6550e861a3aacac4bd0a4e19e2ac9c54b00a1564626594f0ab1f20ec45a867eab1b209c419558b88de1a32ac4c1410a321542ac3c46f0aa151162729444a8fb12c4a3e445b88b649bc2995585827605fc95255838e0e1932a77c6930d1a1ccca7755818eca16ac2aa957f88de1a22abec17f03ad55ee2a786618cc2197c26f84d90da155e61fb82b8aaef20ec43d4871a85e195c4384867897a219c43f55758a1a21baab9c07722d555c620585bd0b72007c21c843709564cf2ab7c609061d496601585cb24b2498c20c556d895610daab5c51f033d49b623e926ca4bb19a492e55698cba1ab2ab3c7372785559613286572ab254faab1d26303f5558600f80ab041d557ea04955d83260182aadc51d0cda11c2aacc8bd1079555e01585cd083521c64338870aaab01841e08062832b12cc0ca8060a93b11eca4e8416a4f712bc93d555388f6133ca5c949d912a5272aa8c3170e294fd62e393f4aa9f11f420b554d8102547aaa5c73d077e1e62a5cc02929715526259819100c1551e29185212a8b175c2f386d0aa8749bc22d53afa75e00daaa0c0e9016d54fe2e69532aa7b111c9a348cfa81248cc467553b89c2509405b80bb0df203a417155398fea0122a9bc05f0316063c91988cf061d54d60688504aa67195c33e53dd847e4f72a2dd24728b554c613e94c6aa5f1bc42f8552d894a20ea93dc43524f610daa04c0612812018aa95c32905c953cea79804881370b2404d4295852a0a5c18753c985164f22a04c3c1281154a62638502a93b1644a4e552784ea018aa92c147010a042aa91c4f909955486102801eaa3f05c4a8ec51101e5546e2fc843aaa1f1224a87542f894250ba9f1c18f27c554660f2830eaa2f13ec265550988165422a8ac0e3061d544e040809c89c712343b584e30aad54460f485c0a9af535c368550f8bd65292a86c5eb2849542e1dd82988c0b12b430255098cba504aa6cc6ef29b1541e0bb88e6aa0b0cb412a550384f20962a80c0b50df602daa5dc73706a523a6a5d88e8a9ff061c2598060a9fb12d49f294fba6860182a7cc5ab0aa953de2fe8b72a9eb12842fe842aa9e74c6c20c54f18cc253be32f86d0a9db123434654eb816a02dc37d82e2a9d31be417454e78102046447054e583d217d2a71c209041617a417254e18eca1a3a04fc01900fe0824164809ea9bf12242f58243084a084437d803501ce03ac17254dd8812122423854978942525aa6dc52306a2042aa6cc32b0e45535e04384caa9ab006410554d38cc60962a68c4890bae179c20e93e10aae1a1423854cf8a421b42a66c29325794f563b5875927c24f5436854cb82f65142a38c11928e152163319484a97311eca5c54c9895e018aa63c251056553160df81850302530e9198034a9831234a5fc7650d1152f62e58418a97712b432e8489088e51fc20f8039086a03ac07292b526961e5414386ac91d3102c244844728fe108420f80390bae177c11e861111d152e62678416a96f0c9c17254aba9561a22a5ac5eb084952ce3ec87d70e621e7aa58c3bf0e7a1e7a986c5dd261952be2dc8610a95b1174234868ca9571d0c29c54a990ba200c05054a7902a116aa52c65d0d19528e28680f6a943090c15993fd0506527e9248034a93b142c29a524981d64922a4dc4fd01a5525e2e58441292d52664318856a92f10642fe885710c610baa4ac73707be0fdc9e181410eed23a64748438a927) (q (ReplayFast.packedGroup 6 0x20761f787d88a7f180c28c8517103a02fc3ec83e313ce14fc38d9285051a039cad7924893bb48ec3584683818e007a33dc67b08a61a0a29fc0bf0a2a1464230846b01ce0394047853f084a107c22589dd003e07a44f387650ec217c24f3c603017e154c0e587d88a7f146428a80bf01ce039404786030a7e137c3e7846b0e1258dc00f48139026314c0398c6e902701ac03c8c9c8e371afc161939f052609fc9b989de8c0702fc073860285230a34148830e8c6f055c3b485528c071c6c05f83370e0e145423787250c6e055c1f787690faa154c276860327c24b1c16083988c07174c30146378e3602fc19b87250e0e58dc28c846f08ce204c31b86a7247609724efd6531a41204eb1b846f0c064f84161825c8c07180ca88471b817e145428b85190a26119c35f86bb0ec21bb438d86eb0aa658d4087815702a205549c289df13ce3bf491287070a1211bc23380e5152a023c94289dd24764f0c358830304b2184c0ee8435087a204c70a90c31f3a401c77d85c71ddd204eb1c8a9921b6498c4098aa38b8e381254cc06b00f2121476e8f1324b23cda54ac28d052249224f3c0bf0ec21bb42a981cb0d7e1c1c237846704fe510c3ea86ab043e1e3492449df88c210924eec46b2821276e2e685c91c71239e40a8880903b48ecadf87d283ef08ac16581fe817f57cc35b84670a32145c744815702a205549c28543021e14542898509277207dc40e80bf2c6a17742f48f04817f3a240ab854302aa119c230846f0a32145c0a89385277207dc40e95f30a82144c28480be915f11f42e38445083102fe14d8efd277209740f080bf00d601e48b584851d5a3a4476e82cb11ce276cb0b40bf85363bf408790db017e109493188af0b9a37f40398d90915f436c5a889e11026025c38d89db0fb1207614d846f08c20974ad281e12c723bf20fbc5190a2e3a240ab93b908c2119c2378155270a150c40e81f704b609fcad291191df9207628c85171d12055c9dc846f278107deaf986bb0d7e119c23785190a2e3a240ab815102aa4e142a1810f0a261424b1789dd07ee09fc0ec94430d5a1aac3ec816d2b4e4ce4114821f0f1a18fc91e86130e1e1bbc375937701a251fc21a81dd087a22bc8b581f7103a590c16590f721e63fe476e8dfd08fa541a40ecfc51f5a3e3c6dc847d005649b498d804883ef07dc7e28fc31f5a3e3c23e89e683ef590c01489df08fa07dc40e8dfc83ef012447387f31ff2208c0fb49dfac86398c818847f11cd22be13f937703ba11bc23386ab0bf605540a885190a12277c4578a951cc601b423c88e71d6d2a560aa81570a32142423b8a9500da20748808df90b8e589a40ec02703ee2074411924710be49b4b204a95952a239c6c88da313ce365a54acea31d6a3aa44f3c5c924c9277e4ef847713ce01b474c8e871d1a172401188b293cf11dc6d78dc11b6a172401588b293bf370c0368e9a915f05540ab88af13be0b2c773806d1c0d277e716806d1e1922be237846704fe1aac2fd815502ae14642848477115e277c01389e700da239c75349e788ee05540ab95a11c5627962e588b293bf37dc0368ed6915f05542a185190a260b2c8808633179a22bc2e388111bf243947fb94e71db1277698b89dd13be27940368ed505963bb24f2ce0d059637d24efd16b0596431a4eec9db03b2569c99c82e116462c54589835d222d276e1fa82e1163d02fe36986bf0d6e068c3d086f90dd659340ec95bf250a0a349ad80bf13b6277c4ee8b21064627924efc9df062a025c5aa89e5ab6e03724efc9e713ca277c18b871706c61cb41d688d310820cf24edca9515462a644ed8323012e56e2b26c1c10fb158be23095a4abe7119c9c295f3273e09fcb27964ca00f3e7476a8ef31df63bbc0118479088a53ca7cec06d1f3a44e4803962f223934866908c9100da3182b29d65300d601e464d4f058b863c1486d881324c65514b29cc6d00e63142931ce3100e6365a409c02924c601cc8b58dfd1ca6374472a82cb02ee020411580f303fe207c4095263805236546cd8d911b4611cc22282cb0456106493181fe9e0b170c03580791dba326c7828e911e6e008c165954504563c4c0ff847f10461fcc02456518ba24f82b27cca11ab601cc693564d88de57ccb1b825cac77033c00f5637858a07a49f05627805222ca9cfd627273d57ce28c85171d12055c9dcd5a72b7e0762744ce892be64ee2b13c46f08ce4e9638587090d613a2628c81d51d124e94a3b513d8df60b9a744c5130a32075499c816d0a1211bc230825d04b658a400c82c503c207a413f8291274a0684a75830d05c24f843b095a51dfa3a24b1c9119a186589c7064e89a2323a2403c806b2c7658dc7484e89a27a3e740368e88a27b12144739008a2333854b1d963721b736340398db89dfb3bf470e8da500e6395a77ed0db227a01b477e50db80f201ac79c50c384e609c486150d1a1b6446413690d0a1b7099c13190daac97098470353a58a32144c23583ef0ed20e7c1cd855305821bec1de81a1061a03349d293e09c0b38142e68e78ac9301e477d5647a3c63d0c0399144ac8b0c1c1e0939eac87464c80d8e31090a239ab20cdcd010251c4079811b1c4158fe01684a300b958f60358f12ac4700a4af15621ac465882b1dca252c7309ac13282691bed58de4f18093163d58d623784610d11) (ReplayFast.packedGroup 6 0xebcae0544189065102a19c11d28654fce23e93f308315b0e1c796c2ae7f198c9e0573d8f8e4cbaa88c66b2a21180e1948602ab5b1bd4ad6573b8196475a99ec70d26794c263759308ae7311a434757378da20b6c1075695891a5a52b9ac3eb05715cbe24682510bc20844a52820b03be078c34587652e5e5cce224861729b21932b97d72f0075521e2059486ae6314640a08554ae5f4cbc329572d876a0a62b95c7712e155ca6331868eae4f092c01e57258a1615aab91c3472bba0412b90c8730ad9236646c856cae3f021492f83eb027657641a3846f2db60e5412d817905aa0882b31c0cb09f6598ab8ec6f90bdd5c6e13f82b4ae3309fcaf954a381ce4c8215fc2bf057a528a982d3050d4d5c5e0be83df03ad5c562dc863b24515c4e28997118b4e1542b87c5e508454de60a39378ae1b145caa2553f84ca54fab85c5190296155ab84d3350979554e0949552a4bf04fc92f5439806e50e401c570782fe5c1a658cd6d190601b465857078a3e04fc08357058cc60d0412d570381ce509ab80c24b03c25bfe2f0820a866f0cdc39156fd830a4f72b7dc5fd11655be62259254adef08a40fd56f5ad120182b79c43f24d55bc62338060addf12342a856ed814e007ab75c53d08e15ba6067843aadcf198ca765395881a4e52aa6c1112a99544e0889512adcb1bb438f52798cd249e2b71c4070a16127c41d46678d561aa41e286670aee1e6aac2c51f2b0952d624494b4a8ef111c20f4103820651daab1d56308315b8626084feaa5b142ca9653f5880a4fd2b6fc443285d23e60e28ee68d5f0ebc397833d11f21e0a354c6af08d21aa2b6ed6c5033a5542ab6c58d2c3e223cab656db810a0412a24c40b28915b662fa84890be15b5e06580ecadab1e7496c83b907354df613f937cada71cb43a856c9823204747364fe78dba5b226e3cdc71fcd5b462b080dead9f1bec059952aad9b1b5c31496cb86421c52b64c6770e5a0d9c3a756c7864638b2b53c6950f0556c61d796a6a5cb030418d92e52b61574637695d0859f1b8416756c58db60b32b61c3252d831bd417156bf8f920cc492d56bd815e03b2b5dc0af02c15ae60ab96aca2331b6c88c56b78486082ab5ac6e90e3d5ace1e1879ca5af1cac3c240d7a5ae035ab58c8a111a9580eb018034ad5f490c0fe56ad8ed21552b55c72f0f0940de0b99036ad530c9c37c820705cd5a9e39785630f095a8637796a0ad4b0edc1fe56a386560b92b50c32b0e495a7e19586ef05c55a76b4e8fed02424272b4ec113025a40d2b4dc7670d1d5a66b4c8ec702e23d02b4cc17702de427ab4bc5991ccd5a563b8868ead27121402456919e6201ac89a568f823a374ab46c40b081a3ada999c3310f864ccab45c17b027a013422e8060ad130f0401b80392c1e4ebc074821d061d5a1e01c960f27b95a163769280ad071e3c0c48584ad034a449418034acff113401b567d87961d2c3dc567b85a6091c10456798ede1b42af0c51902965782b3bc30f27920d0412b56758a3615faaecc1452bb159ce94081daabc30d1c084405182925784028437f87960dfab38c4af245610d40b684f30ad559be19482e0acdb01ec841562d910658b446484590d39584623a9610acd700b4a17545da8ba06fc02f566988c60972b33d3ad0a6d5996236801eaaef09b40245451aaee12f23bec08528a214843be9663aa02139c05b56618bf210dab2fc5b90c1d597600c810aacb703542c581d8acb3093411e934300bd0dfe3a5837ea6cf0fac9b35657811205e40835655864e0b82b27c1530095593616c8208ac8b053c1f7839eac8708e40ef8208ac83020c07180b8ac6f198c9e1562f8bd21764368562d895e220c43d88c910e615b42b4816d09e6019c21d82750bf61a8ab13c1c32455586e24d84992361562e230958aac2f1d3432b9354ac0f126c23994b9266a566241fc2bd075a20fa300c5b70c0157ce1a3825aab73178424894a4ab6f013c22e9256ab53082c10881e305b61b42ad0c12f0b2255b6285848127cd504e2258420a82313ccb0d53c383c20d1c12e53b98bae179c9f0854e889f115c22782710cf94e7e0f08256a70b217c45e8678a5db0344280526d8bc21a2a92cc0cb2689473628f84f9011a132a89ec6f309d53e2e0c3922a8d671d9c34544f587ca090415c44d780ee3e2a269c4d70d66134a176c3152b51037e06284f481af037c17680d6a2330c5c38b50318916107a803c0c90b013fde00c80b89f3b08b4786d2ed0e313c160f0820e89ab12fc26a4eed8816504a773c32f07f93ade06585029d5306741684e8d890e1092216c4a308593a260ae80bc9c5b1b6438b4d218a8a1bcc3b94bcd8aee2cc61e2879c964b2c9476c8ee50b8e3b9a592cb250b9617347ae4b259e3a172478d4b23891e581a590c5032ada1402054c0a9003d2c560ef8b1388d6007a50cc37106ee0d945ca4a17942e0d8450a835714310d8650b835b06c22c5254cc47d08e6395a07bc081004203dc98f8048942f285c589836d16492a568688e1c93cf2d8c25d8b468e3747348cf843f23c9150e0ab839a8a7f14fc59d8b2306ae2cc229fc53f164a0d8c58a453f86ba0dbc58940bf8a7e1c6c05f846f08ce150c3e0962d152a1ab22a1c0bf0a7e1da43b089e70a86075a4f3c5190a2651dcb22939f052603240d04603816644f229fc6030a7e)))) (q (q (ReplayFast.packedGroup 6 0x65403d847313d65f5489897c927465fdcbf9c87d10b249ac86457c9afe60324be48060afe7092ca0f828f2c1e5f861949386a83f507c03157d580f6065425995492aba0184031816d2fe65f849d197d4afdb1734bee57d5a0124504bc78f9eac1f0a2c9ded7f3061d433e259955d01da0bcc25997d500c527ae208844d13d633fc20190cf17f533febe4803904725554030960f03364ef49d749eb807212cc03197ed2c19065603d8411006e113401b80350c8e520467f819513d55ffe044801e93d744c423990c924d6173442d89eb10fe06ec25e419589660654aae93dc99ff4d5c67f85cd13755ff601585cd04ca4fcabfdc2c1058a0832898c497093244c2867c5cd0b8e433abfcc2f904a95fde25e97cf2feb166c8a657edafda5fce9ac804eafe35fc485153bda77a050c9ac804cafe301ec8a357efa9724812bf6c4b3032a5574bf157eb805652f2bf4c15900955f9e0718083016d5f9607482d51d115f8e1238239061d5f8607493c8afaf0514085419383264ef4beb57db81920c3abecc1e12c995ece431942ead1317f45ff556f803e020c9e449b781c6020c069410180c6119423484b3003e097c02f80cd0201149e671840b095e55bcb44806326ae49ec2248527228e12bc031840b26ae49ec224852700f6428a293c411080611cc20297b32fb2419c82385c724d6217c42b885b117a21fc149906b136e195cb0f977d0cf2149cbed57d9a28a171c2398405219249ac42f885710b622f443f97cf2286552480480430526452432b961f2efa19e429397d8af6701ecbd957dfae121052bd9d0a120a2171c015826527e6195c14990a4ad135ecc70a8ce32ade01ec6ed802b0b9a09949f986572d1237c2beec65727e555beab797b0afab5524aae97d4afb74e8c83157d9a7464502bebd745033555be257806308164d5c03095552ade5f5c1458192afaf12bcaae954900c6102c9ab97d583c2012c9e4804f2cf6123c0b2556f895e0184aaa956eafa716549a9556fa37a012c06680f903354d2622493492ade10dabd8d7b11c295f3e24c85950979064e0c997cea77b4ef49f157bd848e5ef2be8c01904115f3e9de830ea64f0a5c9934d1d895e5e72671cd1d19c6356aa9fc8bd2a7e51ec6b54ce38e1a1c2c21e8439087e338c03d8d1ea79709a49e557cd882614e2bd9cdef00f6387268ed7b31ab210fcbe58d1d00f63382be5c40b26ad563e32b958e8027004c05057b3887a5ecca9297c988ba013abe1d0f921e63fe482797c31f1d5ecebd98e4eaacb1014ab257c7911e5682bdfc1e12f7d0926b0f887a847708ec12457c581120432bd9c43f2f6644b403d9086af87195cbdc57c180f63842bdfc34704ad5ef616b8208af7722f434057b980861444a53954c8023207c00881faa6bf56843a6935eaf6f4cb43eec8430fb95ed6042814501695de60219778af6710f42579524af6301ec6f3568985265322080c3bd0202066a720ce5508823902a92c0612d12018a7f7c5192a493d9609581311efd202e4058f65024a04cc7f74f6590163d947b957af84224be415c57ad85820b1410757ab825604dc848575d82d65d740b357a988fe009409097a52f4f49c402457a58a1a048429b57a387d60e7abd0c46108de1a3abcfd22b03025022bcec70b0e1a10ea838c17b02113de6838813702663de2838d07102623e0abcdd075026e42babccc4c109cd5e5e024931b082d5e561429793830a017abc8d74900795e3ea5c880f28f13e2ea64828505023e2c2579749089210dc21a803d0e1648943679248a3a7111421f91d2af1b0fac6b7c3f722ed093e1f8824f057132fe6b784cf197d5e2e3b8868aaf1352e498d9440af0f198c34650b98b1a166485c5785a15604cc7c35783ae9253241428281245612bc2059745006a4d5c07488cf2eaa1c2c21d5749849a0944a648285050248ac257840b05124d5cbaa843b0e1617e4ba45781889a00e2bbfc48d0d1211bc2a7573988ba5ce2bbec49b09795dee24c97798a2220eabbbc50d0a1640b2aafc4b32abd5dd6288817101e95dce331827d04b55dc6331827d2be55dbe16382c302155db606680c901693f9682981211fc948662ca859f24315dae0b6877f0ad95da61238034a99f148ca67548f84ba523c12c5767841e56d434857238cc65c8abb2c2d91e09061e259818700c95d8e00e8208aec316b40eb40678966019abafc2d304215d76042810caeb711742348690aeb31be417157578d721b1c2fa57558e1a03441875753872e03ec1cf55a38ece568aac1c70b2b055396331825d2e7e5392ba8c38504b95d3e246877102ae4cdaba6d4c704f209eca4f5403894a500aba5c5fd0f023122ba4d47324655d1e37885f4ae8b038c01a574381925022ba0c0c901d95b5616c8210acc7033cb3155638056558a3bec13b0ef9585e139961683ef009c0fb55718d8655c2a36c02928d900560218014a5cb4bf4b6a4a1983524b921b0ca1906c1541e288950681ef046407b561f88ee587aac0c48d2b0156ae18a95aaadbb126cacc54978056525aa4ac3eb292919ce22c8672ad8b0c5cb6e56838b525a0a861c26b218502fe2d580beab7b0c94ade553f88fa54faa1fc029287d23e61db88f88ab30c5cb6244a389461562b55c3af2d552a6623f8a988c6f16ac31b555788fa555aadac3892b69570e18b95c2ab83) (q (ReplayFast.packedGroup 6 0x195c814850b11fa05ec8ef81312bc245aa9f9cd591ab61044bd8984301ca479cbf0865723764fcc220843d2496478aa1bcd591ab61044a1b938b21de10f4935885f28f622f4a9991e6b09f149cc238d591ab6170c2e385cd23c643bca40960b01ca6136c2697f0abdf0464c1295eeb09b582c12593433097077c10557e1ac1653fc2058d1d26ae5f82c1fc45d08ce12cca05983f0aad612684b85cd209d611e29380c7308b01d48475843ac1653f2c20d2130b96440ac1fc7690b6560f632b9276adf7171c23f802508825beaafcc4cf0a1657e2838c1410a3241c2c1dc1330e8e4d52bbcc49f2ef160d6c1a91f8b04f43e4c138ff8b0730b0405c58378b9a171c87a58358882470a287c65b0a1e20eac19c62914f160c61128614b05f1464086582d8de217dac0ec49b303960ae0ab8552910b19b412c44d581b2221426a582382f633faab1c325061d45fe2e595628a4f01e4063c527226a149c06398232d1640a48f294ff28f6593c8bf9828a8db1434a3642d585aa02f2c14c0431aee14448f04d7788fa43bc8f08d7723cd609e32b9825894a5de2c11c5271c9d608604384e6b037169c28988e29aef1294ab24cffa7860d1c09f846f0211149e063852719fe10fca7f981b087a1044b4593731aee4e2cc10927b88164d5c93d582188e610148e491c7239e409c7dc858d0526223c7fd4d77887a1c6c6bb927ab03f3fecaf89478b03b195c34f581b887e10f49e2803701d606fc026935929fa49ec6ab535da6ba19eac0cc14d0095604ea5c88951ff55fbe0b6922aa21f49ac2e6826f30253ffe0a681da9ff71434267811d0a6933fe063852728f65fbca7f93732d1633fc8a0914308e61014551887b20120a4c8a44cffad1653fc239840519fe593c8bf8fff154621f443d885924d63fec14991049fff443c24d8ffe99ff5a2c9b9964f22fe481c67f90fcafdf5a2ca7f84732c9e45fcc0b920d09321634bf7887d09795fbe9b9847310b25fbc6bb8d791f9e440c94e93ff2fd61174909955500c206049ee5817a6e6481245bc8b70979605692497fda7ba00d29b5c70d0e12160a86cc2690e9a19ea7ffd0d90cae5ff47ff517fa6d60784360804f08c6523a86cc50d008611cc202910f0cae0a4cab288b527964362887d10f22fe49ac2e6826530271d34c0358118bfa270a293c0c70a4e10f4222843f18ea31cc7308e43301f12bc21b922b0c1206140c093dd249200f2293c5271c2960262fe8630ab4f05ecaf054218e9a048c29b4aa389325082426c17b2c01149e73198091546031ca7f84112c165ec40738c750a4e092c01c8449109a31cca7e484d909a569ac06d7092971569e2398dbb1cbe3974558d5a729712a8e0638ab102a2039c63a8aa3058e0b0405a4aa38822031c55880e72f624e2c9ff81511cc653fc5518253047e11249a1805f03a60ed49ee89b72dc25f9a551c0c702a21044551844d299248ac10e934305aa0cb405e81db301715141cf4ab19cc62ac4c04d47b1cca33fc6ff4aa395461044201963916d92ac606384112f622ac42938c7318ea0394b0597f1049600e4072960b2686071c0df81df3006083431c93c9044d600eb6782e50dea154a558cc73018e1044bd88c7501ca582c55897f1a792017a558c0c729fe1044bd88c752c16149c1258039038a4d0c0e381df1cbe082c3218bf315621da43ec4bf395da0aac5ed4ab18b26399a293cc7518e6031c20897b101ca582c73194ff2fc21414226852700722fcc11c97e32686017c55883c30ace3012bf0c40b095e532491581852686088411297c9a67a10eabd8d60b300600d420584af1a3a08e49ab94faac1703acbb455a78b1a5c22ac7c4bd2a7f22dc33d4c79876a0fea293d4ff1c8e125ca7f8c7b1b7e391c63c8e73005253f42938e74a86f4ffc0738239048e600c9a1922aa53311f420c92990d01433e00c80b49ad3195c250883a9a63195c250886e9a3f09a43a6958e9a030ee43ce4cfb8286012a671d4b9099e04a4b05885c99b3183421d4cb5899e4272149c043219d065632b867e81f31e443a040c799c6031c0ca8c6f1ad2348c07c8d0d24d654fc42f40f98d8a1b0418680f8832b031c68e87090e1a338c2398293032a34c466c8d1f092e32d4680926b10b621fcbe784bd009e34ac2c5845d08c215fa65ac6c10096013c22e846300c24f040b68cb52b4d33362c584bc996b2c8c694804b02b2052465a978f1999065636286c1061a50dc0ca807b19f6195cbfe8cd501f30784025804f08ba117c2318061003e4f0407c95a702b2023aa1bc07b19ed4ef63bd87d08527031c62e807b18c5065625a87090e160a4c33486b0818f031c89a80c719c60654a1b947b26d6479c32b97fd21dd4dae0f0804f26d6117422f955500c2018c00f80cd2779583e11590eea77b4ef4be497e1006950de0638e4ea83703a4a0d541faef23742293c5fd0b8e195c23e841927e622cc42f829d286d06568f280c799c6149cbd897f1032a031c83050cf8a1a587a063c195018e51ec8674249849212f2867d051214a33fe32b97fc818f1044c01941f219e33fc01997e103c2583c027820b0412031c22f9520a19f12ccaae90cf01d2583ac03c85f300b22f433d5803806e6006a40844cafef1734ab1560f851e583a82bc5cd0b8e415abead70924d55f2610e8247277927aea3d9148832b) (ReplayFast.packedGroup 6 0x51aea3594b8994709ccc4180590486328c1595883b0f20162c40c0d5014561e61f59428b0c708dcc2cc279055d43ee0f096b69ff33c3cc2e8f6297c75c0c02c40f78cae19e202cd8270a5203dcc318059310118d68b581311f8d0166036827300b20fac8b5405980da09cc8b5806d30b209c43378411080618d487d8047004a11fc20c885f117a215c138803f080a01640ab8f8f30f243c202ccf8f04fe19a49f58a2f2e32077402c8ff901021f6a31ac47f0cde1044201806d04e26164012841910be22f43f0910121f643e415c8be30cae08a433c87b10c69618ec13986301ed61c613f93eb055e0774c385863b0c66206c36866f082261fe2018b6cb0fb142c299586d8b9a61ae2e39100b0c701b4139916b0cde1044201814f30d661662e3827122015c7eaec846b2e3d03dec13866f0822009423f8b250832217c43088bd0fea03dcc31986d30b2012408783eb0cf61d0c1cd83471d5a0464748585981ee6162c3cc7470ce619e2c31c0f7004a11fc3378411304e2c9420c885f117a14a4c3b867b1e7a1d248b540f7804a11fc3378411304e2c9420c852930f203dcc3b98631e0d03dec3c8529304e009423f866f08222c9420c885b10fe21843fa885f117a100c1f5987d009219f433d9875021e11643a18b3507361ecc19d83471d3e03dc75d587d8a52609c012847f0cde1044592841910ba49bc20182711dd6011c53c8157027e3b8475187470b325e92c3dc6692e3161e6c13866f08222c94201986d16da61de13882731dad61b6c13866f08222c94201986d16d961d633e8457097961b60a7986b808e29e2c34c2d930d9609ec34982730d609c403690eeb0d761a4139986b304d61be13993f0b0d70914b9a93f0b0d361acc13852930d161aec13806d30d60944c37916b30e70944b9a586fa7fe1d24012847f30de21843fa80490262601c7c7587184525fdac37d26b21dd61b6867964cb0d70914b9a81e104125adc12786f927fe0b92c2ac65730a961a603691e8b0cf0facb8d586581ce4fbac03c5cd300e49aac2ac74902624d52c13d82704e60944c2a5827b0a2094429498271dbe49acc2a9863804a11fc43087f50092217c45e81311d0e3a7c2e6985d8e9219eac13d85104a214a4c139855ae6a3c1ac13c0251e923a4c3a4813126aa195cc13585181ce094401a584fb09e3a2cbc48f08b09f04c409b8e94b04f4df47a357558b864d8293bd82721e5472e09880488e1f09d41574529b0a21c3c29482712396111421e924d21dd472e21e924d220114a6387985130aa43d422285c707ee10f4c29985f21de35646ad938b1f7a14a48e580e52af25714919878d078a479c0eb865730b914a67de802508fe10142d485ab23c2477cc2784a7288204cc2678528a39700f4126823d07ee009423f81db28a6571408797550092479c3f98657117a49da338d85f087e472a294c6710a5161862e69100aeab0f14256878b086a034428086cf2ea9617e8f184412375617608788fcb0ab61443878f43088a3cc2c29c43d24994fee38387090fad497e9ab9248a1eb01b48f14ca3992e325413d82792492509a387d85107ee009423f985d1946497c13882b9056a08a413a806d306e43d420c827f10be43e445e88c90fc2195c25493fb0cf218d43bf87430e1e1f4292fc66f0822100c0368ee5b06e2db2651d85d30a20fdc337802508fe1044592841910be216c45e87e110fe328c13882b9056a3b74772822904fe3ba4bbe858b30a9328e012847f0cde61742089851164a106443087f507ee01240878ca319363274c2985ab1e665e2409b81211d2245ac75680e7010a497caf49454b0a7043c0ed80e71d225e240988f3322d61da4c294ca3804a11fc337841130a22c9420c88610fea0124087885b10fe217c45e840307ee5f74c2f93f50cf62fec22b8743097a162c29781db03ae615c3ea803301d6614c1e28ca3056d617e1fb971b1ebd61761fb9428b0b705fc09f83472741615ec2b81dab0a7614c2a9585984e23b72c2bc0c903ad615632b86350cf21c3c3a187d8b0a75a143ec585187ee094415c584faaae515e8ef84cf1f791a061fb825128ad14a601f885f10ae218445e883b0fea1a042948048b09b533c08658239e625ed621f8f24af2f11742c0577b889200e295dc0e72575585e09b9616acef0a1c3c686a8aa4f17343404ca3994632949ed467188b21fc493787ef10b611f43384d77804a153c2aa84cd021e5e5a293c2d92f69031e301839e8137149c8a38527018e11fc89a809b219217341388d77087a111421f9145225a12bc3028437229217ec24d86570cfa22d443a95270d3d35de13885cd004a5f744f5409b8a4e031cc26937f2292195c89a8273222e11fc012803f00ee4184c1190091aee3e7c08c9823201202040f08d271a4a44d4208840529fe5ec4b05914301aa0394bbd96770ffa026cb214d77a26a01dc83084111aed61362939135309a10f4222924b2289613629380c7309e349c692802508225ec4b05984301ca452432b97dd27ea170cc269144b09f44d4c23c07720c135de07397b08a4f149c6bb91e4b0531124af0c253047e4d0c02f93c9286f26dc9f9c4ff0d7a1304bf39641029e0b8a6bbd84729fe149c063847f004a09ac8f0984f286e3ef49f98d77096a01840b6817b284640a26bbd1e104d600fc8f398291aee))) (q (ReplayFast.packedGroup 6 0x5ec445e87f510fe3af40248137023e04c42279807097a3b247508e850e860dec2c58519010a35dc932845f03ba007ac38c9e104e209cc8b5807713c2016482481e12f6209f4080584fb09e0122c02d531300960e674897891e655c6602c847f004a4df487d85c30832217c03b806d117a5c62bd8c0772f6160de1879277056e5f761dc86acaf6301b47604f659eca45aa93bc2832f61362e1639838953f01b476349e193c25bec54f49e1804a11fc02c9277153e362cbee9871306e106443087f5009206c4c1b866f0822100c5a189e100665012c38c289309342547fe9098afbb01dc6c58a9f051249dc02c847f004a415c20c97dd10be218442d905b117a1fd443f827d0092601cc3a80630e86162c297845d08ce35dc857583f82ba60fa6c5c251280a2a7ec24806930922a7c121927708fe009487d97d90b86362ac24ca9f24ee016423f802526fa43ec2e1841910be22f4b8c806d2fba4262b8cd5331da13fae35f872296131c2c3838650953f49dc23f802530922a7c584986d00d2362e03b989308312c2654f984924ee016423f802520ae106443087f500922c2484a8f7f1ffa046484c987b1fd52c2693b805900da623c742866902325c647504a9fb09249dc23f8025153e61b4034807708323cdc4308ffd0fea3cec024866902265c647564a9f8cde1044c24840324ee016423f802520ae106443087f50092043cc4a8ec5209e42547fe909930e209fc6c58b0900b62a7ac4ad27700b211fc036988f1d7a323464598710cd24fac13f83d907ca00640f2825b061e0e0407180b4b1273a4443081252a7161261289277004a6124ba1806900ee5e7c2e697dd1e756126128927700b219bc012979f311e4264c2497dcb1230fb415c588f804a01b475e97ed1da149dec0296fb24ed6236bc19780b1170b041628208adf7090ca025277b00a0a24138805908fe00942029257118e09f423484b300be57cc12d83410336032401a822904a244042e3841910ae5bec03b9276adf74134b7d905ab11309ec1ec82aeb107151c2745805b1066012c43c0771e6d620e034986b80ee3cc2c02c0591d8e01b484757b1850e0c3abcfc27f05655d0e03480771db95976ba18060abb30d1caf9825708de5972ab1d25b0e461bb42ab53bb8582558a9b4c27f27753b9616c96d52c9a00640f192a10175362e1ec8d8b0cd24fac0cb825b003203241c083830169362eaec846f2be535ce47987849a131f1ca6c445b87da0ad202cc05908b63b94a648d090a52116a684cd7330bd116e02c841108b63b94a648d091a23090cbc04d099a220164772805f0302018c23494c908b65e54144847f082252cc68a82291a1209640ee97f69a2b5324bc04d1180b23b9402f818100c611a4a64845b2f2a0a2413894b3280a342611492331a2a3424b7d8d1088b70164772805f1a2e116ca4081c52895345e1fb944a88b7009422d805905120944772979f1a2e017c0c0806308d25e549b497b09a2f345cbf68d8aaf6352ccc0a579f84e65e3415753bd8d6e1b0438493bcaf2304fc0e954b385860b1412f5287826e047c8155113a966571494386b90f3d3ff632b93f49f3b4b8459b8b7b0f562dda772c27d00b1116e8898f9d08b601642088ffd0cde10442018ee4a2273e74139916b07d6016413e82b49f3b116c02c866f082235cc7ce828931121134926840322262fea6b9c43d088a19c46ba8d73095e5e44075979e9f3b116c02c84111f3a3ff692697b1089a0394bf04f9d88b6195c0128f9d2fba4fd4c304f9d8cde1044201805904e25014ba4844d30d62fea7cbc3211f39116e7cb8ffd00b2601422d80591f160a24c4358059f1653fc8e4540584fa0aca7cbd40500b209449ff828929fe3ff43a398832f126014c038f96b00b1d1c012847f007e101432b97dd032a173445a952d30094a662e692989ffb14a47fe5887a3ce473e21f91cea393478421f91c89ffb3ff4a02c245280a0162aa7c3eb055d3ff602c8289310e0164a7f8f8b114e3ff4882920f24d6216c43f847f30de479a7fec05929fe229c012847f2fba173487f8ffd30de43ba7fec781004a5f742e6865700b211fc01f840510fa220c43d87ed2662216443788c9304a01240ca954f0a121a840878743099a09d4031805f08ba05ec2ab8ffcb113231c02c588780b2620c1229404b0df164c25e5405b0de5012c41c27304e2016412890d730df0fac13e82aea63711fca20931b287d614e2e6867cb04f49249199858a22717342e39112b00b60ec7ca52ff87364bfc1ca4ca3894e20ea22dc4a508b5016665180588147217440180a297c760143f9463580da3b7a02ccbe300b219bc208863508063b94222866f0822100cc308b6c8c9f17dc3274ff984a25dea5f1c27300b22f8c222916b07d609c4a1490ee97c709cc7fc8be322d554ae37c952a97c709cc7fc8059087e45c4139827121ae2f8c8b24ff987d609c431a942922013d7e93785389947614c02c4be3848a5dea22dc7470cae11fc01f84050b1e142ca96845b116a104c07b463580b214a621e925480b314a4012847f00b22f8c65198831ebe171c20c885f10c222f43fa983d00924df47fc806d0c693d7ec418ca317c60164c138529004a4df47af986f00da45ac8fd985523f13d7e7b08e991ebe6154785586f80da3f0a651cca3310661bac42c2752c7d) (q (ReplayFast.packedGroup 6 0x2c127e2d4c924aa4934b3c844f08fe104414490a331023f14c46822900ee47f487b91c123ee626487b917f23ed361e65d8d0c99e333541368cdc969b33cc67893e31fe12c1603184b308d249341449773296661ac5828b4529621adc3618707169a17d45a4869b1686186c6c35899801a525ac40c47f004a049402487ef10b601dc87b97eb23ed3f167e280771f1159e613e9679088a1864a64985eb0d7017cbb983bd2bb5613e138865711f959e629488c70ce11d763ae9678b073043408383830571193e383870b0d6e1b0c32752198b3648627f4c59d23d53db67f4812502263db27f4cfe902323df2969c6c125a54dee233845d28164dec2aa572f80be5a0e15b80c9065e03b2b2dc10d02d14ce60a782d9072945ee99c81d29803626c764812b1e11136e26d8087016d2b966008bff0c462b9280bd017023e04dc81f5017a02e04848bd561d846e5352ab5d2a10d9a13b2a0cd56b02154446a1490f584860784a0c90fa9eff133c9024e83805a525a685c2430422509c1649880846f090411b830e997b5874b41868c992b52e442e926f1006133cbc780811ff605b4b2d809c8ba332542e890f4997709b48b54c958ba23d0a646c4190b861a2a642c15707d61dc41cf978b2d525cd22e8c5d129ae3212643c06d00d23dfa2e8cc851e723234c3985d12f5e321c64a978900da477a64ac06d22d609b48774c8780da3ef22e8cf3930e6321423f8025091a1744643806d22d604c4c4c4c87ae5e61cc12882b305720f7c036916b04da09e46858d0d293d174679c8c85191a01b465d8cbd30e645ac643847f004a5b9c2e185d10bba10649f088610fea0124087811f31523dba643d72f30e601b48b5826d1f1d321679c8c8d190a321cc539111190e3a0cbd78c94a22360e4bc480771d913a0e6438251314e0ae41f6979f30d63b147648ed32c0e3b42643c47f004a61cc7498e8310c21fd4c2797af190d3a0ea5c8f3e990b3ce4646847f004a5cbcb7385c3083221843fa93f5190a629cc528049192b3c1c1369110990b323479c93f5004a11fcb7385c3083221843fa85dd0ba25cbc6428c870092043c0988119192a325c75393e13151321e783826d1dbd32162ee85d108fe00946428c8731463a2c9f08049021e047c74198a9acae531c13c827b049e0c3ac53ce9100ee3a12bd7c2450bc25ebc93658a5824a04c476058a3891a4fd4745826d1d0e1784bc3509780da01a484b5849868e04329d3c51902ae0d1c2a1810b0eba1dbc00c808d274e0972b41c66330913236646968321e9627e036989eb1435674a47589f80d24252b41cc8d30a2535e0368069211d4c7e99796bf03b532a6374877689c7123427185570eb2535a646cc8d1e72627c98f8f4d08fe009479b80771d9a6284785813700921fbc42d8419082e170c26680e729463ad401a824d048632ac654958b0d1652b43a196c12f5259042cc858d24663d84b418f54b1433ce498f989f195632a420880e7029e0fac9ff989303a6090c15a83c12466020cbf381832a02139c2d686cd0bea1aca98fcc8d313e3cdcc5198a11e1632ac654847f004a039c0a8987b03a64ffc95d816d048609342d394eb1eaa01fc0428eb5023e1444024931f01e5628e9fa8f38b14301dc766589fb0a23cc403b8ec6b13b5f9c05d82c7061d5c4628981512e21626e09681371d81626602487ef10b6625ec028418b12b11fc01297a7826e5e9cc475893829e0fac0ed588f8e964e3ac43c1711d595d0e23785569e735d0c79c587b81ce509caf35743889e01b48f24f39889e3d12646cf39191a5d0c03680692e06425279ccc8d0486622cba18f3919564af40f0827904f65ef418780e3284d3236ba18c8d04da4402ba1cf39191a5c04128826d2e8601a4136985100da413aba1d3ff22235d0c75e4f39991a09b41aa844f08223ce47509110b0eb1d2c29d4f39b0ea01a422780771e7161d6128844f30ea01b49ff9096b0eb09449ff8eceb0e358acc1b5849868e1a3c3b694e4b00b170cbc34c9d8a361622646cc8d00d232729f8c449086932766468c9d27e2113c208806d23ee358c6b29095029e039c1f581d303b64ffc9fa82b504f609fc91997e703064aac94785ad0f3e1d9c3e8557384f65c1264ed3f104a201b4b9a8ce519ce531cc0282b8991b3234c43957304a201dc64e8c9b057260141594c8d9e86094464693ff1d813236128973505720acc6468c8b300b0f641f293db806a038c9ed579bab161484986571987be0ae2b04c771091a1a42a8cc6c509cd4fd633196949ffb12a428881772c113a8612190fb03c2082437c85ef081e1b1c2dd948f13c3021400f444fb00a278402c847f004a61c422782891d4245acc24812b00921fbc42d84190b8e478a750c077089e0a24c3889e100b211fc0128ea10b8e3ff445793f510be218442d8457117a1fd443f827d0cf6012425e80630e86043cbcd858b08ba119c2aa4ea1b00a0164850444fb0e260144f0847f004a113c750916b025601243f7885b0832171c0348f369d4301dc227d871300a278402c847f004a1044022844f22d642546728ce70b8e106443087f50092043c7b293b72f5602149bc8fef077a3a84126923301c6090ca754ea199ce339401c844d081600d400f80e301d25462227d8712e3261c4c0289e100b211fc01290570832217c430885b00da) (ReplayFast.packedGroup 6 0x57f47218b4d1bce2d346dd8db72a622054afe8b4d04fa398414485fd031e114402f8e2302da018c259849b1cbe1654664824d047a4f8c6e9954d0222204444e98a508b6058453f418f9b76379c22180630966017c72f97cf10fa2044aa68dd30317063c0c592331b0d373e03b9086969b36dc13e807700c612cc84f847900ee017c0b68f8128462d347f64db79c9e20546db95fd237536de847800d1b6e54c413e8de30906373a005c00b285d2cc62d991e90b2e1e045988c269c474a2430a803505ee5d026e7c0630512373c5b0c5fd096647948ef98a9092a17e42d991e90b2e2d826f1cfbd00be05b46e79423169a40a26e7c063096647826dbd53123c5205652988151c652d360c7818b24660aca582c5650d39205658294b2892b11a422e94e0801b54c49d795fd001a12545a682891bfa43a42428273080e128492b827d22d611a425995f32f851256afe827104de12542e48e4f08ee09f4031805f08d212cc7e18e471b6e378c71195f304b6373c1de954d2bb6205421e88812f9d3f0e22185fd1bce361c11486310fc2220cc564d87ad0600d224ac6571b8239547248e2b093611dc203925704fa11a425995f3283d00369d795fd2a6200348808495169b37fc43bc07720a1125632b8dfd209e3e3c874803f090a0084092804911fa1fcc3f585c31192218c32b8407094217f46b4869f0d3a09d4031845d09661084879843d1b0d00369d786572a621254114824d047a5d24aaf8b4d0b923f0c23b867d116a22e445f924710c6207c43b87f504fa017c9f1800d1eda373c7238db72a9a378a7b6c44330110036011804903f63db400696de9f872d342e49531275e1254114865704fa393c01184850cfa22e440f81fb03ba04025a6c2892a624ebc24a9749049a557c453823d0cae3f0c23b8b4d1b8237b47248407283e4f8c02f82ad154206b459b4b4d88ee0934aaf823d04fa2d3402f4fc3aa624ebc24a824d2abe5d2411e86571caa46fc7e191f10046121420395ef205e4f8caf644958cae00e421e8447304a172413e8063092a12ccc2784772a6622d445e886310ea220cc358de7315b5f3c72f586b807e01dc84384070bfa53d441e869d0aca427ac27ce4f0b92195c01184850cfa22fc3fa8049211e04947de5825a3c63984bdcc07721415cbe2438554a75f294ca9898250cae5cbc24d8477275e09c413794051b6a3784710824d2e92495c13e955f1c5e11a471b84072be65ee46e653af94a64ebac12c8c714a654c4b9798af08ee6094c2795330b924ebe9d78df8b09f11dc24d88b5117a218c441984f30d6378483b803f080e110cb0f977d0bfa1574215586baf9e110c03b8e2eb09f38dc03b907eb04b38e403b9080b02b17245614953929a07cc4a957e18b92613ab97d1911c6241e486f8fad0b920494c2756af81961412a59ca5323154ebe03b904a960b294c5824e298b6630b2582c07720f507f616581fc953304c416596af0091294e5298a99249a5e0c2088b04953356dc54c4cf1837e0182529d5b71c522a64a1380e52fc2090cbca8a5308225e046788c7318ea6052678c243284e0a046784a999532294c6ff4e2984fa10449d78e28a83f39cc6f697b91bb14ebe1288cc9ae5e00d254cd5b71531331e6648cc7061d476e21f844523b53e2e259955c9c53532402f844d275d2a6654c828914a6399254cd4b3153262b471498b129661044463844d0b9a07ac208840317f538a6c3594ff14a6101414482511f16229cc58865724d6215c13e805f02f638a4a0f8e529c5361ac02f817b24d6216c43f88570cae53fc52984052fda374c25e826f304a0a4c2c58cf11c524d9c73458b1a966294c73149e58bfa2792bf6c02b2fd961aec3598af8966495ac35d86b315b294c7278a53087e62ae4638e42b0d7294c72794b314a60a24c468de71cbe398c2ca97d4a96762ac128974908221134529929b04fa198ca598c7530d562aec55925698af316462b830eb157104425795312f0162a613e94d2ae8f103c22f846d0d1e5d1c34658a7a66a5faa462c8c50d39617e2228e609043200c4104e419c8210fc2228e488ce3617c2228670b14b15b43c08e66b14711cc23d8e50b13703b401a5899afd63982c46c49b093239d2c40d66f0079045671581151bd95e4671281151bcd2b0e5b58ac30c462dbabb8c68f0d16197c2fa57538232404ab3cc39f2ea6058a9a0c1812fc14c1e0bd9790a3fb1af498351c187ee16ac0ed4f699ed2047c09b8f72a2ff5d64b60868a996b32d47c050f79dce00d27e2c8c90d39361e2b294f497f317d437c86f71fed2d3603b816d1f0e42cca118b4c94a7231c2088a53160b54c42264a5384fa2c14208967924aa00e4126805f00c611a49c5924d17ea52cc0f49659006e1adcad781c7037e0b9c2fa940b1b0e343c2e58bf914a5361e58292550072018c23494b31aea5962678c05f038a0aba5fad25704fa4d02529cbf514a62fbc2968fca97f32e8c529809917dd2c1613e9255249a59e4227828900c62c145fc8d8700c612cc234805f249a5dcca59986b077a0c340cd977100ee33c26c3c2892cf2113c926925500c62c145fc8063096611a402f924d2ee652ccc3583bd061a361caf9819a97f311a4a6490a300ee104420191fd21ee47048fb82590b9617f42fc8bf8960b3f14a6492552cf2104414480392512))))) (q (q (q (ReplayFast.packedGroup 6 0x349626380cf011d344e3768722998f316c69f4cad888e493264fc06d193d0c06180806d198e35d46564cc780160c0403c8d2497530b0cb9f4b9b88ca018a5cbc4af086d0c0663984951a9e316c83a807326e640bc36586bf05fe0bf417986cf06020b0c16084ef1aea331c6978d7f19ae133c689964f1a761dec1658ba9172e1d2c1ae8d8907ee2e6a83acd75092a353c65695b7013540be0ad814d205d416e245929c9a9f35d46a74c9980da3262817c6bf0d9e0b0416384e701753fce25893989f8709142f082109c471dc4c154cfd89224a7267cc153269933d60a08d7a99d71974246959e99c3095401a46a18ac61a8266fc00b0135334e16182c119a5336e09e804c99a70fac1ca4ccb8912177c3444c8b8a26155a62dcc5b0536125403d807319be322c6ba809a99670b0c160896b06ae25da630c2ff05fa0b14161825704ba19a414c4c5b9f86388c036807118b631849498cde98c33f0c711807118c201b462d929b19ea11dcbe58ce119ae334c24e80412de610fc42e926f19f2336c59197e919d6012c65984cf19fa043c66584590a7133e67e18e2300e231840368c5b19ae334c94d8cf52f963384b79885f117a173423b82c504de54cc9f58cf89f87002c6304ccb880a2c8c0a48ceb28d6332a711c2c50586322c03b8c511bc759a40274dcf887e3ce26c3c2c3058e60ba0fec02703f935f62708d8a99fb0b0c16087430e9a1d1c66d8cfd07da0e5a6bac2c5058657da66bc24331153246246950898c3335c64880771aea31826bdc5192edd35d624a8d191aaf4a6c04d4c91992201c466b4d53890611fc8c6400f891a53bc3b5868a80130024007961e8cfb120445a888f0cfa14d42e184cd08453456042834b2fad343e8f7859123e933262f29222984f04a471a487788fa21da5fad7b311692e2e43e8859312d2d862ee9650969b10fc2274b31a512597c2fc820a94db119c2ab4a5388fe628a46cc4752c2221f455140a3899e028c20b48cf8652600a463c4752db9231628a970c917f198ca6e44d7856a0e14b9c445b810a5f5a228d539117d08b6a53947883170c84116400badf6002a079d4f12c11002e144800b1af6002cadb8c75001634746ab800b08a253fc6b8800b1a3a1144a7f8d5b08f20a2445386c10316110c687827d00be05b40bd8cd10a2203cc6bc977306a6116c6be859330de1e0446c418b8016062cb7c8d7488a356dc0058c7508a2002c03b8ce888a3356c005418b8016294c6a240f388f200fc20382710b9235a445a95328017294c144800b01e612546a940f380160a240c580f308a257f4adb8e4a88a3002c0c588c481e7062c00584d701e61144462ca530512231226bc4d70316002c14488c72bfa01dc84648c794a60a2403b908489af062c0058a530512135c462c8c7230d135eafe91c28317002c26b88c503160a24079800b00ee4292462c00b119d1146b7c84508317062c00584d7851256dc732418b918a5be4228800b0512062c87c807720b5062e005818b0512135cc5790b689af01dc14498af23e5062e00582890316135c7e3418b893e2314b7c800b051229b484c90bd08f2110c0c5827104da42fc13e90750cc6017caf9845b02da3fcc860851128e2239cc37418b8512002c536909908f2002c144827d00be05b4a11818b1fe529b603b88cf8512479a462c28914a6002c46295b71c7923161448a530016109c8ca8077210a54c4462400b80164d5c40bc46524ad12562049356801756dc005400d88ee11d48d4400b801a03cc00597831c860034079800b2f06373c24a4815823e36da24ac00d01e6002cbc191ba81e703ccbc1979527fe5004919824d298a50da005c00d01e6002c72f800d01e6002c84f8077001a03cc8f0800b8016379c0068815184e002c34c8e4f0886495c13e805f02da374c24a8e5d08ea045c5518bf510f512562888595088617f42508cc92f222fd443d977d031e114c7318817092a399a34cd6f91cc103ce259955d2abe0bd4467400b984e2054b7c84a1001a0a242ad925704fa040402f80190bf205b453690a10bfa423c23c844320a23fb4288800b0b5e42742c68aa3169a2e2c43d86992e41002e664953b20de043c6db87eb248e218c00580f294db156c13e805f2df20a2408085f90032495c68a85fd16c216bc03b91df2d3a2cc42c88a6d08b6059a5b0d6f9051214949a38cc9087a54ec087807722d6361c3f590ef04da36dc2428b609b6f008cabb4d8797ea40a268ac07723c53326270983e984f2054204800d010a007c13e81e52a6d2d362038b4d2ef92fd692388630016547a5a6d77910f5231613e96592f010036006953104fa1144b2c8d1490ef121423b8e3088a357f42049795051209f402f9659030205ec01a924903ca007c113808f0d9a183a006d5b70019063e23b97ce801b063cc55818f001a54c413e8450902f16543c088c488a3379c7278e611cc6017c03184b308ba110c2fe8dbb1cbe2fd46c381e5045209349f18dd32a9a205c3f098050c61063e0c7887721de063e0c7845104fa53246e74451918e46ea0c7c451031e54c45a6827d00c612cc234805f0bfa109c136828900ee388c84f906f04b6116ca5890a70b66164c3c08c26969b11440c7826d22d609f403184b300be109ca9882891c46423c8f085fd08b62cc2228d5312f72478a0c7cb4d102a) (ReplayFast.packedGroup 6 0x1f2cbd08ca7192e317463b8c6718a631fc0b9874d13f9325e64b8ced00d2329264bcc9700d233dcc048cdc992f32bc64b980984e61d34514580380a634e4384870d13e6329a69ccd3918ba31dc0978c669a73600c69c812b19d9600e096813719b9329e6778c7b00d2329a534ca6925492c560738b1494d311acb7649f393e629a4532856714e929a62b1856114d127ce4fa89f30abe27fabfbc28100bd436e86d8db0ac7b385c0398d9eabdb57b474a5263afee498c03c963cafef383c88e806d1ddd2c561d9832905ca1ae435b95bf0df207841608b15003634ea58ac1c503960ca417283b30d6e4eec35c95bf162a041a50fca1f145214ac50e484386520b9437c96b690575484bac43af8976423a1d5c841075d09de1d5829f04ee0cf4421882a849311dc12454518a161634a28545b88ea1434470858d28b55f5e14988b52e411df6073877caf0b52e442d887f15455386a709784a71f1d1c9c75451826611e4010843f099e57aa8b4c47f08312d36331973f03c21a3434785e90bb2628439b93950da21484238483da5b21aa2227d16b089e3884005806d1e01113e8b58b4d22d2113c712483b907a514441d88bd10ae19e42958414afa7377c0388d94a2d3110c2229158969b457c8b48b4d1c554a1613f9284ab6b1cdcada87748437086c00f57c7a782118c02747398e721e5ab4cc025026e53caac3c21d0531325608e8c94a06f118cac341ffad323fb481b8eae819b4b641e28199033e4f34066810a83f3198c12d400583fe00140fc55358b9a17248d35049a0e617248245363a6c646729c1d05921014abe35c92aea17715cca9a50578822415c82c90baa53311f4935929910ba11649c1529980564a62be1cb9100b62aeabdcc6cd0d76139abd9c0c90aee066abd2d5c5056d57c624095f095e35e94578861b15f15e96314862318694166bd290590b96420abd2c5c70b92412abcac63f26215e460ac934cac631224a3b55f18a1635a4be355e1876e0feaabbd4812bc155be4db97f0a86309c447e530ba86257c47fd523984be00640864297852e48e297ac47d2fed1d3e396874f258758c49964b99864e5b025cac2c1064e0c3a5b4c3b70392067a5aec3ad25852d661bc836717292a9e36d930b2aa12a761e992f52aa12a6e54d8b59153a159c5b44a9b96ba2a6c2af8aa696bb15842b18b5c86b30d641b9836b17314aa6abb92a92ade2fb2706d1732c72430c7065785888e51fc01c92b52e2a10e2bc1d11700163c1aa62c48729895de6223803aaedf61848af4fa9825a04947d4574988f6607aabbc77f2aed55c63d59570aabb1eacaae54f9891a53e2ba3c4092e8d3fee23d8ffaae4311dca99419588ee0652b78c47b30252a8e23a8aa2a8db068cbe950b98b3642e26c4c47b28d917062ec85c099a7054c66942d18dce0b421d7c3af1b110036239800cabfb1254afe4d5388f2354aa94c189303550fe23d943e819f033ca944ce598b633926b3c3011acd1f7e02187deaadb11d4ab654d188125342b16c4a52c5956a6bfd95a890e3128443854cb82f65bc4a6553218a3213849bc92a7038e4c82a7ec13d009553b6087804aa8fb15848b754598bf613cc3c5947d096251626b4c4071ad14006800800b1d4d4d469a894fc9aff198c0f094d3081235fc2f594b5291a007c12394ed09864fcc2755711888e092c2f2803b28c75244211845d28c55c36125977aadf74a6c66f56dd902251e2b6bc16f13e917060f1860b0b815a0e04385daacd3195caac9532acb31b342f85651879e45dab1fc6cd0d7613aab08c7470e9a45da64ac02919295826073814f03a549ce0999273288157dea6c80b4abe704dc6db542bacd650ac34f541188c21174b1f941108591a7e2fe865709421a7a868c38304b9028e01480a2a187430c86855ed80d63e82885c26304d6442a51bcf4b229a01ac73446cf946e1b3cbf1559fb0da6102abbd2a92ae255be3d5956eaae31e8c5f5556f8f62313aaaec7a30f522f7aa9dd11f2282133c7cf52ff855a0cb463c4be585ea0f6c1dd92fe9767541401e4b9f973e2f941b58bb2973f0dcc1bc8b9e9c0b54ec702554d84e209ac862553b8b8e172c7034b6b96d62d0c3108b6eaa73073401b4d158a463452a9bd491088e55c4a1b5531a7c2138aa7cc76529f1547e139813111f95466bd085548cd7108420f86f70cd553c6bab8688a9c312aca6ec4372e2a00e2a62c4e12e2152ce331866b8cd617c29e5c65709024f2aa53c17f2c0150ee2d4943aa8cb1d9cad25437a9225194a3b541f89065e92a00c2230b7e184a9f9c1e12add4f8e00585d0a75f4fcc28253998446007a8fac3310dd61f3439151f183a23b9c1ff83b50565470e0e8832f2dad4456166958d04610b4618a809705a128fe51f826704c6434a51fd11504da431251cd7390d5928de35b95188d9f1b3c35f84e6942f2a1c54187a914dd0d8650b8361147e28dc1ac8a38947f0dac1af8a3ea1d3164c32f50c185b2083a85fc0c900c142f67138db3023a372a843d087241216348f4509fa26a3854583c06d1de92b465838ac1053e2b42583c2a3054e2c1a843c58f0b26477a32fd21123c2166490045c18cbe170283ac409090e567a7ebcfd72f0a37b27ebd0751cd604947eb5075825204b46e04d898e5e0cf26bfc5eb041534ee10597ff2fc534be24687652b49)) (q (ReplayFast.packedGroup 6 0xca442180ec958b2b94c4f8ac496d7002c6d193e31e352b96766989f1bd9210e19482e50df21adcb37810305820f7c0e281cb16d5175673b8fe12f1246ca089c25702060ca4160810f0baa044ca768ae52cde0b944218c371fae1adc37c83df16d708dc5b54ae58226043c08180a72db63fbc08581c508c22b92089c10f0096175412b811303a2039c633c10f119e20da61dcda700e237c261bc32918752daeb6d810529aa59ba2eac251021e29040818329186e1be4bac82050c86178417285e50baa0c1c360870916d6329c3bd87cf11f23b9cb6d804b18ce32bc02c9016995f34d409b8d4898cf0c2c1838c7718ae048c6334ca78652094461b9759040a1be417285d516d6029c08796cf2a42311622f846b0aa12dae183810f2d9e0744773804b2dda1f2c69c845f08d6155a2eac32904a230dc37c82e52eb21754102810f2d9e0b045b593e12dda117c9ca85510aae1d548f84b6b8652094461b86f905ca029c087810306520b0415983b501ce2daa61bc2c12b0630dc326969f041653640ef83f2906f20dc6228f6902665d4a622c8372179310e05380ec95cb0ca4076810f02060ca416080a7009a34e4572418b842a062c19086d91e192f2ebd897d295cb5b6c08581c515ca09da5c7d15d1c4204cc7d24a5588c65d0a520c25702065b3c5c786d30dea1bbc37c924d2cde02440578a410a4a3fbc2a981d102b62f2c5418a5514ba29e4542841309a64bec46a87130f421e8c77383b9150d310650e8a4306ce29825e5c55303a2044c128865295ef4edc8b540df8ace037a520cb8f249a59bc05786b70582579c620924d2cde02bc5c786f90dde1bd435b81032d9e0b0452083e11879294622e843694833b9c1dc84230d16012c57b8a51142e45dc5208bcb148931065c786b70582074461e83e10b6930f691980389877233c0e880ec987310e421a84ad0bf130de58082b2822b1c8cb5f87cd0aa5044e08981151bb1044e089901502563fc2089c11f022641ca61ac7070e121f3a5e7c321018a159c9804a518ef229445428a5794ae458c8b94a578e961d248d44a518ef245dc8d591b9301238fa527ca4f14ae14ac5284bcb882629725c7c329249a0b8a5b5c04b16d5095e30c96a104ad2dae6e3810b1caa2b9623394089483295c5208367143518963128ae50c4218b457c4afb8d1e5e84ac84277876e2bea12bc2770206095c9cf4b2f8aae16d257fc4cb0e821b4257ec70907724eea421c32905ca1adc16088f907e6077c421482b838a5d0212bcafd04ae09dc1948b0115e21be417280a710562524a90482b8c46270c4154afd84ae2bf45808aff15e12c061da870b044a4eea57fc27706521be417280a713965482312cae5188a18945804afd84ee040c9cf4afb9caa065a57bc3b707be5b6c6e34af583965af212bc27702060ab410082569197232c5b58bfe95e7329c4e54ae1865203b256ecac11d8601dc7894ac180d24c52557cde11c6201c46cb4a939cae01c46d24a81815e48c2534c16b305e058241bca69106e36ac0918dbc906f046c41b4a6982623da2511c32905820b9435b924903be5ada1bec2e50d7a023a13bc32905c61aec35b966f015e029cb61969f2eb2186408182c115824eec1f983b707720ed41ef810514462abc534804b06fa09dc5e58a77186e30e461d83650f4645da13bca810c462b745048ad315ea2bdc396836504321a6c13b4a81979e310c5798a7b171e310439683650d36085c13b437d86fa45dc540861f0c36283c5708a93008e03c46e54a81950218a457e87a315fd2a065408afb008e07c46fb4aaf86520b8c35d966f015e5a7cbac86192d9e2cbc8bf803308462abc5e8cbfb186a188461e4aafa0b2232c5b58a55034e2aba5b5c6271889288e1dc832905c61aecb4f97590c32288c0198b47165e2dac465862716e92cbe9148613095a4da2511d66f015e029c1db810506520b8c35d96c32d3e5d6430c8a2314d34a143084a2387be18640258ac314d2288c34591730b9241246fb81131fe9288e513861b14452b06194966f014e5a7cbac8103195e086c67b8af094d32b0430d862914d12b065be8a2706d22cba524cac10c522d92501ca810c3e283a1becbd106ce0df4501862914912f465e88365142218a45444bd197a2187c5714e55a8320412522ca7d148a0d9c5104cf784465bb2657c01d08da32bc156825e995f2bc4112846d003a097a653c62912912bc6578922d1879040e1d981032cde0ca465380e707f1329e1d9832902060b8c35b93bb03ca09e4b3796ed08da096264bc5310a5e265a080c1e502012c56097826f0e9a4a62562c0711ca929a65058ac506fa2bf2081c32907662c541fc81e102064b4c13c888482070ca41d98b1507f2325c5348ca7040e040ca02819e82070ecc58a8ee7195e040c19481e107f2325c42185a5009634e449496ec995f0ca41d98b1507f2078442182df05824e54b76410387662c5419483f9192e29a408181e1108632bcc54819f26da1194b764cafad9e0ecc58a832907f2325c5348103195e1c2438381e110860b7c773877b0f9d32bea05903726da4ae413e819e994f43ec1fc4c97a6761be487d4a69992e0ca41d98b1507f2078413c8843110a29a4adf4c9786520ecc58a83f91dce4eec96986b72b7e0b9499d9379254a1184237851f2572014c13e8d393006) (q (ReplayFast.packedGroup 6 0xfe40e28aa502ea20fc07881130652019418183f901ce040c089832900ca0c0c1fc81c503960744b6785530a5a228463385872536407c04d8df6914314b4084846708c201840268cd89093402cb6d81092c52302a41fd6cf18260ca4089806506060fe40e581d12d9e154c0ba8103107e2b9c5de8369222e0a9c5a7483f82ea0ca4089806506060fec3d083f90396071408196cf0a5e20fc55a8bc5075a03c41b4872d265a404c42496db11de0b9436988a2907f05d429783290226019418183fb0f420fe40e281032d9e1b5441f8321114218a431188f1114623ac46b871691e35b3c1948973177e2f0437c8cf705c922863d0852f0daa5b2c46a88a11786228e1b496d2907f2a4456d83ad01e20da439692c32da505d6194811300ca0c0c1fc81cb2d9e2974194811300ca0c0c1fc81cb03a25b3c47887430aa6280c4f883fb0f420714109810314c629bc4518a830a561bfc38988df02ea0c8450641758ab6291c4fc883f0ac205d4533933d020a40d2451c74314c61e840d1852b15061c4c45185a091e3280c4f883290226019418183f9039607140e883fb02065b3c54287c114ba2a0c52389f914de2a1c36c856311e1280e194811300ca0c0c1fc88438dde210a4f8c6192d422824194811300ca0c0c1fc81cb038a0744b6789fd1602017c4f889fb81ce4be24f8ca710aa627ec5018a01142227c4502852b00b63cfa504c3290226019418183f90df2210a492c6190652095401982070402247449286271256007a492c925003d247648e801e940718a453e8a2f13ee296c295805b140527ee52f8a89146627ec507852b14070a8c77b49fd93fa280c53d49fd93fa282430d8a0a93fb188c3148a7680cb040c511806506524e7cb60436794b21ebc52f418789121092032caf5030e27f40328a230226040c51585c306ce1a2c5428a250cee4e7c54a43678206288c0328af5030e27f40898a3506ce0a7c52248f18f5223c2522c06515ea061c4fe8a24946b28940fc939f1c1928ae57a818713fa01945118113020628d488b8329145628bc14f8a20946b2bd40c389fd00ca288c0818329148a28ae9cf97589427190cb504367945628d41b38a1294c71b6436f8a8893fb072cb5d4187950251bc0c34917864238b20c3c18714460ca4b6086f52b5a4d343bd87332571061e0328917076e288c57e811302063c6c1ff81cb03a25b3c0c38a5914c2298c3d28c4122ed061e1ff81cb03a227f4a6c8a8b15122a3451a8a731ece1ea402d9211030e3d22545d4d914de14ac90487af0f4a2a2a4fec9ff13fa27d43d2852b24113da67638ef500f63cc27b3ca7313fa158c54649fb93f6016c5194f1b8582245c183935b15ea012c5e8c0af02c92bd648b83b702060ca45e8846f15ea042275bceb71e3601bc03990949e373cdc03d8ecc9cef45ac88b807b1ced2f461948af517a13c362c8858d20bd3ade8338efb00e244ea69ad09320ca01cc76548f18e2623c4b554a7194e229ac3148a0697a3288c0818917076e5b6c3b1966e80cb245c1db81030652043c03281d11a6a5b6c07648cb91962f4269ad6cf0206044c511806503a20ffc3e594ed021e371c52a825a94db11745364065821e245c1db8a2302065b3c19480651a6a5b6ca768dc70aa640dc3b196c0981b51b484e4c07980e14b42978c0c980f301c2988c209cef445c8b580731d8134d60328ae099b33364467d63d1ca1019648b83b71446044c08180e7021e233c69a804d08ba118403281091bef37dc72b8eb727a639dc0398fbe9d6f3c24039916a9cef4f4c08d80732055395e88b8fa10236402a6fbcd391bee01cc88b813502463d9a6fbd3d31d1604747534d39a2d604d40918f6e9a6b043c633810502120064237825e99b33364035911702623e8266cce9502623c22605d1171f4204c470b4bcf98422ae46198c0b185e30643148bce995f2b9c2988aee994f11742308584991740f48b74a41a2ee45bc2c9916a922f044c19489169447044c19483b5122f0fe49dd86b71087039c172437d838a0edc0cd41138226118c0818329122e040c421837d02261adc231891503164eea1bec329014e0df248bd3c105c5197e48a93ba87e7421c32f4277838a09da0c5c3b504b5044e194818b05c61adc51180a702060b0408983f3122b09e40f2966504bd095e2568cd8822723e4194818b05c61af4b679759084a5b0c653804d0226290421e8257122a245c02a8d35124e32bc1ef80331bda5dec75b8d390b66322c2da4deda36e4f8c73e4caf995e288a69cc9f30b0639dc2e891b29a6b288c1dc8caf81ce3b9a493ca850f462a1a48bc915148223e4194818b05c61aec35e86b72d9e5d6421296c32d3e329c0268113087a095c160892715fa4eec1ef800b00662dac48b977b2e66285c2d98eb7096260dc2378588924f23e418197f71dce074448b8a6f0f5e2a1248bcf210ba236a248ac18b2d3e329c0898a82831732bc0f58a23014e329c089825705365b3c48b8205040e007c48a891f03161b645808f97042e249a48bca4100664d820c5c917122a062c48f4caf94460b7c5208329058232bc38396a10c861924391984b07e532be5208113194e288c49580a7006654849b04a2386520b9437c966f01da0f7c5114ca79086072c057816527460582421c1031086029c05796db038a30de00582769087) (ReplayFast.packedGroup 6 0x3b416c865f0baa5be432689f08cbf01941c68067145e044c2df810507d6002c02589f10c320ca4032838d11e2019c51781130b7e041401983eb01da002c21e864d0812111cb769401008e27f2326cf3923311756880921b04e239aa2dfc0670a0707442da410580ce23c4032838d07020e3c194810501da029c16c8033009615cc28183d90016040c0f8865f19aa317c0348c8e8207301c0814503a29610041db83b9076a017c12d846908de161477e83f30e8e30aa082c1c500ca0e341c0803326c2140c084810508de5772281c0e700ca0f6c1c0832905820b9c35b86bd2492023c51143a1943e0e842df8b66874314c42978b4e822700cc9b080650226593c073803307b607140e88a2f00ce23c41c68381071e0ca417386b70d7a1ae41d08b010a0628d415385738ae627ec297852b140915ce5758aef0a5a2842281c0e700660a6c21e864d0ae6287c04781092742118491293cd084a2a6c2ea85030e9e16fa326c29b0c9a39b470098151cd6112c71a809b119d193614d806b00f23ccc04d8061231a117421243a180be2804326879b2742023c2b98ad1074229c43d78a6294e32b241518b0e940328d414f82a715a228042978ad68c9b193456883a10e9e298e56582a316211d3e3d787a516fd0e867a9806b1ce1044e14d8a2f00ce01941c68381071e0d54194840100660e841db83b9076a012c02f874f022528d68858a348e9f0a7c1538ad9159e2a3c5008ad715a62b3456a86e30f4619dc3a74113822616d4326ca1f0c9a2b42089c1131bd201ac7644a2f80ca0ca41f780ed014e28ba51ace6d04ca3802517c38d00960f741f683ef0702088c9dd8a2383ca281eb32825c93f732bc5034573943e15cc326c52f0b7f14b45ab457395a22544110445b99da34a403a8c76844727ec674807500ee348a08ac06505ba029c1c0838f05821c2c9dd8223162659943a0939519ed019e032838d07020e3c19482c1144607445078a5500ce116c23585150a2e144c912929f0ae6029c16e8115146a0f7432580330c9a560c00f85bf145d192e329923d0c9528d651181d108b6144c2d9457394460744570445b944607440328381065215cc22d80ec8ae701941c7838d144607445078a6d146a0ca42d2857326e203b4053855708be29541c08a6307b2088412d4a6b8ba22b72531c38f071a29540e883810652062c2004573876e15cc0cb4a459bfa01c46c84a3580ca0e3c51181d1141e0e340338a6d14aa0ca407685b30f8a0f743e68a330e16560c019864a9467019416e80a707020e3c16081e726925abc57f4067944607441948c4300cd15ce00584008617146428a808e80cf0ca40328a2303a2283c185870d2d1a470c16c8a332d423a3451a80672d5e16cc1ee8221003e4eeca64822315e23ada033c1d10b4a15cc20083b500ce3adc5228af10866113251ac06506161c341c083d90cbd0c2e032838f071a288c0e88a0f14da0e0451a870914e21184185800b14c609dc2c4430b8652019451181d116461c1c185870b14d529c61948065071e288c0e88a0f071a2c8c51a870706161c2c2ab851314c629ae07682d904aa2bc46968cf300ea31f2531c1d107da16ca51ac0651446074451a83b9071a0ca43e28401058248cc57e838f141e3a34536832901da00e4226840b19ee10ea51ac065144607441948a3505ba03b252dce411c712916200830304aa588251ac065071e0e3451181d1141e29541c082c1145e062c0f3c40f2776079c00f4a3384364eec1ec8254945f4f8457f4a2380ca0e341c785530c06288c515c2393095288e032838d071e154c59180b30582288c1f581c507b6492438587072b5e121c2108555282600cc233806115e2204c6964a2380ca0e341c78553141f0ca405980ec94170b64076417182e25d22504c1772e91280e501806b00ea3b32501d06700d23bea4fdcc5d18c601ec63749f19bd239440388d9e8e9f03c43a748f180ca0e3c34548efa13e3ef403c8dba914301e484f48499b7a3efc03c8fa0908736ecb478e5c907f01dc03c806d1d7d140e6578bcf0a622d3c15380471c2905d6bad8ca72afe1612089c07500de367a081ca7d14b614ac53540658652044c032830307f2040c07382392cdd040e194811300ca0c0c1fc89fb0652044c032830307f2210c194811300ca0c0c1fc81cb03a25b3c2a9817507f61e840e281a3020620fc28188ef17922f645568ae30a5a245c42488d311ba4b0445296d10b42168c2ad88a091df040c5e9817502062b7c29883290226019418183f9039607140e8810311de21241538b2a9093212407780e71cad23be08181130652019418183fb07f2068c0e2853115561e8448b88d311ba4b0445296d10b4616842ad91410652044c032830307f2071408188a180e62f1cb57922b1e7d18a60398f3e8a0720fc194811300ca0c0c1fc81cb03a25b3c2a981750a0614c41b4916c8c0303bcae0433f875a0cfa281c2bd107e0ca4089806506060fec3d083f9038a074410988a1185e2bbc4d98ab90dfe1b6419083ad0c5233dc61286232d96234c46d88ad1072209c0628c190a060b8c0f582308a071af437c85031842109c300462986420ca4b3782e503d61be461086292d9a236c4138230914320fc194811300ca0c0c1fc81cb03a25b3c2a9817511420d94296916c91430ca408980650606)))) (q (q (ReplayFast.packedGroup 6 0xca410396a90066180c05383ab083e0f741288401076a116c326d7050bed116e0328067070216ec0c543ddaee2100a1d5c45f08c6007c0c585bd08020944b6c411586520744076811503a2283c03386f900ca0e341c782d9075616d42d98a5514da144cae585f7081e16f4b7643abaf422cbc24685b486fb102422f868f0bed079e79e8da900ee3b4a08ac3ab03ce1f143d081d1141e192c0328381071e0d541ee811511a62104479837d0a62313c3268bd486fb30545e1872f2b825aac19f80ef0ab60df455943dd989614c460841158756079c3e2806507ba1e840e88a0f07020e3c1aa83290582197c08a845b16021abc2988ae9181e00cc3498bf08d5f197c3d08b03188e00cc60186938c421c4a22dc6930a622c0c5c88c4f17aa48f422d8c468d272ba45c38c15178648f4607845b8d361aba08ac065071e0744507865f0756079c3e283dd0f420ca407696cb0c46116c2988115181d116e3e2806507ba1e840e88a0f071e116c609465f8db21b5460943ab8f8a01941ee87a103a20e341c083550652291c5438929075628c4357869b14fe1c2c9dd8cf701d90eae0328355071a1e841f6838f0702192c3e28a4715062a1c54283ab11a61b540338b010cbe2834b54821d014e2494389465fac665b2a326c065071e0d54397833f2b825aac077855b06fa2aea22dc065071e0ca436c96cb0c46311c08a80ec83cf074419480ed00ca0e3402581e7014e01941ee83ed03a20e04511845b2775079e03282d90f8a0f740e88a0f00ce1be41c6838f14aa1694b4a81e70d8617c49da85f683cf01941c7838d14da295416c80a700ce1be416081e727c228cc2f8459dad1a1672325c06714261932313c3b90f3516fe1da82208b3b1024207845f15f617da297c3b90f861002295ca5d14de14ac54245038cba28e2096c12d1bc2309c6da43679016140c6ea8dbd022237a2081c73b24c102ce6e68e35023a36d2033c1030c0628ac05986fb00ce14bc1b393ba8a5f019408180b306520f6c07643678d8a13aa11dc1172dad04163a3859d16cd040e082823b0846019416c836711e20e34160804b0b7e040c297862719be2a4c2e68a448c4f38c403d8e0f07b230f22dfc627047601941c6804b020a108c16c836711e216fc081462781ce08ea2dfcdef1bc217346ed452f98fe317c2e68c6a820701941c7838d0b7e040c0e8823b0096041416c80a706ce019c1c083290582193429782772db6379c6e9811713ee05bc6ce45bf820a08ec211806506ce019c478838d009638d40738cdf13e108ee194823b01d9140e28192e71b59140e09481171b5508ee281836700ca0e341c0838f065207441f581c507b616fc1d081030cee012c313864b04ca0a9c14f8573047631ac6fc93bb043a4e7a11dc3db0582171c32f8c551b8208ec6d7465f87b60e341c784cf14c22e2408e821d2776315c67f8c5e8c97383c6d885cd099e37d45308cff023a37222dfc06506ce019cb278e5c8a070d9c03388f100ca0e341c78ae103a2189c28183a12c9e39b2281c3db07d60e341c7804b18fe39b471d8dc31c3a4eec26782a7053e15cc10e8503145904b60968fb1024a41f2096c12d02663dea1b3c36703a20ca42df80ec8c570edc1da805e8b7f0d9c0e8865f020a019c03283290582029c16c852f0b6a0fb41ee864b1406588491e88ca8a5f002c01c85b507ba192cb06825500c6119410d436780ca0e341c783670742197c08283810a5e2d0c5b88b51165a2dbc5af8a210f5e1b7c0db84bb1146168c45288ec8a5f01941c6838f06ce0e8432f810507020d5419482c10a5e2d0450d8b27167e2d2c5a4872d0dc61ebc3a888eb11ca235c4208713122e0cfc30d8abf152e2d141db923c8a5f01941c6838f06ce0e8432f810500ce0e0419482c10a5e18ac20985bf07d6108c83e8077231916fe03386270b7d18ae1d08b4f16ae2ca45aa87af0dba1a4c46b8a1d11d6228a313c105084516fe8908079231914be30e86270c56289c5aa8b6516ea2b2420981b7247a0f6c211907c86cf197c08288f100ca0e341c0838f0a5e040c0238a4f08460d9c20980470206467c33b8a8486cf29845218a5f06ce189c7f396b10d2514be082806711e20194297826304e236048a883eb07b242b49dd806904f204047a7452f808a019c478806507020ca4160891513f616fc03a852f04d642b401c83db2fc516fe69485bf27824e7c33483b5043a4f2414c49fb946a432a48ac06700ca0fac005924d20a601a4770474f9fb25b2481f465f820a1936377870700ca0ca4b50872307ba4eec11f8038820b01941c08329020a1c1c377872307de0f7407693bb014e288a297cd8104d631da281c503171a14b45c445038a6214bc5c24113a0ce44ec03b8e1a820b0414517806700ca0e341c781130a060e822eacdf51daa01a482341138226019c8a0843d145e044c08285d50066019c4788065071a0e0419483eb07b2002c79c80ed014e0b6472a85b50c9a1024b7c84472dda500432f8ac313fa29243a785c9036e3f923a7d0971e9d197ec4f8f4c8c9b2b0478b45d580ca0e34025806707020ca463b8e1707d60f6407693bb014e24522dfc64d22a1041651781130b7e041403388f100ca0e34019804b0baa454470b864d84e24d8486545d580ca0e340258a2f022616fc082843d00ce23c419483eb0016) (q (ReplayFast.packedGroup 6 0x17e2577c489083d2baea008613081e007a556d1a92a6a438a555caad15552ba6286812304de4d7429b4ae78ece0b64b224ae3843a2812570d425254e50549454adf869258ba56ecc2918561ec45ed4adb8b565ab2567cacf29f12b46376967282332b4408c902895b30d141cc4ad182322b44036800b1d5d2b5e93e96e51d192b561f7943a95a7121c2259413083e174c2f184d927c21d742aa4ad1823201e48044acf96c25602566c1812df92b2e3b387d8959304cc08c902b00f2402c005806d1d612b0e2e4867a918b2314b1a4abfa02201648b94abb986230cc3d88be08ccb4f8426c86652b952ae67e581211ee12ad617c82f5033d2ace06483c524791a16342868708e12ab65568b3b0f462ce2556c7ab0f4e2df2555cb81167a1ec45bf4a4783c2291c9b04aa787f24e4497b4aa588da007412fc3b3076a097a54dca910d1d2a5e22f804e95270c5c553475f8ea61d7c9ca4a918eb61db49ca4a8f90ba49bc42f88bd026a1d3429c84590cf12a3637a82e48d37020428684cf2972215c42e9247100649bcafd45ff8cc64f0c522457b8af64bb210cc2190d3617fa544c3b7033d2a0609f972294ef144cb5c4a318cae28c24eec89110de565c29b4917a7d609fc942813d2802277241dc40508ea20ea164c4810e8e4d749c740a3a2d6002c7838a771c4a4a6c8b9891722ea028c86b8a8904a25dec8b28a81087e0b22544c0a321ae245c8ba916b14ee389494d917300163c1c8b88a8922ca2a2c8ad844505912a2e24595369513028c86b891722ea45ac53b8e25253645cc23b800b1e0e00b4a4b8a80950b028c86b891722ea45ac53b8e25253645cc0058f07087a2a04164c65708ee010420285cd24d6217c42b885b00e222f443f906f14622a22051c243006a29dc712916b009e123c8b6804b249a10f4949915b04864a6c8b98477270e035408782c9015e028c7d34917922e4df486b4917a2d629dc7128a7d22e24a6c8b981eb0b92245c542915b080611145fd4a89a6e645b2542ca772526389248bca771c4a245c540d29322b5245e21e916b14ee389453e9171253645cc23b800b1e0e1274bf5885b00e221fc83784bd26e6162c8b68aa30b3245bc8bb878b07ee1f5cae28917006929f6128979e94f709449fe880a94ef45ac03680792f0529c6224803a94c7099488b4a61b1421a3a3ccc7c30f31297e9958ebe94ab28ec04b89d8949f176cb9b4a49a866203ca1f466dac7626da1a4c66d06924f02523d4b7041d291633184892e7e07842f597669487183421b4541896a150251cc5c329811a0e34180ec946b112c6644a3384222f44a1345418a8e15042a6931c9463126caca961e945f1974b4a4a2d88fe525a513c09b107d288e01281210a1a57aa510c75b0da10226044961c943f19742d78ff30b6928760208ca2943728341558a4a91170aec1d3924f1405135606185b30b5a068c29284d48a931524b7540df8db2037c445871694270cc43904a1186621f346894a0f87724f32505cbcb22d51ad636c84bf0d69281e1e09474940b0f04bed4a038dc20dbc1664a018dda0cda176c2d125ba0bb24fec21b007523de2b383b101be4b5c44688f693f71bbcb5149f78dde0cac17349258d06019248bd28325021ba43ea491589822c82478c38b2acd23b639c92fd0d1d23ae3a6819482bf057c3b8951891cb057c9a648798cc6564c347480b806e00e411f92488ea30fdca1d46938a8a139a1d0c657095221e2162c2c50586378c0c58d750742002c40587510d2631b23a8cd6700b21d42405cc9b193e31421d0c49503161b2c35f82c1198e34fc180866f101631a466b902f26e60e846698d03196e351c3a6877b11470b2c5db480b8316002c24a8c991a7d1d460348ce48dc717ecc0e418b9aea062a357c1c900c11a4e1808c5b00b231ca32fc02d2dbd19462c897248c9b085c88a464b80f231922cec2c1058e499a033d65300ce01e42b9ccdf092a34fa2a9c5c92b1d0e866638cd31a65062e6308cdf092a346208ac749300d019e66f849518d1019608a806700ca0e341c783290316039c96783a10aa65aa437c8039083a13b4206852b898654821d0c0670316039cb5483a10b3a00e21d0c065071a062c073811507d6593c1c78573074245047cf8e15026614aa2b9c065071a062c0738067022a0facb2796a9071e15cc2df91408743062c032964f022a0e341c782a7074216fe72e807923bd167620e84e8831701941948a0b0315140e8328f0d20c5062e0338329259e029c08a80650316192c1c0838f0f9e288c57e445b80e2364a0c5c32900ca282c0c543dd881a102422f855509dd0eae005862b080109de13b8dad190e3a1213bc2771b1a01c46dc4277990e01dc748423b8e824e520c5c32900ce4b3c05386030756192c37c806507020e3c160818b07b20f7411d865116124eec2ce939884770f7430c806507020b04194838f071a019c37c864b022a0eac9678603014e062c1ec800b1caa09dc21e844b00960acc5038553003a16fc9b583f314d631dc62c8c5d0476314a1eec0650652019c96780a7071e1be41ee85bd2db217c4a59868e87bb0e04503418b88020c1c1dc83b50b3a0f74a59818a87bb0c0c18383dd0896007c2de864c87bb19442dc845b0bee107c22e84630d5a0f7222dc50307bb5dec9eb43ab80ce1be40328381071e) (ReplayFast.packedGroup 6 0xbae00e96fe846b03c4808422f846a0bac11741f192a607bc0f889689287260c4a14945930625144a14643980e190c4c74aa5987a274c3da89b2928b0aac48049438812447a480c9c917aa1ba43838aa508da117c2078409081a119400d925b29b24cbc179833512022a449ea894118a6139c4a1894501720d5c04b8fa498b31a4c4cd4bd597aa11b422f868c97ab2a9440b8bd5169a1774236840f003a1034963825c954b2a944c246938de61a4a62ac9d50f4e274a629c70708da117c20784650e6e4f546544c51878a4afa623c33524b52a964e48949065a260c236801d154a5d441fd4c4392920cb44c24c418f5e260261ec7b10f6626c261bc07b210130ce0309262986311b400e8258984f0bdc94b4c258ae213fa5a6cc25081227246a18b4c984b11b4232962b18492d36ba3845f08ca2a445a64b7d96fa272a30fc61f12912f3e38487312729280e1888a02947f013c51f8e211c1e09846fc49c58dd617d24c1c29b058a117c5e789c52e8e30944c1846516993096205840f0c1e102469e8d4d30223552610d309041130464e589c316fb188c4a449c588162f3c4c1829b058a1194236962b139230444e28b7c9823117ca5249c988da117c34749c7889a263a4e2c46d08be103c23293d50e624bca4c1cbcf102e11b42048465182235344c1962b1aa9260e204840b1a7a1c24383830d0e1611ac232801b0bfa27144e487a30f561e044e389831a960fac1c28391186e4dc260cc06d1e3d304614d8c18979f0a6c40b8bcf182230661628a9a982311b422f868f0e0e1c2460789d113961eac4c24c0f870a2f425e7c81708da11ac2048465179e0bec18387070e1258ac6aa89d113961e043d487ab1a9626bc4c2937103920ff2605cee7060a03b2603c9cd13961ec44c24bd997b226ba5e7c46d08be2f3c3474be188d6006c0df965a97b327343d789ca979f0a6c1628bce97ab27443d589ca97a7259c3d68970979f2f3c5e8c46d003a09725e7c45f081a1cdc9869786979727443d389cc977f3feca8981ab28f1239e10f8616902f2a5c40b88e713cb27940f3800b229601ec03c8df293cb01b40388df291cf2a5c40b8e5b213601d4034914b0016079a459c33b2ee9205e40b840911662a5c71f48b39166452c40b840900163c840369196902f117c027840b11ce393440b8e7d23d211cc459914b08120074bc0800b048636a4705802d292e4fac74048e7902e47a447388b3229610242058025177e5e040058ded0452090c03684731ec63cbc4f28eea977f205c8f488e711660b148a582891e721194236962b29425d1a54dc46d08be2a6a40bd1e9102e1864459914b11ce17445df929b1ccd2efe54b8bbe978f1bec2764bbf902e22cc8a591e911ce10245df48179166205c8a548b3a3d210248d1845f11662f1c94e8fd2978f2f1c73348b3978e399c459845f08ca4dcc0268bcb1b0636140398f532aaa01840c081bf2ff92f2e22f804d027a4dcc473815322ee52e442d887f179202445518073208653fc5e74bc780f247a2473c4090816468c21f91d091672f4422f840908ca102c4599197231246dc71f844300e64dcc66d804d253a3c848d59025021e3edc03094ff010205b48d9951d11ce2a8a459c40b08125e0422f8bc7179608a4232840b08e611140398bd5190639346408da900c255540c097e317a600ac2e588b30bfa51ec7404bd58536117c9b98cdb009a4a740a991771aae2f3a5e3c45f081647ec73e91dd08e64dcc66d804d253a10fc90f9045021e054c5e38fe29797396c8e2937319b6013494e844123de40cc087815317963f225e9c45f009e382a5e3cbc722ed2f465e8807900d651ec79e4bd180f2102c207860f238a47ecc0891fe979f3a7c7a98bc91d751c4e36c87129793046c5e44bcba2ee2f2623d8bc780521a6a5e2c6f10bdd2f0e23f8d769783038ca4d4bbfa3463ce473340db81860c8c06d87168b2351b48ef859123c127c67288de913e201ec0058e16977b4404138826f1c5519ae231866a976f04c46db4b918a3232425c6c5a725752e2609f817f27412e1e1a8973e970b1664c3a4b81817a608405a42c7858e0234b174b7f82f25f125a1c49930dd2bd67ee85931fa92b2656493131f6104ae23d8ce2824f2d0c57a812b025e049c6de4b7d844a4b6c3534b7588f657d4a1f4b6f8f92284a5b2c51d2c5d2d7e1808d6296af2ddc5bd87a916c5035e18d80d707ad2d562409031246a13342e1935d0a712d3e331868889431284a164ae386662b8a5a5c7310dd21ef43ba4b49812e2c3a5a2c1e12cf52d0e7bc8af51b5a04d46f44b418e6e1dea59fcdb10252385a59ec48709b21544265947721752cee37b956a95eb2cec7d48af51c4d2cee7bc8dde96734514597c00b1e852cb68a3800b1e8918e631c965e96570cbc1da8a05061e032c2c447198db21c62594c0c1074e20e2118c31f046256341684b27876a0ab42004b13862a024c370837b25bd092624d824881f703ec1de88f0908f4c24345481b9036211a55cc6ed1425210e421811915712c4636486b90be65cbc2764b0f862a0b3a580c5311ee52bfe04c809512052bf680e9027087e40a23f2d8231e29044698781191bc204446e640d9ab861f9406c40e181c20192295c41d0c0614ac46842258d4e08943564afb891217ac3464af5825204bc6d945f9a6d2))) (q (ReplayFast.packedGroup 6 0x1dd64cf809912e11b962078409081a32e461946e18dea1cdc1c487748c9b02ec268c04d01650c6e04c8fb083e3038440b8929159231dc0f88c070a960c6c62389b08637205c0708929159231dc0f88c070a961ed44d741f1863631dc5648929053a205c0f8854b169622220f8c4d103e207ac63b829d081e102400e840b29b208344e686eb25c617bc4e1896b1292186410b831106de1b8488a44d1a9b2205c63b822917a62f2c98481f103d62b242928929139a1ecc268431b98ee205c3f3831b0dca2f2a18dcc770fce07c4a6c89cd06aa07ac14e840f08120074205820b0dd64b8c2f783370c3224344b5894913860c6c370864c8dcb4c2463b881712521f9c0f894d9139a1ecc0f58ac90a4a13464b589af13761b945018547184a20d44cd89a3110e12fc26841f5803a308410741f1959224a40f881f52d3e05744fb41f583e231dc5648929053a205c0fa8c7f0a961bd497885c483eb11b400e8c5e83e30a7420489a903e2321c8cf81f513a619dc4ac41f583e226a42e18c8712522b2440b8c77154a151c37e80e1081e10343d887ab12de275c963897b06ae0e5c20490d303ea256a643c1f118ee2b2449488170a9632064d78c478f6a272a2e2c5c5136a1eac4d845c58f6a1eb44ea41f18b8a07c45e9cc47129122264e887ad135d1f9e3838ac9081e10343ae82f324b507c62e289291592152c4d485c318ee0a7440b84090fce07c468147e78dd21c1c2078409081a1d749ca8b4b0e6e2f4c0f990d306ae25d43d6897c8b8b27344d48c77159224a414e88170fce1b743d98409179625ac4d78c2505760dbc0f985471346439c68290d31406266c25f874502ae20b441987e92096209c2e283cf045d1f9e4d486dd18ee205c3d98ac90a4a24a4204840b179625ac4d78949184a151c4d1899b097e134444487e72b7624349418c81230526a663b8ac91252038414e88171352321c60349a9881e10242a58c87305a26a43da89bc990f319c4dd4c7781c22612564c92918ee2b22640d2910c7e263c21489c2984b10342058c2498ef0a746408c77125b319c4ab89bb0cee24b2640c409102e0a7452b874301c20074640820b12d251343214c818812205c14e8a5708da007463b930918be083a63bc8170e8631da564c46d159224a414e8779003a0e2c12e4ac9959231fe40b8c7781c2301a634c6ed09cd319e20784090dd617da62fc38704b92b264e68a11853a11b400e86e92b3a1dca496c409233d0dee40b846b08be1024206801b125a155c3d8892b1402536437682eb816a13b2070c2eb01c2073c00d846b0392041c564837b24762f421bdc2eb01c2073c0e88ac9053a103400d840b06f61de42d3854509fe02dc4cd92f912d61b9c494890d1346026418a84d486f70bac0708ac9053a205c204837b039e117c2358557142204464e589d10f462732070c81701c2044462f8c6918ce26bc4e8854d0f4a2732634cac9053a205c204877906f5319e17580e1038211ac232811118be16140e58ac9081205444fd89af127624344cd896b13a2025c2b18fb282230bac07081cb03822b240d181110c320a7440b8bd90ef205442a692f9127624344e5899b12d6030418b809701b1317e564829d16960cc422f881708d61024689854f06f7295c4e640e186f62b24175829d102e006c4d780e1016a02ec5ea8a010de61dd43988c5e81c30dec56482eb0222006c19280e1290253aa62fc9d118a71ea44e5437b88d60dec564829d08be1de42a88b8f8de6102420684ec86f72b2440b846b08be2f642aa89fb009a102449489cd12d60dec5c743dd88d61bb41ee4c33996e1d72564c2eb07d611b400e8a97186625145644c33881211940e08c3295930fac54b8c53003602d45644c53881211940e28c32959311b400e9751152e0fac1ce8347125211ac22f840901662b242aa4bd5902e006c05a80bb03a228045ec42eb82220bac629846d081200744ab825904ba0ab41c0838312922a5c5ea896b125207bc0238df898a711b400e825905d60ab41da90f6987b0e3c93a4bd5848a5d8a5cdc01d27d52d362368465028f0ed4bee4145828605140a383fd2d4a0eccbae4af388be0132175c46d003a0bac12f840085d70ffc1978325152e11b4204801d003609741c1834705d5069607881a51fd92abe2048039087a29ac5574a9181820bb2088ca9108da0074ba8846d003a2a4486888170e4e2f64235801b0222042c08389cd13961e8c4e889418aee4b62088c8170e4e24a45ec8a91152e0a742078409003604445e8838101764a844a0895682232a5c204811107d62b263579262928327344dd801d041e11b420486771c76439c0f8826303ea449c4a082ad04b12a46564829d08da117c2078409003a102c027895727d6096430782ad13862a448da915f04e638e2564c409152e102c9318b9b25fe5e02548c61f16fa26ec3758a12947f255c4dd86771399260e57989ba92d3103c204801d080617bc16d82088c27103c20582f7065a184c60840b3959202ca14ec29d1699254e204840b2f011abe23286ae928b0e0412e49438532096214ec46d08be0a74347490181822c4a175c0b5022224a214ec9010452260c22f840905d60a7417d82f3152228fc4ab429d928a5b0c4a18901130610244ab896b053a07bc4ae8d031a0e2a4463c49459286251448082a7129d) (q (ReplayFast.packedGroup 6 0xf6c1aa81cf003606a40e881c90d5e0cc43838c2501a60c3c10982bd057653640d942bb8346536415d42bd88da0074b09954a857724d4482895f1202246a0d9c01b016e11ac08381b31266240c48c896301e2025458041b3857a006c05b845f009a0bc40d983130a62242449b8995062a030458783ad05750c4eaf68dbc85e30af448f891311fe24841d6831501822d2415dc705249d08ee0e7801b03a202dc22f804d08d607240838707106e24bc1dc9333184a0a6c06982c5298507d6088823108d61034232840b03ea0c1417e83b9076e0ecc11d83db136a25f449f85850dde141c4b889a706c651f20fac2bb02220cc41fd846d08d6117c00e825d0706155408894d908da117c3478a9704622744088801b073a07d45ea92d918ce0f74b838957125226ec64b86770e9d0aee11889d107be04441988b9b2ba61e62088c8170fce04445ec81d11219044640b82f10fce0a6c162831317b2044415d80c11275044600d80d507be0fc410981110e120c3c61280d285770aec19182f10fce0fac40b86ff06262f64088893b039e1ec491d892912ee03c415e872d06d20eb4bdb431383922f62178c817180e0bc418981cf12510c4e5ec881685e3205c5e88bd903a2043c00d82cd016a1abc22f804d12ae25ac48680470126436a166c3b3064a0e041fd42bb84620384236801d130e27541dc82bb064a0b344a283fa859b03844c38817059a03844c383eb0462275440b840912562bcc5ec81c90f6224f491d897901e20da46e589c9157d0b360e78bd8857725b40708987102e0aec5ec4231902e1dfc11881108577068c0e481d1039e24f4487890112550a8619283b307020ff211dc46d08d60c1c1d9823a853b102420688d08463014c40b8235053a06a44cd94d9054225bc373872723ea18644df841304622642150c817053a06a44cd86df046a014c39391f50c3207c44c78231a52218f440b89cd0e021cac4b589bb1292270c15d831303e616dc10b82312d1a268c25f87e9105a22a416687490b9d08c64b5823112190a764e687a5135d08d64c280e181c227320d4c409081a006c50086ed1a260c6c19582ea81c3205c11a81a901c20a7415082f1102e014c207840b1796266c4dd81f1184a1a9436f898f1346270c9488705097e187c2db894929b225ac15d81f3140620b441987e911561d142e742f1902e0f1c207840d08164c2437592e3066e2f2c4cd8949121a270c61292c70dbe0c643818217134625dc25f80c3057a0e8c1ae883905e220b4446931909ee25ac214864325c106a6070829d102e06a41ba82a11796014c236846508162f341d2837b25c61aaa1d2c4652d0218f4333437b83e2263a1bac235102d06a640b823501c206a2150c409081a1bb418d837b09cd06a614e8817081e10344948bcb12ba24ec18d8c25074a266c4d18705018a0dd44dd93090dd6252419b92c706320854150890d12ee06a415e835d16524b321bac0530826263c948894929b20c6410a896b03e6222a18dc409081a151c63440e1902e0f1c0708c07021e006c18d8a0129b202ea18dc10f003657da179c3c5038e5eca070c0e1053b205c1e38c0683e326ec209899a81c307c4087855101c20a74298899a853b043c2a88fca83e307c4a6c810f102e117c55287750f620a740268842853b043c235845f0812103426841f1821e205c1e381f10aa2301a0f8c0e1025906ce57f896301262422096c99b013225aa070c40909d1014e40b80e100a62f2c63b410b91122612029c1b300a61ba4096870703e2043c235845f081e1024206801b2ac6013417993950eba1cdc085829d0232388408d8dcc853b3e947b5811f1b6906ce5088052825b04b402981f1021e006c0d940e1825a014c0f8810f003603840d9c0bb140202d2070c0e106ea06cc4b0898900a607c4087829d102e103c204840d0aa2295c1cc92c70dda25fc298831a86eb014c0f8810f053a11ac22f86e90e622f3c3b982f32ac506ce02981f1021e0a74235845f081206cc500855706ea07c4087812d0036014c0d98a010176117c2358557081225bc4ce80991f6214b44d987b10dc906ce0d981f1021e014c096801b016a154414e840906eb0dd48cf455188d6117c204840d0aae1bb4276437583e20dd4096810f01c210241cf9162836707c4087812d003602d4070845f081224444b781b301260db47d28f7b07324b64b8393370dc908d64e687b3135d04b6a6c805397a207c408780e1053a205c00d8053016631dc3ba87370dc2348405d8235139502ce2e2898a80a7038440b840f081a4b1c96c864d00a62a944c38c411311014e0f8810f053a11ac22f840900361b8437980bb0aa21de402980b32e0e04b2326c40d081e4b1c39e81f1021e0a7422f840900361ec491d8c7f071234843b7864c8fcf301c40b47b188d6006c0858941020d1dd662a87b10f56275a268cbc70aad08d640b8409081a1eac11a86f309d908d611a81f1021e117c20484d1053a1de40f8810f08d6006caeb46e58812043c22f84d0846b07c4087881708d6117c20485510dca08d47d283cd06da0d6c7bd897112be169c96c4235821e11ac204801b0eea48fc083923b0fce08d44af809912e508d61ad82348fcf24cc04c89368dcb11ac22f810f0aa2103c204840d00361dbc37287750e1248fc963875d020e333c49d80f112ed) (ReplayFast.packedGroup 6 0x244c0d783ae846728fc19a40e1866a19bc4e680cd1862087410a846d08ca1c1c07087c30c921a9cb9680672de907fe19a81ff0b0a28fa0ffc6dd066a19bc0ff82c3073208cc62d8d588467054c03341ff939a03343ec86dd066a30c410e821503fe08cc51f839f04aa191ca9c41ff8812102c0ff833304a659fa119c2f91862273406687d107861b9419a866f081228fc9ee840283ff30c44e680cd0fa20f0c20783350cde08cc37286dd043a08542068255061e1b54963839f0aee08ecb439587068e1e2c0ff46d58dba0e5a0ffc1ff127515de4e680cd0fb21b7432385770a8e1bf211dc9cd019a1f6437286dd0f4230c423280612dea42fc11d85770a8e1b5236ec33508da103c51f82070df20df22bbc9cd019a30c43e887d9078615dc2d7433588da117c347845f009e1b7c38086e1064e0e7c4e680cd066a1f6410a840908ca3bf4030809b03861b7236fc6e122e61c0436f89cd042a117c193804f0dde1c664a7836f12991b86618821d042a117c37047019862087410a845f065a2724370c04f0dc11bbe8b990c32c962a5236fcc31043a0854236845f009e1a3c36f832d0dc310243708efc8dbf117c236868f009e27340668c31043a08543728efd048e1b7a372c7070e121f42370c09b1aa21b7e6b3840908ca018404d93430dbb449cb3691928dab272c4d1890d12d6187c4cd46d393961abe4e1861b1375161632285848d4b26bc25d898e8cef01bc0358de48ccf384c034905e8c87103c20588e68aef1c24204801b0816113432193dd006615dc2b880d28c9b01c477a46438812102c3ec8649089918f64ae82a5130918b654b909e8c3f025c06d461d862e3aa488c4507881a102c06885068c2727542af89b08b3b0eecb9f41bb8b3a06e40dd89808b3b241c0de890a876310a48df42ef9362259c4918a9301220d9a11dc40d08164eaa10ac3b10816103c10a82ef0c324c44236845f138608ec4e585850d1226ec30e85c70b96090c0058f39009e381a2c2c46d08be103c20486eb0b0908ee205840f042a0bbc30c9311138611b422f84090c3608ec4dd43b18816103c10a82ef0c324c44236845f0812090c4e1859d1396186c1d889ba8b3b0854177861904861674236845f0d1224b44e643b18d1e100a177c21504a20bbc236845f0d12013c51f8e790016102c8ec8409236a373c8fb4321958a2b9479b80771b450bbe10a82ef08da117c204823b8d1e08ea177c251042908ee12184028467103c20486d30dba1b542fb89bc842b00d44e680cd05720fdc1f6894912a618643d0829b08d61194b4682150e0e1f343e1857f058a08ec0648233136a268449c83b10ace4b5c8b788f5104a03343e683ed053608bc0f5969f12ce0de44a84233846624ea064c0c9151108ce20481af007210f4535845f134615840278dea842b2734066895304661f3c14d89490c32103c20589cb0daa08549774233ad1a0ae44a489cd019a254c30c87a105361f1400589cb13a2184c19086d52d961cac06488d311b62da447988270ab608cc17787848c2703343d089a31396274449d86d52d961cac1d885671ae6234a2e7cde70b8b01c46ce45b7a536393a0cfd641033d16968c6806d1e2d167620784091389161634785ee8627009c189457b8b3a61ea15ec135057915460418bc08a63198caef452f86662aca287c15715b513de2d28a7680cf019c16241038e12040a268c4910d2104061458100897f0e24ada441386e62d621eec7a121d108c60108230874b00948b4432386461c621bdc32f10550dd6051911686c71ba45b7435d898a15ea19bc4ad148503363a180cc86630b0469d4193a7fe064a195c47b28d50c6e01095ee8633142cab6431384da2a62179c47b2bd50bc667a93a6859f0084c1d42bd890257e215dc48126bd0a8623e9564853b120c93942358b7a2fe2118c27330a9085e38393bc8427129428741f7a3b660d20fac4071a61069613081f68223335ca5040e1881e102cbca40cd902e07d45ec8235022208c44e883b905760384109896b054256f44bb89290f622bcc10b890d034a24ec5e685770512033210bc46b08be0a74179855712765a740788dd284270aec11881f513a20af4486821700a6044411a80e104260ee41fe870905360b1454d82f1062e0d5421e846b08ca006cae188d5105e0b3c04880ed2e8242fc49d93e300662a5cc1c8d9d1bce05bc6e942f18c3200cc4b48982857b0aec18b821704622744070870905360b1411a81110772084c1fe8a9b06aa035415e882f11aa570c30c843d00a610240058a971e72509c7318403147d0af620482cf16920244049899b310624a2109c2bb042e038411a832507ca25ac542837912ad038611a823103ea27441dc811101c20ffc2008355064a310c4b582130c32184a15dc1f5139508ee232832f2cb9085e0fa89cb007208d4088823113a2038436a898f04760a6c10b846d003a2c9c12c4217881e102c62195cf042b085410b895d0d4a270a11dc235046227441dc811101c20ffc2008355064a310c4b5862d04274ba44ab41f5846a0cc4088823108da007439186b913a20ee429793e90f3106ce0bb8fec822303844c28111046211ac22f801b066207d40d481cf03a21abc2ab80b704760fac1098feb0365084e22f804d035211ac2ab823129b2267c49789710a62026418941b387d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc495687bd054e0ab40b3818d0322576c919843d13062abc79c8de6855b006c0df817f278d0a9e00d80bb1252049c0bf883682170134066810b07fa086211dc04d019a4fec3af401d809a00744c240d7a2d6445c204807900e631947108d950ebe026a059c96b2b5a27ec486809101ad007602680b3102e4fec066846d081e007420681b7058a1d5c3af82a70dea08ea153c0b3036e1034026881727f6033420782c50eae445c4ab836b12d505860b091190e2e1b644b1425f87520e8c4be41a787ae0aac0d3423b96820972059c04d01660866640898481671e8402680cd08da117c37480b32612042c398868d0ee502ce15380cd009a02cc374840f081a0b14368873717a1085628389a4836f0aa44ab41b188d61194386936d19de157c49041af809a2612059c7070e1202ca0d3c215129504b6a2b918a809b11b400e825f04760134553812d1336069c9c580cd035e102400d840b01ce02d401a96c3049611320d3cb8f0199013614d80cd04321f2c16283ed07ee1f0422f81af009a04b42358465081606dc491899712a21bcc02383650362069c48582ad12710d96207840d1bbe31741b286d10e6e25d20dbc29b019a086416283ed07ee117c0d7804d025a06dc49442adae7615fc92b80c8836f06dc156804712ad0ab6236840f003a103400d8c5d13361bcc36894db314108661bd881704320ab462989ae84330a6c16280cd04321bcc5e789d087fb1ba45e743f5819a1024206869286f704b406682fd8812103462c4219825a266a0b0c0b10de605820d7c0cd025a1024206899b0de615342734161881210342a684ee825b0864114812d019a0584ad6803482c3033409692f9099a006c05b814581c60192096c4cd0036051405d83f5188a117c0268219019a24a409689af036e14b417e8dbd1f7e21247c18cc3198a01b457a83f12abe3a520a2c219019a117c0a283fd05fa25ac02780cd012e24340e5839102d61d543b0837b012e24340e580cd072205ac0b0832f07ea26bc207840d08ca006c0308a691276361c50583b3035e1b4416583f921ea33521fec145019a0e4400d8563065e072c47c83fd152e0ecc5344563843208a401a4145819a086404882fd152e051217ec7a10f9225ac4e586e703de18720a2c01b099a02e40e5832f019a0e4410c846d08d6117c207846500a623e41fe814507fe018418382fd02ce4f540f78219045200741048039087a3ce46ff43f5899a0334235801b0f960fd41c881cf0a96158c54b816727be05121fac4cd019a006c2bb92f907ea02dc18280648aef086411484cd003602ec11d8035019a1f2c19781d1181507be4b581ef12ad158e0668391039e152c54b816a85a30b444198827045d0fd697c87cb003656f461e81d1016d0ebe207840d1822260c38582330de24b42119c40f081608cc3074219843225243d080cd186211b400e975125fd0ab6b5f80cc8477303c0664215842a158c49842198432252406688170f96103c206832d04a208ec385821f0c8619045a686a5055a0fe43b38a9700ce1d5a156c32d099a102423282ad00c253ec0e281c11b1634fc6228cbe855b202c54b89de847708ec06688170f921f2c266845f08ca006c12596c3055a0184a7f817b038a070428380b9009a31144218919125623fc49086db0c3d0ab640b823b07c603343e0846508da1a9c128801d2b0e096211dc0cd102e1f04232846d0d4e094411d823f2e5a30c211dc32d019a11b400e84652aaa5d441fc4219819a205c3e487c108be103c2048465081608cc307821907ee2524156804f00c60c8412186d32e8e2f1210cc0cd102e1f2c3e487c10812102c1d783f507c60fbcbc0840b081e08cc3078817099a0334235840908ca08ec36985770baa27444e589c313761c4c46988ad04322574ac3821d29f6026c6a645d58d7e1b2c3bd95c900cd15de066866f0aee2d7c3af45779a5a359403c929b18f908ee066840f08121bc42f7823b0bea1d4c5d4875f0aee16164098c9318c601b4691457788da007423295e5291d0ebe205840f019a1f04119860f0f92102420683af18221b4c19686f10bde08ec2fa87530ece088cb1782fd07f10ebe066840908ca3adcaaa83af01361d9c55343afa24a30dc8c84399a23e451c2e690c886fb44b48a285fd229108562ad855f0a0e251a066c0cd042a0df44e4914686fb19bc06682150812447c04d82150c5a033606682a792920a9c4ab43358136383a199c06d1da90bbe01294f28477103c204929b0bdd08ce23684650036102c1128aeb0d4d06764a482ab1309038698886ae819b038436e8335139a28fc2c28a3f03d603344ab837912d5033606687a1033a25acb6289ca833b19bc06687a1081e102430c92a112d6272c4cd83170ab2067471641ff8c3218844e340e183fe038436e83350cde2734618821d042a11b4207840908ca2a5c51f837d0b0a100c32386b704a600dc571806104660ed492483f88467103c2368a3f06fa1adc06687d104660f0c924423394161c64b1c826f0ba907fe19a866f081e102435f85f7147d038619a866f152e019c0ff8c31152e273406683ef043a0854196825501c218641da83550dba0cd433787a108da11ac22f840f0812119400d82330bee18ec32386f70d6e00dcb4396f527ba038cb9686a70f8a153cc24801d0036058c1b382ef123a) (ReplayFast.packedGroup 6 0x22ec45b423b89624da2119c01b13c1086609d96da842b1bec19382e683ff087c31d92da83e7002c78a40139002004a0f8c46f147107be35485f9095a50020dec74d15d1047608e869a837701c477c41b9a246026c77c41b780e636720dac547301506c628c96ee835f006caa5925d25b106a619382072eb1069e0d381a900f201ac83c809b1d8906a60d3905f144e41720d3c06900ee01d47798cdf223904e66f28de11bba01cc66f8d8e81e303c409c881b067d067e00d9398833b006c1e182208337008408c8048832319a483a418d890a54ca0b0c06d1de1042ea6484af04ea1b8c21d40fb81be4314070c26921a5037e1378a6281af09bcbf640cd9e16056474c40c5a3e63d6403890b681733dfc7e740b385f60c1c1fd4053a7b245aa026c43f1c85007636b80da803701344c280cd00a6006c4e580b3003a205c3d589d1179e06dc16240b38c32103c20586bf0de203841d7401b80a6186400e801b019a5cf4b40803680a701344c280cd0036007440b805313961eac4e8923f12760e9c0d68731016625ac18880b9133630944d180c52602570c2ad88df25b21e6c429897707860d5c31e83d081730fd400d4053816625ac00e80530036013406681a92e7a266c48680b9137607c44c79291033a25240f982d08173033400d973d121a00740d4899b016625ac0269309033a25240f782d08167007440b801b009a033416086f5179e26144e887ab1a12272a00ec0cd00361f1c05980d70dea063408581af01720c743d080fb075205841eb801d01bd06362fd840f081218645be86d3040e17d20b0c85111ae06bc05c831d019a006c3d087150db20bf2085c1b7035d03ee00d80cd0f7e274206bc01b019a1efc4e881af036e035c07d896a81bf037c4bb40fb835e0ea405c831d016603343d08409081625dc06f83d710a2235c0ff955081bf06d40d6892901f624ea06bc1af075202e405985fb003603343e387a112d60c74207840906ae230454e88510c321b4c41886f10bea07ac2ac40b9803603343e389ca8167006c06687c7139606bc00d80cd0f7e1e84207840b1386274411983a90c3202cc4b5955111a6235446f88f3105e214c05c80d705860bfc4bb86170e5e5a9a06bc0cd12d61c2c0d7840f081a1b4437889bb244e255a05cc1af003603343df89d107521e8402687290e6e1e0c4bb86951182190c0ce40b3819a006c3df82330c3206bc4e883a90e160c743d0804d081e103420582c10dea1b4439487370eaa25dc05988d311be23cc4298783003a1a54917863c8167102438a86d9251e266a00ec3d307ae0d6c0dc89292b5a243200dc1af003600741e580b2803b006c00e83cf01670b14085401d8166006c085801d019a153423582c519ca57240ab864b22d502ce00d87a1009a033405c80b319ca4c7c10c40b38216006e00e804d019a103c204840d102e1da43b08755031a02cc5e786d10036153405c80d7257613b206bc46b08ca4db43868cef19ba035c06f836d036224ba06fc9710abe259206bc96706da248a05cc1b5037a248a059c01d019a1d943b48cb300ce45ac9b98c5a80370074622881701720634066846b08ca1c3418683070e0e1c249b6801b12ce265c4da89a113620c4488c80df11a624e442080fb037e25d40cd83570c01006e40b87090e1a02e40c6801d0a4a03340de801b063a058446e88df114a214c2d085a3097602cc4d3898d075200cc0d340b3837a157c2b08993127e00cc07d894b04be0aac1eb401b88d611949b687090e0e0c1c386801b13aa2694059855f01f623c4b008cee8173035c0c8846b08ca4db400d818d017201340dd801d019a1d943b4845f081233a469b8cc11ae235e46a281d92b92562423e816d18ea3344139942281af064402681bb019a00743aa87610ed211ac207840d0da20b14672829b1966572406b4191831a007406687610812103400d854d05d50636066801d0eaa1d843b4804d081e103416086d105f62a340c681bb032215340ed8ce8832331140a88ce8831b11ac22f95ad2605007622f804f003902ce4b68979062227541ab83d5109e23ccb5595b10ab6184c10a893c803b01344c2801d031a0a6c162810b102e013411d840d019a103c9fd8757272e1cdc4bb801d05360b140858817009a1034066840f27f61d5c051801d031a0a6c162810b102e013411d840d019a103c9fd8757272e1cdc4d781bd04be1f5c1ad8357016624a20c6c9af031a033400e829b058a2f3c37a840d0216205c207804d27f61d5c11d8731255a11ac232801b0322067c2c0828902d65a3405c428988d611942c0804d2d1a07620cfc19108ca103400e829b058a042c40b80cd081e01349fd875704761cc4956819f03b2039c5f083bf296209fc93c82b7043e49220cfc0cd05360b145e786f5009a11ac00d816b2eba02e4b2080e9077e4f3ca584191819a007414d82c5179e1bd4206810b102e103c02693fb0eae08ec39892ad003602ec0eb82a6831b06bc0de80cd003a0a6c1628bcf0dea10340858817081e01349fd875704761cc4956801b078a06343cf8289032202ec0cf82a7824e24a20cfc0cd0e620f143cf829b058a013423281db04fe49e429782b683230a6c162801b032206fc05c95e902d106460cf816a831b0f14066801d05360b145e786f50de210340858817081e01349fd87570476)) (q (ReplayFast.packedGroup 6 0x38c2417ca7d1055199e33b8666905b015484f482ba26a209e0358e4e904b49249f7481b8246374240cc48d05d21bec3b58556836705cc0d9472f81ce054426d84e1284a13fc39748178ac61412409cd5b1ab21b423efc7df084908660bd82188fd301bc84747e7810a04eca75437f826e0dfa3f1c18911c51f7e27394448fb704fc29847cd8b1e396a3e5c57b03a5088618482f7011e08823ccc5eb148a0784b9f834d0f311f26139826b222d040e08185828f8f090caa747c5887e110c8ce47c3829e430416c80e7219d1efe21f8e328f7b1234b9547b183c20d24bb29683003d1e66198820e8223197408882430d6e1b04b1595792e6a1ddcb9c4649891a19223c2cc731b3a31d4c214783888639823bdc4750b1a61f23abc4270ead1dd628694208edf04fc1a581088ec31364a5a475f88e611d471a47578886296a346c5ab29821a342348cf08eab002c6d346f1891a197413f978729a6569469786f1280207a4316475380163ba23a7cca11d265c7c757474580163cfa3a0c4890eca16acbd08c352af61a3a39ec00b1e8d1cd6ae295788e634aec087857a8e5f179c2eb95308c5b09fc942862d10791cae0058f508e5309fc9f59285056a50041ef83f724f21aa4258873d0f351c8e46285568e335a5c72e471788ee11d47364715a4924b22389c00b1dc51c160058ee08e03094422587008e0705442bd8b8c8e036224a1c427daee609f415a806300be0facb9c817b297519b633696e68ddf0a6c1628251161229ea374d2b30fb11b9e903858d241d1b8e0bd8a808dc30a3cbc94665890e12d420f842109be174c33246df826e623a070c0df01c10a4628682908dbb022cbf146d78b360312362c4950916504c22585e3206200e401b84eb04a60394a2e86c527911b56b7d929b1d351b4e0058f4c8d97002c74346bf8cd209fc7f942eb83c20baa357d29b20811a965e4978d19291a6e1ab8bc9192a166488b83ef22951a4e1dd880a8d1b1d9461a8ace8d0b09fc942923b0d510afe15f8c888d0707845a297bf00364f220cbc30d060e065c9b8466d96c211c20a5c519029614c2325c00b1dbd192632e94be87930f248a583cd222d0c9619282e08c873b6400590c48c8309bc475463d81be23ac88b442b8e061c14215462d8962139c316463b9c6618c6a428e6085ab1244bc340e9afce0c3c07482d487930f24b28462d896258ac930846c8c3f010caba461d888a52f230bd3c52ed62152309cbe31b6d180613882a68bf31d6cad2401b80365ffa2fbc01b0d0914ae00d852a8a93006c2a445d5803651ca2d1c01b13f9168600d8a068aef006c4924563803658ea2acc01b0d05086e00d821a8a8f006cb76433180360cc2297c01b19d514b600d925e8a0f006ca9040a9803602a2278c01b272513be00d935689cf006c39a422180360882264c01b2ab511c600d926888df006c91b446d803611c2052c01b0149007e00d801e88d71e4c3a044658f1616ba22fc44b2495103e1328657088617f415385c9045613c4318425b86820a3c12d440d8036090c0f093872dda43d21d0d0f5055d031606283a100da002c763440ba17242c2204c08b2c5d0fd642d887f168505161218fc3028a00d21e8c01b03c24af4bde93f2875f5954c4043a784da0bba062c0c51bcd0e860628de7062301e483042ff907e37740398d8e829301e488b40c5a52603141d382ff02920f54826414985fe03141d3804b02923fb4591908920ee5fa47be84cf080a4a6c84585cd2aae292442b833b05264a1484642ff818a41dc1d3929b211641b417f904d009e012c926848f021e10f484483d106f63df217fc0c505fe4e8c84442ff818a4a6c84585cd08ee0bfc7be84cf151e50fa17fc0c52536422c2e6847719f63fb488784bb0379031694980c4854f11dc92040c5875e00b42038041074e0c4494d82ff16465fa4025804f054e043c0a484631fda0fd41ea80c520fa412c7bd850d004e02043ef827f210a0e8440c87e307fb5184a1943d58096090cbe38387270d031621f804b02923fb40278463021e4a6c59182a72fd200b420383fd0a1a0f54204808106ae5e14014978f29721f7c2c5805b10ae09fc3fb886328220312204d7e91f010ff621f8463005a101c24e80411f06414c04080292de6215c42d87f7248e218c3ed887f11c20774854825904ea3334a0843f5a10642b47c4843f06ae5e3ca5c858b0b1a016c42b90b50fee218ca0843d7819616d42c043d58a1a12740208657065620ec2e68f7685ff0e9c17f83d384860dec87a82b886f74a6c67d837a85ff0bfc83d83a7009e123c21f80a307a633ec1ea84771f06414c165826f0b9a4994bf681dd27d642ba1e9c3a7075e013c22e848f014610fc23183d307ab443c82843d3887e414c13796f32fda215c8578863250a09fc251923b0bf61ac21e8c477099e00a4a5c885d1006342c2e18a8e877f090c51943af86223b1a1d4c26f300d0e9e18883a39d8e01cc830437b8036012c0f0804f08c6523c35c86c72ac202941b2d4810bdd0d5e21f96f0867f133c29a429184d21d345aa428d80364af40f097bd051a0a44503866c862356dc9498310863b142c2c6853686230bfc337809b20f50bfe94d90a285fb1324b1742eb8cc62982168d23b25090ab600d823b24ba48ea153c47508ee42b2144c13727cd097e3a684770cfe) (q (ReplayFast.packedGroup 6 0x17544814193852e079c16081932d420b5c256865d2c565d1418783210c1a2bc20c9c1e7052e0b0416b84ad0cba58ac0c9801901060c3c14a97e32839064e0f3829705ae0b04256865d2c561f7c00f944911ea08040c94297895a197447586cf05ea0f041dc86cf0cba12b41e088eb12160a5c33346cf895a1974b1581e72926243411c8247313a241c367490daff6083400c81df016a506ca8a43b981ce074c1f18c79077255a2485c65d095a079c33783012c560a32484c4ad07821e5435348ff91fe0c821e0c3c507821ab23efc4ad0cba58ac2e087de920f020cb3180e32eda034a40dd287103639423e6ce510f9a394a482d4cf020d240ebcc80d28ebf11e43af4901985a30a43d58bda91ff2834c198a828d4f12b435384330b1123e600c8083046e082416b830f24ee507247ad44911e70c3cb3189b68a7f239c058803486b30d64209c53f08262e841af8bba86f323cc1bc8baf06d62f7a1bcc37906e62e72479cb1916ce0dbc59948eba6fa079a473cff72c824e321acc3c706b214fa205d2190815238e2e5868491bb04a434248db80f604bc88b48c5a29616648a048c1a6a6163460648ad826a234a18ec47506392286a6795088fbf12243ef868890a713cc2b4484980ee0312417c07b00ee38420f3d47b03cd07be30281ee83cf4a6c0f346678cce4ec452f41e7905e079c72780691e611a1623d868483cf079c847882fa536212441781e71d8d212603b882f1b3920d66008db71d8120be03881e7105d20c6c4892b30fa120be0368de6905b2ad4b52482b80e203120f3d29b03cd1f0622291448e5301ac76e4685a87e225419f452f84ce62521d3cf3326363a42168c4cf16e9079e16888490d0a0e9c1688f3105a220acc3382d11e620b448b586850c0a079c39487c11c9e354c29792628f830a6c16284ad0cba58ac13f928526d249e43e094d30566237491d860d02fe0064919924929351ca6168916b0d0a18140f387291c9e354c416852f8a5e01ac89d452f8a5e01ac863452f8b9609b4297884104da172c0359699226d20b60f3872924c514be8ef931b1f790b461688a2f105e1a141688b910c0a079c297882d2c92498c2228079106a445c76a88c51d490e9e5c88605074d14be4178d9c874f12b429783a6905f20bc416c685095a0b44297860517220e9e1d387c08c93060ca4d43a78c9216ac3b283f7074e1f6417c86eb0e490e9e32485ab0eca0fdc1f087d903421bac940945285a30b441d398671141208609988da8de3095c18741f984ea0cec0fc43a785a21a14378806d10420e9c41688350c0a22b4b24844511163b7a1d3c4790c0a3d0c41884451dc23ac478485cb023e0e9a418c8ad0c0a3d0c2228edf1062222a420c43d271520d626b8ed704ce3b52378c68505a2208403686f1106920b603c8ef68de318147a18f3f0de211144168edf106309b4051482daf123a1c4608e8a90430b440f3806d1e290b46429986705a21a123f3c7511b510b463f388211cbe0b4411d4821895a1974b15866f060209fc9f5928526d20acc46e87290032079496c9233249205fca4d47e7895a156c39487c1a50a4b649b4472987ee5c6a378c0e7281a1f9a342c1af02c229f4394462da56a140628097f92ef1135e136862c83cf06bca4281e709ad18b6131911689af05840f7c44728fe50d419b925082c30584791912a82c305846cc80731c21058603c816083cf1254a42865d03ce58ac47481ee8883126424e8f2883cf521425681ee835f51ec410882d084e06bc94d844103ce239a220c1af10424a6c4168427018a01c442081e7aa1e34420d7c821084e079c47581af105a109c14d82c50de1079e4108427018a01c47b484270cde0c040d7882d0de106be410882d084e06bc94d81e711ce4faca00827f250a135c93c41af9042109c0f388eb11c6079c8b58821105a4a6c190862d035e366c789844111e506be41081af106118b63168dfc835f208441683210882294cbf5885710c6128c2fd827f250a49e434286a9056a1174b9c87c1035d23ce13697ab111523c6136888a91c7079c410842711c623ae94d88e78cce2102471c82d084e12540f7462d9dba01a482741ef891218b20f3c821084e031403d807100ee239c4718821084e031403b8071092e20b494d832113e236443af87571b2e5fac42d887f2b32079c13f93eb03de0ad4a0087c12e7249e2471c821084e031403b807100f6238c473d29b1b25238e244866f060220b4213862d8cba09fc9f5948d2b4a0ad4a0081e90c5a1f0435443e1850e1e341f097a491bb0a1c1ef82b491b7163c46bc50b11a7133c01482f291a31a243a1877a904351ec41048c5823e222a460c1371115208641684270e522082456c13702423a9a455c5d5061d22a6073942509c205449ff81a901792296045801e911b122417486fb0fdf179c212401385962edc18980130fdd222e2e582ef88fe0bba410d29b10a9069601382cb034a2084050488987de16b2443c76715a9214e4298d9c90ab21244508d9d105e2122429c0731c2921460358f30909f5314397484990563cc2421c7ab150d20b653e929b28f620b441c882d1e61210652f93b1107b01ec062483b80f2367241ccd9d106b01e477a4833a8f63cc2416ca7d253620b2417c073213d20b641780731059148e291979a905f4a6c41748319582) (ReplayFast.packedGroup 6 0x29e04380a7020f079c6ba84ad2f3a197408342058eb60bf2083c51b1dd9029e00d8087014e08140f38203020e5cfa102c3db03ce12b4bce988b0387019401a40a78036021ca3285ad1aea029a088c20704060e5c083d5090e7e0bf2071c1e70036021c9c3820506920bf2053c1e70036021c256979d0cba1a3c3ad962f014e080c17e40a78036021c32e81e70d1e1d6ca3283f30bd212b405387212f3a0bfc088964f292622ac480950905fa4b64262820526720e5421a810f087a0b1a053d27d0191021e0f385e9095a5e7400d865d08c21a1c9ac80a7010e038c50f85b50f160894083872508ca051c59584e703c21ab2083c0a7010e079c00d84610d0e4d6407185b50bd20fa429f846481c717a4256979d0b821974071814700ca072401b80350d4e11bcbf187910811038e256979d01c6081c2378397073e07340e180370d4e242436e92c681c712b4bce8039006a24240e392490d4e15c412b40c9848e0b4c1f380eb0671021e053868703ce17a400d84ad0cba03244508725010e051c071934f0801038e32e801b014e079c06488a126b211841218106810f079c9ac8687092211842f484ad2f3a524c2e0865d020e081c237839701c6021c041962f068a5f8a083c4ad2f3a00e401a890901fe03b418781df2c9903fe27e900681c70e7c1cb84e92cf2058c65391cd258d03269ac8461095a5e7444387e30f4649f43c8962f09f2095c2c092490f4e060cbf1830f07ce0ce2053c01b01fe029c44485ae814f079c2f482950e4a197425680ff028e4d6434384612f3a524c36780a708021f3c26387870032077c101962f061e13ec265974509d1029e36782950cba12b407f814703ce4d642f4979d2926006c0058243014e0b6447c964d2c860c3c47380e31206149c0cc40a783ce006c14a80ff07da0fcc00586cf0bd21c949ac868709221184256979d29261704274878d019215640768019040a032c053839d020e4b641b38a1714ca29d452c89f511ee29ca3c6d42703cd1b3e0f3801b0cba12b407f814726b21244bce949302220bfc1f783f300ca00d4273820308de5f8c21e80830baa075408782c680cb0394032964324910a5607f81e7048e4efa146cc29052a30aa07fc1e726b21a1c23085e9095a5e74a49801b11421c9407f85ad0b5e1f4457384c70f0e1e34274801903be58bca8b830e81ff079c00d93590d0e1244256979d0d9e235c103846f072e0e7c07f828d02c5235e0f385e911421c9434387d907e62b7415c88ab97e6452a367c1e70bd2228439286870fb20fcc56e84ad0cba04448a58bf308de4cf421a843b00661b3c0ec48a183ce2d1400d481b8cba58ac345876d1441146e28d8b648fbf0cb4baf47a785a6081445547a3a6de1184256857f09f22b7a205c40b1a1e426a3c9c5970b1e4242378c59f2172164c85446dba6120ae22dfd18d0b1e463a28ec51d232d140e281858f0b3244e2281d14d0b2644da263c7870f1a58bc00f808b098e1bc21fcc3f315b90a5e28185952fe9049e6168c2b0f4e2f6a053c1630706613200dd29b095a029c0f385e9052e23ac32e812725d6051c1fc801b095a5e74b21852c8037079c1fc960b07f612b4bce82ff0bd600d401b8203087a35d4bf1801b02d220dc2ea81d50b1616a4163d2630b7e23ba093c0a7052e0b1c093453fa5024acc01a42c7858e03940f386db040600cc9ce801f098e14fc04746db83ce17a4235d60b05ca4e1a163c1e72c1612b4bce85e90b82197401a8239040635d436d81690652006ca67846f0d0e0c3c16380ff08d51b6e0e983c10baa5f8a093c29703ce029c2f588eb024e05ac36d8793048e080c2ac479389d2286ca9d8a5c8db7079c256865d006a091c237853f1a4a10ec367845a8a7f12b4bce8b87058d0bf6256979d2f96007c17e950889cf12b4bce803b273a080c2b197e2852f0a5c0f388eb095a5e7432e814707f20bfc630828c87f30fe49c89768852f079c0538297040e08142a38034852f079c273865d0b82029c2f49643052e059c9ff82033142079c256979d0f250a5e256979d04660214be58203052e14fa273c0a7095a5e7436d87a30d0e139c97947a383ce1e4ead2935905191b6e0f380a70bd217ac2e08b812502039c232868706520baa232c7d908ca1f42194c4ad2f3a5f2c45040ab81565f4214ac7a3185904360868b7f02fa5f8a053c0a703ce1a2c14a8a8d048e0ca401a45bfa67e427c46b85be8d9f0f0494646ad895a1974b158a1f0b5e16843c586a68ccf448409b8e0e8c1b349400f458983aa57840ed43798b120de228eca53206647bc5118e5a81f3147407c45899576557461787a717b9116e91582de86f30de48bb4433aaaa0b7a1dcc8511c9d02be4f18b1f16ee2d6c36d80da814f079c0538295015602bc1dc8034853f10cc154829f170510ce58682a5166d0bfebe5984285bf199c160c2ff107e01ec22d4297878258ac1a6984c852b3c140f34193a44a4e72053c4ad0cba58ac0f385c1052e0b0416f8193260a0f049938295010a021c05386d10f261ab41da81d31b8e00dc219958b0b1216bc4f9933e852b079c14b82c1095a1974b15819307824c9c16f85c1120a0ee49ff8dc705290ee6100801e852b5a8447f4193852e0b040f384ad0cba58ac3ef829527fe064a16bc81b22d50a5616082df04025f8c07197e70106)))) (q (q (ReplayFast.packedGroup 6 0x34042d6828d0a062d5c1c487cd04c61ca21c4c5930b3228da17bc5ad07f10a6603280a700361a2c37585f50e4216f42dd82f705ea250a053c01b07d61a2cbab879725521bac053408ba96a2bec399948880cb022c00d80652e7e4af41dd958705324e1c9b082f70df20e2428382db010a0b921decc2d156e159c60b43ab80f206da1cec9d913f229745488a3a872f582c92d42b596ee0a7e3d58b368483240412087b50f5a3132120c90117da1ea45f44065ae06022c12080650ee24442120c5e1048a4d82032c24100ca1224bc34065848252b40329428821304fc0844241811617a40f0973f257a09ec39b877707d658dc1c581112ec1080e285868483cf1dc4a6f406584860194bc041af95061ea454341a9a3da163c8f9410d87e616b448040ff9506210c525408ba4da022a064cd5314a61d7c718408b81161234b94406587be509cbce80648117006c06480ff0116309cb9692bc820f249c541408b81161a2c2f58d108193006c34580c9296217ac2f494e4819350a4071801b2552452c08380c9053d041e04581e681931674ac3408ba536524c00d80ff01925ce434597a12f3a17a4a6e960b0b5a022c1219715035200cc08383fb08760ecc99e9799021a4f1a045c0ff03c2022a064c0c90e0e1c249548cb081a31e743cb82f50d721c82064c0ff00365ce434585d90bd203240d79229265206a421d88cd01a106be38f83f30b5a2b7445540c98d1617a42ec973901fe006c15c8241265206a40648305035e4aa496582b4835f45dc1ac83bb056903fe07f8cf930f2161207fc1af07b603fc34580650bd659fa0d7d8790d1617a400d82032652081c11c83972a964aa4a8581ae8727053c0739868840703fc0f3c68b0bd65e0207fc0ff2e725e7207fd7a12e7211c407f41af853e452a07fc68b0bb25ce400d80ff07b6019401a922908de5ba4bf140ffb0f21a2c2f485d92e72006c38f83f30b5a2b748a58bf324525f2423740c9840648a411b85630875006ea3d80c903ce56e40d7801b01fe05821bfc26706fd0cfe23d833e871b11d4acc432b86564ec2070c29b01c10a262408288870313bc1e8411d80520472163c043058d038e93e80e286f3156c2c8436789061b7a1a2c4810ee90ce622586ee866311cc30e432b80e619da194c4ef30850bfe24b844085fb11e438b42db8dea12fa16cc029177d06f624081bc85a7120454740d9862a0362163c40506550a563d08a5684af145459e422588ea2e12108c6ff0d69081620e94e08403123c43c4175a0ae4e0a0a2d86d26c503fe07f80c903ce3f0c936814525f103fe06481e72b7203fa0a3c1cd007904462ea81a0820f0ffc19680330b11040e35d86c70eed03fe0d7801b2e36058207ec203114a5f8a07cc3cb082503b60ec81db01fa05a2068c5ad07e60de2064d29b0192079c00d81af299a0582064c1e72a1e006c68840a794261b6a00dc6052f96006a045d60b27fe538a00dc01b091a1974256979d03ce17049ea8eed0a2e1454b17801b091a197434840879ba6046c6dd401b83ce12b432e801b29265e7404386b3014e022c06487df01a2090c0a3840081a3197410896d529aa4be41c084e92c6a03e4a9195a88193079c35985b52f5a12b4bce85c101921e5408380d10da213e4b3a40d185b61db41cb83bd02e9032694d81e70d6616d4064824704865eb451584ad2f3a0c3c7c582de8193079cbd684ad0b825d7c10896d505b600d4076974109fa040c07f408b814e079c00d80870d66197404587df01a20eac064824305bd03469a6839109a1032610896d525f21a2a045c1e7014e12b404580c904864a6c21940c981160bd418280a7010e079c00d96d53135022e06481e70036021c35980a7040a16c4bd684ad2f3a524c2e0811104865f8c94d80d1086a10f4019868b0eda1d6cad186d10116562c26584cd09d2240429389e50a390346068845a8223079c00d80872f5a28ac256979d29265d7cb6a94d5061e13a401a80cb0d161d6cad484cb08c25292064c1e70036021c35980e2814f079c00d80872f5a28ac35984ad2f3a524c2e087c3014e13a407180c902220804924830f0306526c045881a840312b43ca8189020e1b4427c8c9c820f19743ad834501f1038e97092950421029e0f3801b010e5eb451586b3095a5e74053810707b64924bf185ad01c608041c685d503a9041e00d80870d6616b4083411185b61db437e410783ce170400d84ad2f3a021c05381110f86041a088d7ad027e044416d8201299e0cc41a1817d0211044609f97ad041e0e7c1ca80190eda0d0c48281792fc5041e05381e70036021c07181070066076c1c9868a820f0804306939c81c7079c0438f04814f079c256979d0036021cbd68a2b014e0f6ca4f40a783ce021c00d86b30b5a0844256865d014e038c1c983c103ad038e043868a814f021c0f384ad2f3a28acbd6949e810f021c08380a703ce021c00d946501c60444121824708020edc993929b05bd044600d80a701c6044418282f507b20edc99382573135081620586f10f263fa484941b38366621c76241118036021ca3280e3014e04449df84008223079c00d808728ca622c1f985e901c6029c2d885c1065212b4bce94930cba4a6c00583e50bf256940cc862707220894479836714dd038e00d808701c6079c10182050222079a12bd79105bd) (q (ReplayFast.packedGroup 6 0x45ac17582a501f212343d082810f020844145916b0796006c1758bed02aa4d346fe826108b505568b5815502a237f46dc82cb064a2ee2152c79d296234043cb92fd05ea0b6a147d60b0509096e10880f9091a0a0414587810f42006c9fa916b028f099c22d40f981f24a6c06440f9851608440a3916b079603e41408781014e1e8400d825b2d161f342d683ba84b71e0412d929b1ca1096e8b5858f2cfa23ec448988f05ae33f469c414781f2084414080a719f21e843e68781028d03e6140828b04221e0405387a100360114152825b22d60f2c1ec8267312a0a3c17b879d296234043cb92fd05ea086435c82e501f10bde0bd8d5f05362fb4613805f0c564bfca4f428f84b645ac1e587810f42006c147879d296234043cb92fd05ea5cfc16dc6b905c603e2147c04505ae2a1c5f681cf07e630b212dc7810f42006c17b866304b61e745bd826321e25cfc2198a8705b60a3c61642f78f021e8400d858f0cc6096c3ce8c2d16f60a3c20942db87060e2c5f687b3189d0a96140828b04221e048c685bf054a45acb3e8367112223ea152c2111a8219bc6a782a505ee048480d42a585020a2c3c080a70f42006c331825b0f3a2a1c6168b7b051f073c1548bec828f006c331825b0f3a051a145c21107f244d2109c1552699084605387a100361104204836d08e60b6c14085930cde0c043c080a7185a0dcc9b98079009a3014226861927ea5c041088b9300be0a940e48bec84231e042398079168621ec44188c9080a273c1098873113621f442c8593094a09d4147828b2806116432c856918ea31c47128dff24920f2c01589ef0f76578c191821111a90dce2c984a5095e018c13a8373097a10f4915843506ba11c21b9c4af0b2612943c0888310f658b446488730bf6500c21d845910a50db620482db26e60d6e03c8e3285b70a0405387a100360dcc205840907f21104246802b08e607ac2c987810f4230b49fa9117097e11945a1887d1106216444d84190b86198c34487430a7a152c3dc8a8706da0d6c5dc8bd7103222c416d44bfac4e48ac54381c917da0dc45bd4465887e44b2219c04716f5102e1fc911e86e70dcc053929b04fa38521b9c0a7081610241b9843288b723b45bd43738036029c14087810b261e841fc91172c160a1424688ed185a2dec5f6804706e62a1c2a58c4e88831e74b599792886709f4864440b85021e043d0801b081612340ab88ed0865102e1408781014e1e8400d800b0816053c972843396f6104e0238a868817164c3d085ad2a7613a460444098502164c3c087a1003616b41f4c3bb185a0f1c97e95d515b90a061408400867f04cca209271067d0a061f4801b25360a02142c62b07f50a0603c8e64846f5814142828107d60ae427a823729f652b4b9c846f0eb610221fcc00b014d0fa6053801b001645221d2d2d50219029e94d83a51e62029c1d2882687b335742978c6c814f0e94053913485ab170c16a43a5a5360e921ddcc2d1a022f6a1d2c0a7107201cc053806d1c290bde33183bb1979029e94d80a6828f16b461640a7828e393c0a380a705ee38cc1d28e5f00360e243d0829b058a0194732878108160f6414d843d30ca0fa21ecc02b08e612341ec43e9887a0dd41d783e91b750f665c58b42874b38cc72f802b08e60fe473042f7828e1e8414d82c500ca37fa0a3c2f7028e186429485d0828f051c8f087a105360b1403280a7028e0e94200878100360e248b5826d0f4212341ec8b7a8803006c8f343ed85962edc9218004874b1e8414d82c500ca051c87742f7a316051e05383a505ee4cfc30c85d1087a006c1c487a105360b1403285930c6a01b41289865075e0dd474982cb02622eb40a38a3a85ef0fb400d83a5014e0e243d0829b058a019417b8c190f0201b4780826d08162dea1f4c2cb17710e9600d80a70f420a6c162806507d20e940368f40874b009423c829b074a0fe40368b38874b11e42469101088a2d0c43e8859300a0e921f4c3e907db01b478c43e98f4212341ec838905ee30643c0806d1e0209b45bd43d98e721e5c97e94f085ef0a6c17b43898f421dc4b4a815707d65e8c39c94d92551029e1f48e4f07d247841f480c90f420a6c162806507da029c1ec916b23be12943c0802505360b14285858f07120d9c3a58edd1a1a225c44788931192226c439885b0ada016c20091010ba20944a63843d05720ed413c882488031edc35186210c361062053c3ed07d21e8414d82c500ca006c8f690f90712029c8b543ed87d203243d0829b058a01948c690df07b20f948b543e9a67e0fa406487a105360b14032801b0b2639943c083ed0802380401583f91cd616b4616840b9a025acca25440187b2006c3d083e91cca1e042c985ad014630b43a592fd18550fb600d87a105360b1403283e91cca1e042c98e351b2e0f64710874b07da1e741e292fd2d665f0a1f6ce2118d630b462783d1039e15ec54381351b690f465bd82b907a22fb21f4d33f00da1e8414d82c500ca0f641f483ed0e890fe622283f506610fb632583891e0d0fa603680c905ee169478083e5804609b4bd343d98f420a6c162801b014f0facb0298732d66029c08643d186d62e645dc43c1821e0c721ddc13f0a4614c21c4c26d31290bde321806d1bf1029e05392d52e69029e67c80a705331224b9440a780ca006c053829905ee) (ReplayFast.packedGroup 6 0x305c1db81c507f627a4196809301862bb431180d883831224a4882052c6106660e081cb077a51fc27f414980361e8497e8065072e0a3c120410d8f421db438f8241072229bc5b180f1808e3992060c0a7091203042ef8b4e818302542c9810d0f02006c0d987a10b66006c0d981990f42068c14c85250502093c68081c9039e074462789ef150e2af40608b1317720b345eb83690e5a052407842998036096c0d9424f8cde0c04127410d812a164c3d0801b021a0a641ff85b3024d0a662c98095021a19bc18080a70f42006c13e825b15ae093c0e781d105320ac697b82848533029ca3f87a1184e02cc244801b00ca12dc5a794d11765093e05384890f42006c954879d0402110418182f5096e019412a9434821b029c00d810d253606b616f95fd018a01dc03d8e1e821b04340ccd3f504b5043605384890f42006c0d981270efe0f9c146872115721fba04ac593014e1e8400d8095021a06b42d98c2d0f0203e2086c0950b261e8400d810d0f0216cc0d9410d812a0662083cab91426179cbbf4095814e52141278781014e068c086859308221e8400d81b3020e4bf414c852503ce152c2a28a87182a0ac40e481d12d862af44f78bb92b56025440392fb09a50ac61e880a28533093c3c0801b0f42164c2d681b2820f19bc18087a10036041c68080d10425041e0d180a7189e096c14092a907e207240e781d1157a041c4f780c116262ee4345828b8bd65d62140c0a70f422b5a0d9c7a1185a340497e81b28427029c24487a100364aa438482010016084a13ec7a1024e3404393828c824f1e84093425b8f4216b2127c0a700364a4c13e8f47043301b4732421391d212da093c1270367034456e41ad8e724bf4665410d8b261e8400d810d043204340ccc0a7003603e694980f900ee01b40058ed081f303e46f84173a5aa0ae2086c0a707d6006c1c484890f4223b40b985df049e1a2c92d810c82e70fac15c80a700360e2424487a111da0e9414c41298f420ad422d40f980e21d52053d29b01f2029c00781292126394c03a9138825303e4053812902bf01dc03d8e188253003c07c80a71bd601e483240f9a536029c09480f91ca601a40058f3481f3029c09480f900ee04a600780a71bd6424c036800b1d9503e6038800b1b41029e09480a7091a013a053c0a7001e03e4094815f02e61e0424687a1003623b49fa83ff07922fb20b9c01b0359057e94d800b0036029c07c8129001e096c8b5815f0f020f342cb87a107760664246801b11da084c0b6817326f2366c7b28281150d066600d825b02be1e043d08af70366066424688ed13fe0a062a5972884b72c8c3d0801b0b2e096c10cc7810b660a02094c0f90b2e003c3d085b102520a2c10c41ada76644fa094c0a701f2003c3d085b10516006c15881290f02165c0d641298b2e006c8f6913f2766142c00d97911f8e04a416a86848563165c3d0911d232a0f3c3c083ba8517003c3d085b101f2165c053801b05021e04145929b1cb10a2e3c0815485031e841dd8c2d078e4bf4b598add108e0ac212dc01b02bf39640aac06900163cea07cc00f211e029e053807b01f212442c9800f0f42006c06281550f02057c2578e2904031ce43cb873b08d9057e0aa8781001e03e4053829b0b261e8400d815f0b62239410083cb1ced080614d83ff092223b45f6415f89221e844768c2c82ab003c00d90a481f3029c007807b00f2379a053c00f01f20554053825b0402164c3d0815f04c316cc10c415f8b66057a100c01b20d612343d088ed0401096e3d0801b1c3e37743c0825a814f002c94d80a68403164c3c082011859029e0aa80f9001e029a12dc5b30b261e840d640a78f42164c00d8c3b0f0212340534213957a20b45f6415f891a057a0aac0f90b26003c3d0801b0b62055400590610426084210cc3ff07922f6a109c781035b30b41dd879d078a06b455b41558b261e840aa878107d1084694d8e1e82ab4a6c61d40f9801e03e4005984681f3003c03b8a9e814f23b4714400f801e4784053800f02aa084c72f40a7801e029c3d082112d16032407c918f23d6394c01286e322de1d2c09b827d2272099c02487f30fe2212c937837f067608647e084cf07e614ea07cc0a704225a2c007801b01f205547348e7504b6581ca658dbe84b705ecb45843f2456391a07cd68b1c6e01e407c4211801e029c108918f23d640b4bbb825b2536394a12dd1eb04b645bc3a587a104fa44e413383f32f51096e8f587a107e633e4729812104fa44e412d90f304c6289419f814f1f81096e67c8e5302423584b9f833b26160e047e04211801e029c00d825b04c2084494d8e6884230984140828b253645bc3a58599093611cc6458dd70a1a14dc9378211110236fc152c84109790a2e94d8e7485034a6c71b426180f245bc07c826105160a0413e914c851709f480642818e96166402a97a9283e09b493781471102231c222800b2e02454a130c27d22a9096e0078cf902aa397a108c3572e925fbc723415580f2029c007827d2285051e38990cc81f3002c891400f82aa03e4246828105160a6c1088781014e1e8400d81412d1621344589071011a552c543800f22d60f2c5f682cd07660fec5dc832f028e27bc0498db8828f45ac00d8146801f05046bd87bd2b5e13b437b800e82ab03e4246828b04221e8400d825b27ea))) (q (ReplayFast.packedGroup 6 0x30e01f8d5b080e078a04bc41d012e04940f581a316b62d4c56380c313c60aac0f093870aee2cda061c31f01860374176880d163e237cb5096c716ed078e68f81c5a3ce0ca4428409780664acc1038125012d05f628281e10ac502be03f81990206029c086817d038a06ec086803303c63a34a1295d1042a47a4106916b015e2c7c16590ee841b16ac3b4881c83c746ec72781b3021a101c24f91e3007e477c877850b0b9259a4035883323cd071628296af05f20c24670417d80fe040c20e817d006607120bec0b309fe05f40e2c10d0377478cb078ac682fb043495980970df20c9c2f882550b7a16ec0f140db8db2036a059c6bd2cb101fe0cc810300fe02cc9b08103033201fc059803d0bda4a040dd40b3ab8e00dcb5780e70166108c911963f2622232c8f140b3ab8e07fc059812584d6393a059cb4716e62ddc5ad8621076101fe081807f02fa108203fc103038a1aec2dc807f024a4a040594125807a01fe0e285b90b7a1b3408192af0b8619ac0cc8125090e4d1c20f84cd006e0394928801f2c1a0c0c03f830b011e11b40f384b70d521e6c287916b23c6393c8778fbd026206920f3c17b00bd04960e285b9020619ac0cc80a703ce039cb1f841f08ba04920f3c1032b8e071436681e72c7e083405683270b460952106c09109fe043405741e7820605f420f41e3843a09620e2c10302fa519a0ddc1730165025e5a989e3163e025c0574125821a039cb0686ab024905f6727845d10a2018eb068062821305f41a18108836712142408e5083334a4c0cc41af893e121401f86570bfa2c146b441a99ab6299ca7a854123cd0666c228e4e82e707fc01c415f8446549205ad2b501690046a999669002222e2081d293020505563f48f30802704c4009410388be040a0a9c44b256618fc52894128207393c42881030896029c2b980370072039411f8155090e488c20f85d30bc6191426c91e91ab6204c2d5880b26b6054a0aac44b271651ecafe810d024b477c72791bb23ce3ef42858481007e35a43f594408207117c1958103021a15cc22592230b864ed46ad908f1c9e3ef4332812511fa195c8f341538f121f5a0a4cd690cf9040e08680a70b5e040c5b1410d84ca09ac6fe410386f2423a068c4cf05a652e2053d143014e4784068807900e60524081810d235e026c7ab410da6e604347aa8f191e96171c222964f22de436445c885b2972606474b410da6e611dc04d968b1a96469481080430a1a0434b27832922de46c4b0d826912aa347a086d1ad0806043487289b904ca5f5ca3d91b082934784949812980f2397a093c447237a5f2c99e939d087210d4385845d08d2108420f85b90bda5c5493f94af09861b44bbc876306120d44073808e821b17242e390e4820f111ca3f953d24b24e7207fd2b50845029e053914281e334ac1628e1900da3be40dc844b01e1029e05391e101fe041c03c807326e6040a083c0ff014e478403c92a31cbd03fe05391e101fe043408391af0136049a083c107024f01cc7ab410da3c204340398f40821b043404d919a821b03fc05391e1020e122c2c38cdb0896043c0a9916f00e63d2c1488eb2820f416c36240ffa3c203fc03c8073020738dc04d8da081ff4784053844b00f201cc0338c7b1b4203c6370880a814f478405380d120ca06ec02a9293037103468f080d100f634d2068c09b23c2034403d907e81b3112493d40d1a3c257f441e40c1a82618141029476814f029c8f082c10136057c83f40a7a3c2029cafe82de814f057c06240958ed2505424383ef0a1e18dc2d585170a2a4f843ec85db03c65a84955820c80cb096c032408b89060f92032c0a7290a011c05384890f42006c032808b01e21e0404a92fd0ee245ac0278b7b226a099c727409580361e840d980a7091202543ce87390f2e034439d830305ea1a242a785eb295e107412a80b28117006c3d080f10f020fcc0d94065808e029c949806501e21e0406080ff0b2e029c07f877122d61dac00d87a125fa022c1b18b5701b25b0c5dc837706be06bc5eb9495211d03663b5849503ce339c06c40ff803606ca060c0f10f02029c9498065092a011c3d0801b0182165c04a8d0101a2084c84740f1808e1002032c7a107e6006c032878103650306053801b0181019602380a709121e8400d8e59035223b4060808b06c62d5c03281552131019600d8d6b00ca43e41f58cba81171e840b9824080cb029c24a87a100ca08dc04540d9891217ac3b094ee81831a2c2f384890f4223b40938a13051902ce31291e2812b1e8462787b30f5e2fb40838c4c812712249dc977e808f029ca4287a101b216cc06c801b0f42030497e8095014e122402387810382040c12d854b0a8a14f45438e8d0bee116c25b809317da0744158409385520dc488b404783461e84053929300364bf4337830109120704081825b0a96151456b94b501e207240e880b32d86213c07f8e65008e01e44f18b1f01263e8a07fca25073a297452a84d71b7503c609480f101fd040e3b885ac81b3029c949801b0b2606cc3c087a101824bf404a866f0602029c0d6810d02925ad412080b3184e5b0c5d681c101b2185442787590ed6040c0cc84d90da25514a884199a8163a34a688aee8207072c2a689e91812025c7e840d9984e5ad461481a325fa47f408186111846066453784ff077a) (q (ReplayFast.packedGroup 6 0x142c14b8499058257f47088617035a57c42d789aa841720fc03b81a72bfa03120d9d117223a44dc70981b320be568409b803f05be2264afe87f5225636dcaf890c726fe44fa070ce150f92038489a9117058a082c10a844b08be4e2c01b83af13ce07440e681c7042e0d84349805e842b11dc33391210a161d342c68289053a22647cc87f501ce36dca4090c4841701b423b8eef1dee112c285874d0b1a04dc144829d11324c5c3fa80e71b6e5c9c76a40e1a26a385488b87c901c2082cafe8215044200448a04221888644b210ac03f229e44cc09b8407063251ec8ab420b88ee1264890850b0e9a1634144829d24de3e6444082a481c301b477b850b0e9a163414e80e110824c5a0bac02902360204457880f11c1055604d8ef48273002404d909e81c33bdc6c980118e9a04dc0cc400980124e8c008407f828214640bd96572fe10046070801100fe0d6a070c07f2316004607080110272002404d807b26e63b1a09cc0e10022026c41d40e180e60046008800901364e8c16f4095899a004a008c09b1e6200249b98826801301fc004919f0022026c004806780e63d12008d1e5001301fc00891990022055403f80a70b1a142c004806700f601cc0628ec324f616bc21e89ab135a09249bf908480cf019c004807f2c9e0784be3804b009e0b0c0a6813d08c6523c95c86c10d921ae4363834f0442291c92483648013029c0aa801100fe002404a807b00e6031406c8ec2812b1634201807b02ea082a004c15500e6004403f80a700ce0024b2780e1012a036478a4095ac9e163478a968b28f61b8427780951a7a04e48ac90191016195c091843d04bd02562c68407012a2a8c43e887b11224cc411b93cb0526404204ac43d1a8a202a004c50b0b1a1264b2780091e2a5a2ca3d922b24f605b421e8aa310fa220c43d8891119221cc11b856b09e6042a004c58d042a5a2ca3d800921ba46148ac809520310026070850b0b1a1f14551887d10f622449988863046e00249e597212dbe5dba11bd023068a458210ac4031e222c943e2844d17f504e68c3947b1e21004610a8155014e019c008809b00fe01cc7b480730136593c09c970d1e0e608c10998191d2504e6b2780730136591c78385c7027100460088215813618a40aa401182aa026c00880731ed100460338155014e142c04d840500fe003424c8215046e5dec302822900e63b7c7a38265005617340084237813601ccb238edf088a0994c03964f0e9a3c1a10ad64f042a01cc783421584d21d3403987e5300e3b7a109c2bd112a52e20aac07f02aa462a105c5af183d05560aa91de82730d54134874d16da04e45bc41558416026c0aa420b814e026c033820b1e62084c12597550429084e28584a708fa1014b27916b0082347c3a68269042a171c8fc866904250856b27916b0e9a09a4285847d080a436445a8a1d0caa084eb2781e100962de409e98a08417029c033964f22d61d3428590ef0b9a082cc0c8fbc841704d4168420781ce3ef209cd39b1789019e033807f06b6019c04d83aa80cf393c033809b10a1019e033807f10ee029c718918d232e460401f826b0a16498c0d3813921be008c10387eb28825a4c7d68137024245ac80d83ef02f65822103c50b1ad251ec8ca4139a30209ac01f8d41065246546b487eb28823eb407398012715019e03f80a700ce01e403981390136367209cc07900f604e424c887724c638d425795e50b1a142c6e68043012e37e41328207087a1124551840313b621ec4dc966910e6185c71e4207895e57946e6922b02da142cb38938b113a5b746da406780fe029c103810d00ce026c16f820b1bfa366c46785cd0082129c28582a11cb21814c3f420b80d63b7479985cd074e4e2c9ff843d04524bd417781dd024208cc756406780ce21dc718918d1a82498c86f81a7095e48ac01195e52aaa05b40c0901b0242508cb498fad0fe61fac9ff93491046491c11491912c321724a1e4207840e026c1dc42079c62498c0d38097a68248aa03fd293012e01fc0f1c0791cc507162c69204812f4a4c04b41a99dc217247a6409780fe025c41e809700fe57f4160409780fe06a41d5809700f206be370947b092a390c63a8dff1cca103c730844b101506a6053807f012e01e403981a908be06bc7218e670f0a398472e8e650bfa16ac5988c22835f142c03981a91c861e1473084070f0639942fe8249166227020d4c4770932390c3c28e65080e117c32b8e610bfa078459888171382306c2ae855f10de230c34e40978352111c04b860528fe03fe060845d27e2537407f41a9ae22049a0cfc5951bcd066655193ad0639040e26184c11872007a06ec5ab02ae0fbc1068ad10c6d030e22e947680ff01fc8f240b5a67a02d405d40afadc213fc0598e8c815b141417c93ae80ff0664081807f024e025e223953708ba10d49b2933d033e025c26080b30845025e912850080ff4a4c03f40958b9206f203fc1990206029c03f843d015e05f404b80ad1c9e46ec1358e8d284a47a48f18d5b1ab2393c7de8095004245ac09896930fe61fac4648863018606bc0e240c3835210b479840ad814e040c0cc807f015e05f404b80c303c2083c37d801f098602b427540c3884a46ec24f84632f5a28ac0d991e91ab6393c8ef850b03c2096412e80c30416083c8b58033048e0fbc1c385a103a5) (ReplayFast.packedGroup 6 0x1224a428d5b23d235648f18fbd0b561d9407080932e6245ac2668661023240a4a6080810b8617ac0d290ee816b5094073950d09c254f46be81510bce213c05e82fb0e0e35b410682e280bf017c89a40958912521422394772922179c08184ea80bf025400480050912521400d91e123be47a48f391e31f7a120c099806b1e6257f48dd85fd00be40a405a821d14fe07540b481cb039a00ccae38aca843b597c307963f0849075653f8af903960aac5f340b5806a4a2453f89ed02d20d541f78be705522864a11405fa3ce52148f195fd237617f47de8d591ab605ec02f983114fe04fc8b58d7f21de22340ea40ad89125214223947729225de4a4984dd0bae48a421c8b21061218b204bd6e1296a02b204ac0e7000a0024a42801b23be479c8f1806b1e6257f401a91bb29964a242fe9029024229fc0a7916b04ce2dca002c0051c2a025c0028009012a02d471984730cde0c04123848d18ea399c6dd821d0b561d94014810f02ae05047128dd30102198cb8094c11bfe170c5b082cb0a9e1334a54841a848f19bc1808151043b31d45678e66816b001471980051cbe0324002800900360254c46866f0602025c05a81b7043a013472e8ab11b7502d6337830101ce06dc10e9481015a039c01a825318ea093a04bc0051c2a00147198095000a002400d8097016a123410ac1f11ccd02d672f985f1cce397405a8aa3030358546dd4097800a06dc04ace4f000b00240028097030202548a5911f042a091c8a1424f959a55ba123c66f060208746939141225a51447cf80e72aee00d210ec4491a3a603a0c0c009030202548a58215891a07c63b297288303025c0028009003601e48a580b5223e450c012953b042e578c42d887f08f2047e8a09149015f1634bbe4097a13e025603c8005a26a47840049691012e02bc08f801b0cde02546a79197232a350456785ab0eca043c0ab8141203606047d680810a2245ac1338021094a35043378d4f091a437c5a782cb0b8617745b082e90a9e133400980a108a620143fe88231192491c002947105461a845d640958012047c8f4801b012906062f0868d290102562d5848d0eca5cc461a802508fe10146ac91e720523ef4567815722d6099ca11831b02da1954b808061298243bc23385c3012a153a08fc0e7271600d40a884db09de112432384ff2b0235b456681d3136e18ac9ee40afa3c2462c04b9691001247a4064801b23be479c285811f205206047de80af04ce098c8b590ef0ece49b2057c50b080a508c18d816d0caa018422e80ae830335646ad80e7271600d4a409828823f05ec3be95e51f7a117423481f1015f133c099802500924c6c3f885c324de52aa04bd691012e462c004801b091a47a42d5876501ba5cc48b5902904ce047c057843d0ce2198c5cb94c924fe530204bd18b00125a44200801b042a025a05ac0e7271600d4277844d1a3a12bca64922b2aaa08740c08b9526b6444cb1380bd016a5ee4914843a812f477c81491e30242091c87780972f02113433891bb25125a22123c2630b96222c98d8237887a4e2c7de421582f61df491584e9089a19c48ef8fbd099e2fc20f8d73904ce1d9c8b541d585962ed2057c765091a2f0c0f882ee814f17f453f40038b1a142c179800328b501fe0a0817b00fe03ac0ea4009814e00248a340a7814e4a4c057418fab424eb40c740a7801208540534161a8f644a2053c009014e44d43269060814f02bc94980a7001202bc89a964f26e6445c0b0823722821d34551887d11220f04025423fb0323e7a11bd373303254ec10b970d0c0a450488b874d0ef6225c44988bd10b608dc862863d225108deaab90c8842f1f0488f4161a6e6450408391173032447c1098f9e820f119488f40af80123854057810700120b140d382df109212bc223815e815f041c0538009229602bc70a83ef058a05843b485ab02ae18dc10686e50faa1bb4070806d25760374c2b81d709da1c741e286c9061e1e7c9f28ef481c30fbc3b486e501c105860b082172bfa427a10bc161042e427c8a0850b0b1a08dc225947b08be052601f8477225a3e7c8649149026609c432b8148846f01b401f858d0a1651ec0e3d12d1672452420382210491018e01b80630072583492984b500be0c0c0e39112842f427c8a0850b271610f41f780e7029e076c2c5803f030b44b4203824913d505861f7847702c2061410b809b2456025c0bd8f9902da5534a119002842f01b401f84770932498c77b9317080a142c2c68133099e0cfc29a86732a850616073814f2716112484f809b012e4c1c8909125218a100c80185c9024229e20b0c18502c2085604d911e82c301b493181611dee514498b418587de0b14b04909f01364ffc9c58181030a346c9ee844c81ff51fc223860501fd082e3f596928273053c0ed4107801244d2070c5ab02ae2b4c06e40af8012452c053813901c244d4057820b020e031403b8e148417069c7074107890e51dc0838193840a5242057c0e10b5644d488f8487015e111ca3b949128fe13640c98204815f3854162909f015e582c8968477080e1f246938ae1065201fc7cf91492012195c18d40af8f92082c05787c9228a43242e48b6316b62db42b0855f255e2a845bd947b2b35082e22589e683671c2c21c41ad8042472a070c0e10366082c7078ddd222e385cad0888f10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x127c16e96692752584c8f340df821a1e848b583cb166e309ca8281ba819f43bc11591e2810b04345a380851c9d02b60ab8487083e136491185d315a6501c405875d03a22b62042c085000a0034243841f24461e846ac8d5b10a257f4a7f803726a246ecb9d803923c2479c22097150f0231242148c1c810b477c03ec10d000a003403e80ad000a01f4006810d010902b62258e4f28821fcc87791e3117a172433a40859c9e12040679441099a1fcc21188bd0b8619d203ec207046e0014086852500fa00347de87470a4a04343d08085168e112c727806b21de40a48f18f3102421724a7f82c923c101f63d0916b0e920692006c21f228e087c056813926e60034002807d2242166406f964f222e0884a7f8eef093a08bc25e887d1122012c1a2813d200508be21e924b042d037e09c964f01be21f400280ad0272087c03e937322421664962800d0f421de4110822f29fe10f4777849d0979037e00280ad0272087c03e90c526e644842cc800d2c9e4cc44489121258a445c11080df068a19fc80184592b0a54ec299421d8b920872117d117218a60647cc83af114501f60568005043e04e49b9800d0f42337c123964f0ef201f4b86821722823bd43d09373118a127425e887d10b208fa03ed373000a1e84b2791170e9223140f5804503461194601844d0c32092c581822f10521fec03e849d097a21f442c9141047f52e411f424799be087c77a80ad02721274b2780ad043e00143d0813926e6231400691170ef21d2461580bd0b5a091c21e81070c0a12ac1cc94dd187d091ebf984bc843f0014056821f02724dcc12380731e3a53fcb278220848f337c10f80670159087e056800502724dccb27821f00e60884a7f8f1484431e841f985ad0441087e09c9373000a1e84b278779015a337c0398f3f000a1e84b27807326e6087c2cc8c2b00962de499282a917d508863d082950ef230aa10fc7470e923c2210ec7472a7e0e3209cc139223e04e470a8cdf015a04e458341d588ee125c21f97092de506963bc8b788273069409c8e32834b337c1d580ac827301e4056411b88fa4e14a1f40cf82661d1ca2082cf0fe211647af40ada26a479400280ad26e6033c274812d2c9e1e848b587790e92304a067d819015902f6c368403187d02b6413918b19be3cc2042c14f2b0a021468a83f30b5a54043b98c2a80c71e841c78f9c803b0a7c5bd4005815a4a4c00294ff003a3d2400e813922950076056929b000a16a4a7f80cf02363c5400e97cb09561124bbd84372f3a02f200ec0ad019e4dcc00e800d000a53fcc1180ad0b52018cc0c93730349046e06780ad26e60014c0c801d29fe046c0ea843d29fa3c5400681a59e7e3abc749811d192a0fbc783411b819e02b49b9800530320074a7f844d023613a478a8f3f27a22fc2067c0050b520694be584ab2f3a033c10e40bd817a202a10ec139223e02b49b98139034a450405680053032075421e94ff228e591c7cf85c701a2593c88b41d589565e74be585a9086e00dc01c80eb01ca087c12a97e326b61e3cae241a5803a02b49b98005303200342d48063043a01cc0d2953b03aa447a0a9c86302a5075624e85a9044221940a9914103aa451c8048f9f0cae0b1a110c8592c463e7a10ec073020d083675c8e9d023a3c3a08dc7c5023507567d1869b201d069688d912f200a3e6c08e8c9507de445a0a9c4a328b210b209cc0730039047e2228f4282373c442228f2a820714340409479286614e404e80a116ba0c5442288092b9902b6056800501c353fc84f40ad800a0074a7f83aa803b44d400e929b0159036e21a96610c1902b600e9293003a593c00e937323be6064a7e80ac819f1124bbd880b086e02f63c783e30c7e1f5a056cd39015a4dcc274916b017a464c1348b52817b11ec7de802923ca1d34814850d1792020429c843d112600dc400945e80c704f466d851f02fe018c9ba40b58faa1f6491d96a106b102b67de84cf2315007689a801d1c9d025e0bf813f03ad0256073947e8127054cae3407f8a2605fca53973100c7033cbcb401d803a001202fc0e702710076a7f8850800b002494d8009003600140e0800900c6017c002801d1c2a19bc1808073290a31d47338e611b3a1cbc2d5876501c201fc6dd80931c4a374c266866102360204a6085c30bd606946ff401d80be385402f8e5f003a017c004801b00c600147328e4300365214244821d290a1e0c63a8e611cba17f423a8aa317fe270443e888310f65b8c44887e10caa02543cc81871bfe170c1158f6c803b017c72f8009000a025c073805f0036018ca428e611cca007472140958912133420e88d0803b17f422180911cba2a8c01a888304524a243f08f6d0c66306c00e89ec80c7393c02fc0050012521400d866f00be0c0404a8079229616ac3b28c350126138426c84df0cc2530420e85eb0bae55149f08b1108e2018c0e084b6812b017c00480050912521400d8079015a02544539143228a08848968479007e101c8a0811f1f3e142c2c6813313ba21f2056c05f00f2450c00480050036039c056805f00f244b4004800500be01e400d80e7015a52148a28221012e024423c91490bfa450484f811f0a16163401a94cb10fa220c1149289201222443f08633183627b409080db0a69017e89a805f001202d40024063806e072c03140b5816a) (ReplayFast.packedGroup 6 0x4d84b8e9386830b0fac178417d890e1dc40ab8722811f01dc047417b84e209cc86a414980e242aa09cc70d036503ce99087bd0696137c26c82e705f655140794129a9624b943b3839a824f155c536979d27c1045ec50854e821b04bc0918fec80cb008c090806481ff008436540fd8cbe110c43340f18e9a09bc56140e3804609c4228860081c30d1c33187db15020974233835d2a3502ee0c39541051602ea06fc4752ef9033e36394688183198c57d408d916a1902044c76f011a176c28f810901125c1a059c74d026a09bc042409984de0432049c7430e8e1f9a047cecf00363b4203ec0810052143408b8685287e36240d592b680d71d3423d85cd2aae01ac42f84592f7501ae23d95f52aad019613882930415018e33d867f0b8611649c4842280c3121c27b4047888e4d9421c89150185004e010801280770b2c22683af174500763a6986d16e100360738a70800b00ec030800d000a0074a7f8047228500ee01d800c80c3007489a403b803a4a6c84f401d807601e4006800500c253fc023801d2526397a030c0610076003494d883a80c301cc01dc03b001a001400e806126e6018c7988e4f27ea53fc244916b04ce006c3d091e10f02116a031c4010019018679894ff00ca478201dc00d00d616da00ec00d253600740398079000a0034059800e803b0034002800f29fe0ee494d800d803a00348a3401f8b324812006c00d2526007c00e81e2803f479400ec00d2526007c006803b003a062c030848728ee5244223947f286a081411c939d0e1a4ad4a94924880c30074006803b000a007c51a806100c653fc8988055018211dc70a8d27225a45148a1803f0652110c5a1837d038e452444184590f023f12031c01d213d018689a801d803a0014006803b003e28d403095fd29fe01e409487a129fe037c02a8e430f0a3984598974b1cc901861d5801d800a003401d87a1003e28d456b8487003a1d0c3a4916b02ae4cdc03e808f0772037c95481d1039200dc030846914da10740f093c1059a083a00ec00d0076007c51a809301fe024c002800d0076007c07083b91c9e1e84a7f80df146a2b5c067815704d6018c5b1854502fa2ddc00e81d1144a2d4c58f8b5b13c61b6404c831709a900763d094ff01be0072070c005003e00ec0068a350f422b5c04980cf282a162c1dc857329fe037c120838f07b60e145ab826b03c24f049c38c6f041e03f49d440df8e120ca42204093803e00143d0916b079609a472788512c160a1459b408f8f42155456e8a0f051901f63a187a10b161ebc3d987a50aaa2fa45078c4c8077001403e803b0e8e450201dc0050f42003400f808f00fa037c3bc803b088e50d49c580f08077001403e87a1001a007c01d808f01be231404994ff0b5a26ac8a094ff00aa349c8a183290a16071a049c7a101261de206fc0050f42231461580e10b59023e89a807d803e003400287a1011e00ec06f87430e8e038c00287a1007601f409394ff0b5a09f414687090651049e03c88ce81ff111c09391bd2f96616c255979d086a1ec469240df800a007c06f808f00fa03fa092c7831c8503fe00287a1001a00ec07181e106920eaca7f947b0b5a110413e82410ee60e3c2f6820e81e3111c0789477084611742f6846f086a1dcc99e8d250e6e2e22078c6f30be61dca01dc44b0075037e04780050f421de40398079000a1e8403e8c2b0b5a02cea7f8d9c811f0014047874723bd023e0598005003e00343d080df03c20d2404987730ae61adc04740df8f420ee4a7f83f30b5a30aa067c12516f102ce002801f0f421de48b587490796393c5f5806b051e3cc201dc24b0bca5c3c3298a010075024e1a480930d6e1dca049c1e118c20d243b9808f8d7a1aec527408588ee097c45d84592cce12f200fc00d2526007a03ec59907ba53fc314401f80fa38540068093090e021403e90c9001a024c2438005019e01f43d08271004601b406080df29fe02cc22593b5282651ec078841f006e00e42e1844109b25b840728a010452007c3a192a903a20a3200fc67b1172207c0fd81dd003e023c0bd83bd0a8a2de2059d4ff226201b40608477016610f425e887d266200fc8a2818508b21802059d347244600dc929960d007202cc072821b03ce023a06fc07d213d03062c98ef529fe450a049c005019e01f40c5800d0f4204e422388c501be318c70b874728fe50d40f7938b01d60394049934b0606494c06080ff08ba10d4a6e84f9084644f42758c2b189656cc0e89571189d037e067807d000a003409c95fd0666111cafe827100da3bdc0f7938b1dfe037c98b413980fa385403e90c900fa44b403e914100fa033c00287a1118a09c4036800d021a45142258ef529fe51ec9c580f10a160522086c4970886087206fc657059d033e03e9134810b0304a9b407d810a01f400680cf2bfa06da067c07d00e6021400681af1b3902de24e84991b41021603c807d9c9e0034042844b000a01f48ef80b701d600cc06f8157040e033c09c8a0c81bf04343d0916b07962b1c1518b3718f22c3205bc00d010a112c002807d23be037c2258447021a1e8487791bb23c6172405b81a51d1a2144a7f947b23c2479c22086392e9506967de8157083a29e409cc8512b4e046205bc4071ab635640ab8485007e4c84a6284e109b65f9c05b902923c25f9474480190a22)) (q (ReplayFast.packedGroup 6 0x1b407b8f4500da0a6c59c865700da11e4005829b01c60dd40988e9281ef002c31a40adadf200f40058047015a36746ff815f1cc612e421381250cae398432f85c928562194435827526621f840d280f727f23db43d782291ade0aba056c047084e049424d80ad1b2a368c6c88da504de11dc32b88b7054d02b602380ad1cc504062d3810082c753a417484df1d1904065d58aa90c1e05fc0c480ce815b126c23b822e807b002c0238427007a61e404bc0a9018900f60058047000200f404b806d165e3b7c2138077018a01b40058f4519423a4c0c281192fc1025e0b1803d008e162c00584270002171406283eb02ae075c0b68e611b3a00040ab83eb008e126c016865f10d621b43f087f900ba09d4aec82af012e040201ec4950016011c2138001090e112c128841f007a180c05685c504560312056c44b04a200f424a800b084e01dc03680c5194202b20b1c00b008e126cb7c816308f201b403284bd10fa1fb49988edf0002011c2138077018a01b423c800b02ce3d1432b860082cf3a647ae8cab04e206140cd416380163674023849b0d3203f423b8e6282bf109c00581298b8a0312032c4431e85011e9498065008e001441780c4801300243d0859f04c101960238065018a0004005811300da3c92089d3731c8504061f5800102ae002c2438e8d2446137c053854503b600ccb9a40a787d6055cbd193370c0645ec17340658002011c005848700e201dc0278d98808f00042438037832651da003c4872a6d000600380470002002c00280c500f64502003c0070002002c0238005018a01ec03b92931c3d001e0238001000e4a6c005802f800a031403b807b1c29001e94980470002002c00280c5000e01ec03288db0dae00dc08981010bfa00bc30a8a7f03c2059c119816a80cb011c000800b000a031403d807700ca4a6c70a4065808e00040058005018a001c03b807b092a04049498223005e1ec4341845f167e058c30a80a7022500be023800100160014062807700f6101c24d86d708ea387432b80370c2a494c089843d0bfa5df4611887d0b5e187c01740378016001424a844b007200dc0af845d0966504c20f85af03fe5cec60b8bf70852308a017d5491b91001e0238001001600140628077008e00040059293000a5f04062400180023cfc036800125263972000c047000200bc002873d0002001a017c0c5105601ec07c8efe800300042449485008e0194002802f29be04a47928205047e3c1c325978704da597ca7b42058252086a0cacf0b2be64402094c065000a0004949849b091211d4023812900da065407e865f0b3221ac3f08e67027f5e1cabc80978b8608a47b640318912528c9c5841d2f0d00be017800100ca081400283eb012e3a4a017c047000208147928489005e198cb4d823f0886231c7a4402f847204cc0488047000201941028f25080e00141f583550936122443e888310f61fb440887e110c6510433180c12d36523411f85fd08865b7c2158031005e5034173813f057e091c317864a848f204424d84751d5e51e430f94331e92196c1d6833d0e221f7209fc13f068e0e5211fd4851e8508e6102821ba5263672102c001008e081410d806d25261224a4286632d3608e473e8125118d08e6036849b08ea5a5c07e421b80da21ec431865f032b4a4c318412980da04a204bc05f2c121224331969b012d04a69498e4281ff1f6caa385210435030e09485ac812f16b42b78575117d019602380c500ee011c00080c500e200fe94d8d9c8003000402380c3018a001439e800780da4a4c732400180023d1403692931cc500069498097008e030c062800500ca001c01f8d9d1e863c1c221874d2c2e09cc0008bf5032900fe14d9417089661946ce83752c2e008c07f40079b323c0c01f874d2c2e09cc09b80070042065418c8e8f116a3ca4ac282931d55019602380c3018a0014c3c80470186031400280971e4a5be46ce8edf080e195c23a80651e86038c099874e846f12543804097a526081403680470186031400280972df208dc121878321f6170c11c85991cce39841fb870f285508e632b849b08ea03f425e8e2b10fa1d349988678846f00b46ff8e611c4a5b7c9918640845f03f47304097840a011c06180c5005a01b40208475045e08dc25d80971ba614344388e60812f162c00283eb012e087211bc4070082195c24d847501fa049412488d90a1a39ccc2d8dd8845f001424a822b98ea1c02102d29300da011c72140c3a52602a603b85c4808f02a42238139000a5be424a9439271650d41828303008e52bc914963f084502a622380a928fe087ca6e82050185087e2239462815357f462d84470956087c21a84fd058251fcb7c94dd268a59840548422844357f494982c0843f111c255843509f24d9409c848b246a40c42dc86f709921b4210ece5d0b1a397a10dc66309121a4489e8186838b0714906420f9b76133c72e420d82ae1dc4bd193670c06388a094c1290ece20c4359420b8b3e12f2103c885273e56fc15741ef887a554a0f3c26f30a5078e3a483a883a3195c23984050a1a0a4c45a888f2f9a19e20e4c49d093206e20e3c747071a115c33c41bb89d22fba0dbd3eb03ba49920d9c473303253f410641af827a55f2057c0af1c8d06b60ab9712835709cc0d640bb8bae02ec9f0933d09c5069613782a68317) (q (ReplayFast.packedGroup 6 0x4dea017c027010e00049b994ff00c60194717802f009a5fb2032c06300024dcc3df80651c65021e9b98e6080cb4dccbf68e6480c7000400282510b4e4dcc1378e2507d64d9c0ab82af17ca09e492495af26de06b2013d3731bfd001e06294ff000211dc00380273032018c7004027800a4dcc63a8702800f000430c8403018a53fc0028477004e001c2e480632c9e021c03283af2c4a2e8c165916c810f3ec47ed8e951d063eea031ce351cde367c7418e44800f0004871910d0e0a43b40038f92804f000430c80c529fe4dcc01389db00c5019630c80010899018e000861908061134b128bfa804f00046fc8e091b2237ec6d78007805222bca4c865e8003001c0028221000e0014062807b000251ec01380071de9009e0388007000a0884062401187d658240739602800f001c14d80010036029c59640078002001c05084950022111c256939d26ca51fca1a80cb049a48f2008c02710920004c338007800e02b400080110c0a111c0138479008a002c9be8bbd014e3c2c0ca81370e9a1fcc3f888bd24de018a003c0a7015a0044003802708f2002c000937d00ca01dc760874d30ee3af42e48be310690196000801b002212b49b2860b0c0a4df4a1b846104fe19a40568007088e04e40138045092a50e49c5947f286a0ebc1ef8065012e021a003c0010c0a111c00d924d000d02b605380110002006c302937d000e1d12008c011004e002c00080ad014e3cac19c8848815b009c008800126fa05ec05684790016029c7818edb026e1d342e48612802302b40138077018a000419c802700da11e4005937d30ee00447859101032a04dc3a680230fe249bc18e8f550d7e3d842cc935508b20a22008c443004e002c036800126fa61dc14d8375001604dc3a68011010a3d042cc86bf1e9102b601388490536000419c80a71672029c0008339092a002c9be80c1019e3c9c65281a9088602b4a1c83032cee4b6c5fd40cf818200049be80a706721254005801b090e488ca3381730d8650e4b3b8f25015b110c05640c1814e002c792843d000209fc0138479015a510c019874504fe510c11486bf07ee002c9be9877067222a42d591c107c20764087814102da04440ee80c1004617240fd92432d2503063658ee328463a8a056c745001600049be8669115241d47498497004e11e405684bd10fa1fb40d580a2815b002cc3b8479148206ac3f988bd0c96172433d87491e91029e0368027a52600f401383eb2e36000204cc27f0cd212c49d2809881430d04942409989620fac334827f27d64a141578019280207941a092330d6249240c180d30ae20762013d293004e00f600585ce804f000400d803d195a0ce45458e63092a00f4a1a8cad0002006c19c84470cd604e4a3f8337249250340729277095a4d94305943708c2025c013806507be2a2c9c5966f1cba021e051874d010d025ea07834d2471021e0b48837149a28f41b58a2880cb4ac43bc86bf043d00f69498e43252600049be803c808f0fdc3c585a90e6900f6000801b0672049401e8e63004e0874000801b05fa125c19c829b06ea37fc1378e5d06ea39846ff874d0aa500f600086bf0672009c14d803d1cba0dd47308dff0132399a01ec0010036398a013c02726fa0002013c0010036009c3028006804f009c591800b02520004c338027adf2009c06284870016013c2e24027822622a40b19373024a0a6c000801b092e398c1ba8e611b7637fc23b826f0b920b2c0c88e5f007a12f4013887d1cce4cc4c2e403da6e637fc14d8375115236ec16580010036398c73085c902c6121c2c585931cce2ec45d283e1083a09fc05f95890a9e033ca9740278b562eb2000c0970002009c07c40018002009c9b982190e7900be796806d1c95009e01e929b008e00bc01e80c1000200f43378301004e002c023842700fe0314038806480ff1dc4005974f07d6055c2a1839f01e601fc18682fb060e1adc0d0960905cd01fe3b883eb0a86055c1cf80f30016121c427817d09be029a013c00b008e109c01380c500e200f4032d29b01c5009e013800111520a6c01e9485008e198c03285fd16710196000800b007a4a6c6ce8047290a0194446829b084e121c1ba864b1d260b2c1368131162e2c7450a86392905009e0138047084e00f4a428001253601b4092802d1152223414d866f0602126c208874106ea18ec6dd8dff1cce17f432f80fd059621ac22988c909421a7413a805b0f02040472f4027808e01b401e929b290a009c432865f1cc1009e01e866f060200043a086630b16011c016806d008222a494d829b080e109c1ba8dbb1bfe399c16580270b26397c289807f1cbe144c4548dbb05360dd43ff84871ba6021c04080a1002e13340ee811680ff0504b2b807f02fe06c4b8b91d7257e160a004c005001100f601e80978002011c9d1802f884e00ba01ec047084e0004005803d02b602b412193ff012d038e03b8d9c815b000401e9347087a1384a12804702b64ed40058407084e121c05680e727fe22a4a6283eb26ce3a249598637096e08042c582dd0be216ecae585490a124aa47a4804100da092473f40ad884e031403b815e807b0004243804f008e000401e80ad282a038c213807701ee0312071c0e302cf002c6ce40f7848611aa071ce63084e28d40928e61285609d412183a0815b00f4b7c80ad0016) (ReplayFast.packedGroup 6 0x43aa03ed81901a601f4449885b29723e4203ec29b2c9e0dd4128804b2af2043c1129106800f068c00e8ff9000d00760008403010a61b401e800b004e007407c81130096046c092812900fa024403880cc80fb45c47e68051099e01f481c41298b36002c222807101460144bf48eaf2de23a4a092c04b024a05640514125800213a465a95571332217c42b885b117a21fc850840508ee11140e38a31214e1afc8524113b0da044c67d811b221e12ec22281bd2071046e828811780e2192a089c00b0096043c089826f00d632d4267811580e23a4a089d86d220211140688f90820304bc7bb40f981624272079d86d000213a404c826f16a232d4058c0710e890266382807120a50076042803d004e593c04c80a300026064274964f080661b4025804f027a117423080f32f3a503401a82e1016216a40e78779173e0072079d86d000219c42268bef221e034e2678f90813300f4b2781a3010a009c003916d281a593c04c82e109565e74000840330da012c027813d08c200d405885a9039e1de45cf8b1b166a0dbc5b840b1847a12acbce829b058a02ac01992490fc6036a055c4ab2f3a0a6c162960303b216041ef84fd246500d6230940d006a03940e681cb037e0abc65385811a4a067204cc4ab2f3a0a6c16280d2800f0a6c0034085807a021404c970d000202f407980c4814b090c14d82c50016065c0b283bf01560ae415983b5284e029428380b103be239a04cc0f7009e1174025824305360b14000964f30324934226979d284e07340e581bf0132527c15783c3194d02f6b279819222102ce060844c810b00f405e80f901ee0004b27915b0e9a040400090e104de495421e80b3010a3ebc09195852039040612880010b3255e48d140f9817a3fe4005829b004e000478b8071000d03c6c0c80f081c71d34000933121c20514137867a817b00f405e80e301ef000483d80f380e207ca078c43d008f0ebc02340e38002100c14d82c501c612acbce80d3281a593c17080478002456c87081451f5e09bc02340e3ac9e0004201800b089a60641d780e301e258948ce40f181e6000423b84bd10fa4cc407b8fb51f4a03c47c640f78002456c05990e081e7000424b849d1e21038e00084bb22b643840a28faf05962e8a05ec001080600f414d82c50016009c6a48f17155a01c483e964f281a02f4069c0e7029a580c3e540bd8002438c8ae826f1f620b84023c2cb163500f601e80bd05360b1407184ab2f3a011c1288449086e1824c448824808f02f407184ab2f3a011ca13809384860facc3198890a59011e031985f004e000405e80e309565e7406784e9041e034c202800b08ee381420180f31332217c42b885d10b622f4937887f146239940238719097a115424e80930a65038e05e8063004e61cc07140f3a4d6588c6d740e3809a0004226938b30f23814201820f0375034e0138e5c817b00f4013806301a6038c302985f01e600049be86bf0ef2584405e40f39c4e4df435f8e0103c639c2071c0e301a612c403180270002124c14d82c526fa19a413f86bf09e24e943bc961101e6094493c82ad04764ff415b860726ee15e42be83f100321c52079c04d00021134702840317f9038e06981a305364df400340d380c6009c07180c105363974069843d30be0dd4c328e651bfe1d346dd86570b9a046a071c063009a021c069ce650146035c6ff40cf85360b1400840ad88ee082a013d3a3004e02b4067809b05bd033e0008de100020b0403d83348197057477240ada74602b2060c0012e1a509c750803a815b009c01e402f80023a82013c027005e0014a9484ab2f3a0a6c16293eb00320794a0692490c920c3a013c005005e12acbce829b058a169c013844904a210dc304882507be06249c083c3055d009e002802704865cd4002802f004e509c255979d0e0600ea04cc1df2d6e54acb214027a6e63984017800505360b14013409784860a6c16281c3285100be00285a726e600bc121809707d64d9c0ab954f01d6075c121829b058a0784c2c8c750b41025e002802f010f5c0c88840658486000487d818b0d8e16eca47403b848643eca959386805f001414d81a30a4a001a013c00509565e742d3802707d64d9c0ab80e503ae0624c134027804e4dcc002847700c61114bf5885f117a028c137983d1cc9001e0628005058a001c0178065010e29f400284b10075021ea7f80011c6a367c72287bf03aa5bcc38c858b02a6215a032c0c5000a38040328a7d2201019600284b10c3200eeb27804f0096118c48b402fa6e600bc013803b14fa0012031c0011c6500ee00080051c72296c04c86bf089e2ef408a8e7c805f000400286190806009c0178099004e172430c8001000a144c25885a726da1c0c9b994ff089e00ec0158e41115e601c42f88570e861d2441188630ea236a46e281fd1c9a0774216827f26ee13cc9fb857f2bfe1e441a9403b8002001430c9373089e009c2e485130962169c9b687031c5e36d4221803a805f000430c9373000a09bc04c844e800f03141628007005e018cb2790fd00ca021c04b80a7800a0944b2780a7300e5fb48be87492af24882053c43f238d025e0009198810f09bc8b640658002469c90e917923a6035a031c001000a38d47358e451c02075412895790e3100be00285130b4e00bc073870302a24d9c360936d2382)))) (q (q (ReplayFast.packedGroup 6 0x593c8c18657008211dc00090e12332028cb71808c808f00048cd400d80c6337c42a806319be3674038800c805f182413c8226801b379c003802700c6337c72f802f043a00346ce970d009a10140208e5d0a1609249be8e64801b001c013821d04a23974b9a8063004e37fc128829b000e337c05b8375018e36ec0068064805f001c72f802704a25cd463a802f00c6337c6ce8027000e018c66f80b7008e38940ab83eb1ff237fc02680651c8649ac2c5859310ae075c73387f702da621468b4065809a02d46ff4047804e018c6ff826f008e39943028e4303aa164c3408e66808f5fb47fc804c805f44440a8857b2851009e003802719be00bc0238115000e009c0178085008f337c0238065013a02cc02580c1019a013c247809900e202fa060c099009e123c05980bf0b2a030402880710da605c475a40c1809e123c92681ef22f102fe06880ea81670264027848f00020d54926843d01660dec06040b3842602ca04ec065008e337cc36809d2746032c07180eb017e5fa40388f0a817f02fc075d0732fd23e1a071c0d10b2a038c28588dc81c701c436940d1a15641cc766858d141201447f640cb808e01949d180cb00e2044c36940cb822642aa060cf87017f01c474c40b382921b4a04ec065008e337c04cd0b300e23d52032c04719be0004032804f091e0264059809d2fd20dea04ec04f091e02747c180711d2902ce24c844508ee00a445788c12e110266027848f013245bcbf4809d017d0266027848f00020d5404c837b016502662e3844501a202fa032c04719be019404c80c12746034c24c84450196163405a8f7700e23a1a060c44508ee00a4457885b10fe5f3c55193a32139026603284990002100c222804701824e8c0758cfb118202d404c810d01c503ae24c84450196163407180b50201032e24c84451f263e0c2ca80b4818311140488213274603ca032c445008e0a6c66f847700ca45bc59180512fd202fc02580b32972133c087802910ae2174923880324de0304065844511c6115405a40cb8b36040c7f64065888a011c14d8cdf00ca02cc0ad80bf0e9a0ea4060c14700e2415205fcf4b00e242a2059ce9700e23e12032d3a3017d011eb27804701660194b27937330da03048bc850b0b1a032cc0c8faa819753b434240c1b0324dcc06040c784de133c09a806a81833f34880802b30da11dc060920305a6106a060c4cf240502ceb2780b300cb53f40f0806481676064023964f26e60a6c06080b306e9030622284991f96163405a8f908167171c222849908ee084c87e826f01ae02d416581b70dcd011e905964f0002011c059924c817f171c222847701a2442413780d7059606dc90b40478b8e1114b27916f26e660640238f95221e3f52023c0d1240100be0138cdf017e009c66f82c510aa009c66f8007016e11dcc2f80c1043a12f443e8e61004e2164c2f8047048611dc2e38415041e5f6401740c1804e617c0608cdf000e02dc23b80c7033e12f443e88590642011c121802719be0004457802904ee032c75040c79b4201c46f540c1808e090c9ff802730be337c00380b708ee39842e380c1043a083cbef40c18182009cc2f80470486337c00380b708ee171c063839301d612f443e8859083200a46dd40eb82ae090c1c983eb0f8e00042c5859326ce075c63a8e6701d6281431b8b3b3095031e2e3824319be001c05b8477018e12f443e8859083200a49ff8dba818f090c2c98d9d1c4a399c9ff8dbb02ea374c0a0803b2381011e0138cdf008e02fe14d8854816b11dcbea4047804e337c00380b708ee617c023821d017d011e0608027058a337c42a802719be001c05b985f008e17140634047b0be11dc05a80bf0b16164c0518e6702ae0fac02340c788ee067cbea8dda816b617c23b80b5017f12f443e885924d637fa05ac35530be162c2c98c751bfe399c06b83a907ee39943a180b507c209fc05f81412cae48cc15b40c1800e397a023c6370ed2031c9b3403d8536001441e4027807a0a6c013403d800e00f403193a308ee00040238005052e448c82e82170392448425e8071110621ec77788c910e648ac0b6865109e6042c0b0404781ee4e8cb2780c1008d038e3a68198808f593c00084032336466405180e310fa03c4551403d8002018c01e81f3105600f4000844d2c9e606492680010806011a042c09b01f1009e03d8026800f001c042809b01f2045603d864d01f300141d140b1800a4182042c007010902960289002810b009c03d803d8002447a013c001000a41ea003c027007a001c027846108ba012c01a808500fb01f41ea80a2813b493421e804b021e002c04e81150b3611dca5c88d310b6115443f84bc813b4934a1380d5087a012c0878cb5014a3e0401494b910ba200c04e808101f23fb2052c35500750216bf48cfb014901f61aa9110806b013c22e804b048653f4c0c9427006a07349b7401d80165bc409580710e9a03e47514007807a00747fc80850016009c0008007018a02c436b811700fa01c43f2407d962a01f4069d7e9014501f658a926b00e22174937800b01a601f407cc0510145034e7fd8e9280fb49ac42d887f1ff20944005829b20023aac24b80ad31223aea003c03d003a0214b278007014601f47fc94fd221e1d34128829b058a000421e8afd0c9e29ec09181d1239d01f67fc807d087e) (q (ReplayFast.packedGroup 6 0x3d22012c00700163b1c001929b000e002c08f8473005e090cabc8d9d1e920094019974f0ee23d041fa8c8c8067021c017c0032536001c000800b023e2dac239802f0c963284bf5886110b61fd443f977d0b1608347838bb71b6e1cc4749402f80064a6c00381668057002c004c00700023c52003c06d00064a6c01a807100da0154001929b10aa0024001929b0056001c6f3800325365c04c2f82430a4a55e49ff87190302037a015c05500064a6c42a8003253600ac0178e5d007a379c0018009253600ccb86801b284e617c23997032c1603947338e5f0b262d0c43d88731ffa4af413d803b04f2038462b40338012509c1219891081a0ae2017c00900064a6c03980011bc231ac7079703284e024c01d800880570024001929b00aa000442a82432e025e02004c07100da002200fc1e5005d003e00180050cde0c04a45400d88e611140194009801a0214007800900060004002929b0536001c00f844930e64fbcc328dff09d2083cb378ba706ea0b2c6dd401f893a000c000929b001e001c10e80c930be12f443e88593132010a007c00300024a6c246800f042900260018001000a4a6c00480c9003e37fc10e8251093a018c026802b097a21f442c841727fe083a00fc00100064a6c00480c90036007c71e8e091cde39d473d81f70067629c551401f8002000c94d8009019201947208033003e392472297eb266a02ba00fc02b080a0004001929b01921274020802d292e39cc73588d90b1a142c551801f10fa21ec6e0885910c621cc20b842f099a1a5ca51856d02ee3762019c001019212748808dfb1c0200cc70140658002032424e8e2f1c6a38dc71c80338b1a03f2004c0010006006c02a84b70012003c001848d253619bc180866d03e2320a004c0330006006c94d80088067000c00d8055096e000494d866f060231ac7178e370cda000400180052536006c71e848d1c721d5cb35886b10d21f8444f8471027e146471f8dcd0b263ff2006c00d00660194042cde700cf4a6c00140658956112421b86092f3a000c3378301000a0944023d719104900ce006800300664a6c6f3403389565e7424e80030002001494d803d0192001cc2f803307d6033c1078dff0056105c42d887f097a162c38c86b30ece1ba4c484033893a000c0008005253600f4003985f019212acbce866f0602010c01980e727fe580c2a8923307be07642c584bd10fa2164c4c40338056000400180052536032424e84e9041e105c42d887f097a162c38c83f717e255e401980ed0155010e001929b1bfd00f6a438002801b003406240358006006c732400d801a000c94d8c7500060014128866f06025d32006c0032536006c003800988e637fc7218e611d063992003c00300024a6c7194003800e002466f80670006001c0388b2c8007001c001806d1659000e0038003008e593c85140038086003400380472146493421e800722e66064a7e804f091e012c087800908e6001c05c8035038a00f403286d51eea000c7ef4065823a22b428586ae808f001c731400d801a010e003800520d100360048473000e00f48518b2d1cc6440c24e802b001a010c25e801f10fa3f3c42c833130a2484a021c009000e0004222871b1ff2484a00fc47330190036292800908e6001c2c581c5003e12ec90a83f7035e40ec352800d1f9d00f600390a3302e398a006c0e71ffd0026000919f000f001c03b8007001a009c66f80091d8d009e02c8004801b003403c8006803b00140d3400d800e01dc004800d000241740058ec2801b000400481f3000900260368007804e010cb86803d008e001c00e802700860034032804f08c64f04125938700960e1c0044043803a00140138047008601ec06280d91d8d010e0568047000e0074002800d004e000414b81b902aa01940008eef2242058400080d92236101c2858657010a023412480430149023600080d9020d021688b80fb0575019600280c501b23afa023c01d00e201cc058401d801a00741ea800107a500760238007001600340138ff900ca021404e80c50b2a023459197e90096043c00e8edb1e4e3a3c2e68202803b5fa45918595087e07540058705003a3a1a046c007004e003402380651ff2002c042809d018a165412880ad011a02640598f033046029a059c59504a2002c21f80a72f3e3c3a053cb15014d0266bcf8752811b002c32b80991e063b6c0468f268133002c21f8099031e028a056d3a3001902767fc800b1e4a3fe400598232c9e4dcc128809d014e5e7c0d940a7af3e1caa04ec00b013216340ea864a81333b8406b8f08811b09bc15d4085800207ca032c00b1ff20bfc12880011e321c4c79496f3087e216c43f8065018a02b47ad989122de035c04240658016000478c825100ca0216bcf8f58808f009c00680471ff202f44154047800e00340138ff9008e02144158ff926e6593c04690eb0132028c7fc8251018e4ffc7dc40999ff20944bcf91d4811b593c9b98251053610fc04683752f3e443c903408d84a25e7c8824085808e3fe4042882b0cae10140208ff9053611dc9b9964f011a0264a96916521d622d40f34099ac9e4dcc34a8ff922ce43b413780a6811b195c2028041087e236487e80d706e902160238ff9105601967fc964f22de472406b90fe808f011c12880012f3e4682023cff9008e20ac7fc800126e6) (ReplayFast.packedGroup 6 0x3c0998027007601ec012800d006a230c019840703ea187c285806d0112018a013c067046d0096033848505360b1434a8021012200ec03d800d006a00cc34f82750f8d008e1fb829b058a121c0ab85ab238218dc030850f0ed2075c56996850a2e566c3e9401d8cae1a543d0823100e20fac00e8023059e003c0ab80250a8a4c7c0eb8c510481008e1388022804b08c40388067090a121c059815700664cdc13880632a0e0614036401d846201c432b801d0e861d1c007848701663a34b8580330b860464a18401d846201c4033829b058a1c04118807107d6019c242829b058a1a540108091007601ec01a801d090e003c099800d004750a4019401d8cae107c212843d0b8659ac9918678800f0194003803e800300140488059004608a4128824300ca00ec019801d00e232140118251007608a41218033003a01c42e5806700b2019414d82c5082210140108091001e0004099943f2636215c42e88612ae6491c4018057246601b40bc8a808047104420280210122008c0198025001e00040999579007a00e421e93e310425e24a5c88f100c6215c42e886100e2616c923880300ae01b2012c02300660164032803908fe104421e93e32fd6186442b8861089a491c3fa8bb700e2521c0a5806329ce01b2011c05900ca104404897af0046493422681e12c16509c246829b058a5adc10494e30bd21764295877102ae049a011c039001e104404880012f5e008421e844d29722174a13880300e5007623f85cb04da0fb2009c023001b09c42e480850091002e012800b001a000c009809b00334a4c0264013801a4a6c001400d801a001403a800880230074003c019000a01bc05c80070cd2004c83a80190d7e00f40078747006609c427780b10022009c01d4019a9ae01ba009c06300de02e40198271004613bc03380070132002400280b104fe00ec2e48013001e004428587f310460064038808b015a00f42c5944307c208a411e923303f649240ee85d528a5006613f93eb07d60774b7b82ae802702e4019800700c6026400480b100761724002827f00de09c42778067090a19a43378487003201c445480432a0e0c4c009806d03ba1334054814126ee56242128a6d06a216ac9f64019a7d64a1405083eb01ba055c00c81e503d200f496c8ad724922aac0e982570eb90266034806f800e4a4c00140118066008c00780672882023cb49804300e20484073801100da02bcc49405380861434ac2806c804f17245f14007809a001c00ec01b00c9001e003802729ae001e00e8099000d00760378007800e0074c0c8002803b000c00680090cde001c00e815b2fd2003c038937d0d7e00cc01e85b50ef209bc082401d80c6002400d8065000e056cbf48cfb001e028c029806d014e5682003c01b009a001c00e8007012f02d40324007800e02da014c0410a1a05bc1164007800e00a40018065008600cc00785cd013d00a60038003008602ec01480011a22003c033804b021e090c14d82c505660a1c04b80390156002421e949d00c502ee0268065017602d400e40bb8172013430280650066010c001959f016e4e8c007809fa87e031c42b885d0146491c401926f2c9e0144004809f00d902e69be80b7800a0034037c06f001102d602c94d68127024ca6284e1284a05440be80ba816761e4002406b800201aa058c339000902260bf829b058a0222057c5ad01ce04eca2a829b058a503ca2340ad811e49c414440ab849612c402782b905661184231828329022cac197878b30e228141eb40a98a3211b2053c88f250a491c4594085a48a0632041c1e1237a5ef4041808480ef090c0f097d9046601da039c0d500e502166ba808480d709bc03540a583ca540a04fc4cf05b10276b81800481330a6c00240898a3e0224b8340938bce13940c3405f829e0fac00880c300bd023e24195f2811b151c08881d280bb1fdc923805d03f203d2043c44b30c9015e020808100ae51e2042c66329a6540ca27405780ae07b203dc037088e117423094390212036a03cc485035501de0f097bd00ee09ec9ed407783c2081a039c09f23790006000812c80a700040294071800245aa036c0012051019e0008d5a80cb00048f2406380024782026c0012315011e0008fc0808700047de403f8002479a01ec00123d100ee00091e2806b00048dd4033800243ba017c00121e500ae0008f8e804b0004798401f800e003e00091de801b000489a40098002423a003d3a30007393c000c00f00ee003c000800b000a0c42000c00f00ee0024007800100f20032000c0250002001c128801f1d8e00041288003089204e43378301008d00960008619018a00142e880072f69003e001929b004a01ec007800b1c290096007800b000a000406c80c4801f001c01f8002801b001c0028ebe80030004006800f001601dc0028003003601e4835400f800e0004001800d0cde023c00280070002000c00d873c801b0034000800f00f6002c002800300364a6c6f8400f801a002c000800300360842006c001000e000c00d929b1b4d00060008079000201ec000829b000a0212000c00100ce01dc70a80032536002c05480018162001c005802b004a3b1c003800b023e000412193ff2af23cfc74996071e910006001929b000e0004005811f16d611cc24d864b19423cfc00697eb267e216c43f838d001e))) (q (ReplayFast.packedGroup 4 0x21d46b4942f08621a7421e856528720624031400f800e1a540008043001a0134a6b801100ce0a6c16280770066025401a8087007617f401684a90126017c331800f014600c4052808f026e01b430a87eb0a1a218c02e942f00b610f4585827b28710046033829b058a01dc019801104da0194038809300bd00461388273006601c412197d8801b0034003800100aa010c0088007012e005c01a803b00ce00040218695000e0154041803329ae198c05280ef08fe104414d82c501ce4e2c21e97eb10c21fd440a8071019e0facc49805f029e55ccbc580e9036a08d4046401780760004021802d00d228b4004809d0065004630c85d1087a6194a6b400d8822001c000804300ce01b4a6b829b058a1df4a0793fe800f011402a8854800b004401f4001a9ae001c00d803f000e0004026800d000a17fc0194005800a003400d81c1006a00b420394850076019c14d82c50042024402081eb00fe003c33180ff2ae601b4a1c8081087a59ac432881107fa005a006d4850076001400d81c1006a17f4048807129be00cc44682cb04da198c58e80a50c29001e0008007000a0194026801d007a003403880790fd6218c32b86950042585ca8f800f0b86121c9118037282610f401a966b007500360338657090a0a6c16284a90d2a008404880410046) (q (ReplayFast.packedGroup 3 0x17bc122820925d60ae2004c0090022003c00284a925364a4c03284810cae004c014806c80271014026400f801e010a008c05100e20024097800f2526004405b852500fa01340358032801b031c006802e80234a6c032400d8a1611ec20286570019003e05b80d3001e04bc004400f801e0022003c4052ab2001a007c04b02864a6c032806d02de001425484810cae1d3400a88b506aa4a4c1bd86570066001c026400daa860af2003c26f2a4d000600280070002010c006804d29ae025401a8087007617f401680e700ce12a434a829b058a010403b80330022003c03284850cae004c2e4810f031a15ec0e988b510c6) (ReplayFast.packedGroup 2 0x580030002007a001c00100064a6c0328009000a593c03840058032003c00286570902002425480410e9a003401980c700a6001a006c019001e001432b80090952010400698190e9a1204023802b0a16001a007c0b700124a4cb27981929fa013c231866f03c2523c35c86c7148e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38081 : (runProg 6 (evenMask 217) (s38081,get4 s38081 0) p38081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h66 h67 h68 h85 h86 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,Z7332,(R u1 Z3 1)⟩,⟨Z911,Z5074,(R (R Z7818 u44 44) u108 108),Z911⟩,⟨Z1657,(R (R Z5783 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2618,Z6953,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z411 1),Z3692,Z7449,(R u1 Z411 1)⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨(R u37 Z1913 37),Z6098,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2778,Z7036,Z2778,Z2778⟩⟩,⟨⟨Z656,Z4060,(R (R Z7548 u44 44) u108 108),Z656⟩,⟨(R u91 Z1385 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2219 u108 108),Z6356,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7118,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z755,Z4528,(R Z7733 u104 104),Z755⟩,⟨Z1527,(R Z5508 u86 86),Z1527,Z1527⟩,⟨Z2430,Z6664,Z2430,Z2430⟩,⟨Z3219,(R (R Z7195 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7357,(R u1 Z40 1)⟩,⟨(R u91 Z973 91),(R Z5096 u86 86),Z7842,(R u91 Z973 91)⟩,⟨(R Z1761 u66 66),Z5841,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2655,Z6982,Z2655,Z2655⟩⟩,⟨⟨Z484,Z3756,(R (R Z7470 u44 44) u108 108),Z484⟩,⟨Z1206,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1206,Z1206⟩,⟨(R u37 Z1970 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2830 u56 56),Z7053,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z680,Z4160,Z7646,Z680⟩,⟨(R u27 Z1403 27),(R Z5440 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z6462 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,Z7136,Z3100,Z3100⟩⟩,⟨⟨Z776,Z4624,(R (R Z7752 u44 44) u108 108),Z776⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R Z2458 u44 44),Z6896,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3264,Z7232,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,Z7389,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z5128,Z1026,Z1026⟩,⟨Z1821,Z5860,Z1821,Z1821⟩,⟨Z2683,(R Z7001 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z518 27),Z3818,Z7488,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5320 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6208 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7071,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z701,Z4264,(R (R Z7667 u44 44) u108 108),Z701⟩,⟨(R u85 Z1475 85),(R Z5466 u86 86),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2362,(R Z6540 u104 104),Z2362,Z2362⟩,⟨Z3155,(R (R Z7153 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z806,(R (R Z4693 u56 56) u120 120),(R Z7773 u104 104),Z806⟩,⟨(R u91 Z1596 91),Z5675,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z6913,Z2537,Z2537⟩,⟨Z3294,(R Z7267 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z3641,(R (R Z7427 u44 44) u108 108),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1106,Z5163,Z1106,Z1106⟩,⟨(R u101 Z1891 101),Z6054,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),(R (R Z7018 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z592,Z3866,(R (R Z7524 u44 44) u108 108),Z592⟩,⟨Z1354,Z5360,Z1354,Z1354⟩,⟨Z2161,Z6314,Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z7089,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,Z4428,Z7695,Z718⟩,⟨Z1506,(R Z5489 u86 86),Z1506,Z1506⟩,⟨Z2389,(R Z6612 u104 104),Z2389,Z2389⟩,⟨Z3196,Z7169,Z3196,Z3196⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4960 u86 86),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1641,Z5737,Z1641,Z1641⟩,⟨Z2580,Z6936,Z2580,Z2580⟩,⟨Z3326,Z7286,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R (R Z7336 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R (R Z930 u66 66) u86 86),Z5082,(R (R Z7822 u44 44) u108 108),(R (R Z930 u66 66) u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5798 u56 56) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2630,Z6957,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z443 65),Z3715,Z7455,(R u65 Z443 65)⟩,⟨Z1184,Z5190,Z1184,Z1184⟩,⟨(R u101 Z1937 101),Z6105,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2800 u120 120),Z7041,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4088,Z7552,(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5425 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6368,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7122,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z760,Z4548,Z7740,Z760⟩,⟨Z1533,Z5557,Z1533,Z1533⟩,⟨Z2434,Z6706,Z2434,Z2434⟩,⟨Z3241,Z7199,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3514,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z989,(R Z5100 u86 86),Z989,Z989⟩,⟨Z1773,(R (R Z5847 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2662,Z6987,Z2662,Z2662⟩⟩,⟨⟨Z489,Z3775,Z7474,Z489⟩,⟨(R u8 Z1215 8),Z5240,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1974 37),Z6154,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),Z7058,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z684,(R (R Z4176 u56 56) u120 120),Z7650,Z684⟩,⟨(R u91 Z1423 91),(R Z5445 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3105,Z7140,Z3105,Z3105⟩⟩,⟨⟨Z783,Z4652,Z7756,Z783⟩,⟨(R u27 Z1560 27),Z5623,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2471,Z6900,Z2471,Z2471⟩,⟨Z3270,Z7242,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z272,Z3596,Z7400,Z272⟩,⟨Z1030,Z5135,Z1030,Z1030⟩,⟨(R u68 Z1854 68),(R (R Z5865 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z7005,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z544 91),Z3824,(R (R Z7505 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1307,(R Z5324 u86 86),Z1307,Z1307⟩,⟨(R u121 Z2109 121),Z6224,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),Z7076,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,(R (R Z4300 u56 56) u120 120),(R (R Z7671 u44 44) u108 108),Z705⟩,⟨(R u85 Z1482 85),(R Z5470 u86 86),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2369,Z6548,Z2369,Z2369⟩,⟨Z3173,(R (R Z7157 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z813,Z4708,(R (R Z7777 u44 44) u108 108),Z813⟩,⟨Z1620,Z5691,Z1620,Z1620⟩,⟨Z2554,Z6920,Z2554,Z2554⟩,⟨Z3303,(R Z7271 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3647,Z7431,(R u8 Z355 8)⟩,⟨Z1110,Z5171,Z1110,Z1110⟩,⟨(R u101 Z1896 101),Z6062,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7022,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u68 Z605 68),Z3875,(R Z7531 u104 104),(R u68 Z605 68)⟩,⟨Z1358,(R (R Z5386 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2165 u108 108),(R (R Z6324 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2973 121),Z7093,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z722,Z4448,Z7701,Z722⟩,⟨Z1510,(R Z5493 u86 86),Z1510,Z1510⟩,⟨Z2403,(R Z6620 u104 104),Z2403,Z2403⟩,⟨Z3200,Z7177,Z3200,Z3200⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z5038 u56 56) u120 120),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1645,(R (R Z5747 u56 56) u120 120),Z1645,Z1645⟩,⟨Z2585,Z6940,Z2585,Z2585⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,Z7343,(R u1 Z13 1)⟩,⟨(R (R Z935 u66 66) u86 86),Z5086,(R (R Z7826 u44 44) u108 108),(R (R Z935 u66 66) u86 86)⟩,⟨Z1712,(R (R Z5811 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2642,Z6973,Z2642,Z2642⟩⟩,⟨⟨Z459,Z3743,(R Z7462 u104 104),Z459⟩,⟨(R u85 Z1189 85),Z5199,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1941 101),Z6122,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2804 u86 86),(R Z7045 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z672,Z4116,Z7561,Z672⟩,⟨(R u27 Z1395 27),(R Z5429 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z6388,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3070,Z7128,Z3070,Z3070⟩⟩,⟨⟨Z765,Z4584,(R Z7744 u104 104),Z765⟩,⟨Z1542,(R (R Z5582 u56 56) u120 120),Z1542,Z1542⟩,⟨Z2439,Z6887,Z2439,Z2439⟩,⟨Z3251,(R (R Z7208 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z7374 u104 104),(R u1 Z104 1)⟩,⟨(R Z1013 u4 4),(R (R Z5111 u56 56) u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1791,Z5851,Z1791,Z1791⟩,⟨(R Z2670 u56 56),(R Z6993 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z498,Z3795,Z7478,Z498⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5273 u56 56) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u101 Z1998 101),Z6168,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z7062,Z2858,Z2858⟩⟩,⟨⟨Z688,Z4192,Z7655,Z688⟩,⟨(R u91 Z1427 91),(R Z5452 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z6484,Z2348,Z2348⟩,⟨(R u121 Z3132 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4664,Z7761,(R u8 Z788 8)⟩,⟨(R u27 Z1572 27),(R (R Z5639 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2485 u104 104),Z6905,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,Z7251,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3616,(R (R Z7404 u44 44) u108 108),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u68 Z1034 68),Z5150,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1875 37),Z6030,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2698 u120 120),(R Z7010 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,Z7509,(R u91 Z557 91)⟩,⟨Z1331,Z5333,Z1331,Z1331⟩,⟨(R Z2138 u44 44),(R (R Z6268 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),Z7080,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z710,(R Z4344 u86 86),Z7675,Z710⟩,⟨(R u85 Z1493 85),(R Z5475 u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z6560,Z2377,Z2377⟩,⟨Z3181,Z7161,Z3181,Z3181⟩⟩,⟨⟨Z822,(R (R Z4720 u56 56) u120 120),(R (R Z7781 u44 44) u108 108),Z822⟩,⟨Z1627,Z5700,Z1627,Z1627⟩,⟨Z2568,(R Z6924 u104 104),Z2568,Z2568⟩,⟨(R Z3312 u120 120),(R (R Z7276 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3663,Z7438,(R u8 Z362 8)⟩,⟨Z1114,Z5175,Z1114,Z1114⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6073 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2758,Z7026,Z2758,Z2758⟩⟩,⟨⟨Z621,Z3880,(R Z7540 u104 104),Z621⟩,⟨(R u27 Z1377 27),(R (R Z5404 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2169 u108 108),Z6334,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2977 121),Z7109,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,Z4468,(R (R Z7714 u44 44) u108 108),Z728⟩,⟨Z1514,(R Z5497 u86 86),Z1514,Z1514⟩,⟨Z2414,(R (R Z6636 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3204,(R (R Z7181 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z896,Z5057,(R Z7808 u104 104),Z896⟩,⟨Z1649,(R (R Z5757 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2589,Z6944,Z2589,Z2589⟩,⟨Z3376,Z7303,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,Z7353,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R Z5091 u86 86),Z7836,(R u27 Z954 27)⟩,⟨Z1735,Z5821,Z1735,Z1735⟩,⟨Z2647,Z6977,Z2647,Z2647⟩⟩,⟨⟨Z478,Z3749,(R Z7466 u104 104),Z478⟩,⟨Z1199,(R Z5213 u86 86),Z1199,Z1199⟩,⟨(R u37 Z1960 37),Z6130,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,Z7049,Z2821,Z2821⟩⟩,⟨⟨Z676,Z4140,Z7640,Z676⟩,⟨(R u27 Z1399 27),(R Z5436 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),Z6454,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3076 u44 44),Z7132,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z772,Z4597,(R (R Z7748 u44 44) u108 108),Z772⟩,⟨Z1549,Z5596,Z1549,Z1549⟩,⟨Z2449,Z6892,Z2449,Z2449⟩,⟨Z3259,Z7228,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z3572,(R (R Z7379 u44 44) u108 108),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1018 68),Z5116,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1815 u67 67),Z5855,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2676,Z6997,Z2676,Z2676⟩⟩,⟨⟨(R Z509 u66 66),Z3813,Z7482,(R Z509 u66 66)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z5296,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u8 Z2026 8),Z6196,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u121 Z2931 121),Z7066,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z695,Z4228,(R Z7662 u104 104),Z695⟩,⟨Z1446,(R Z5461 u86 86),Z1446,Z1446⟩,⟨Z2354,Z6512,Z2354,Z2354⟩,⟨(R u121 Z3142 121),(R Z7149 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z794 8),(R (R Z4679 u56 56) u120 120),Z7767,(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),(R (R Z5649 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R Z6909 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3288 u56 56),(R (R Z7258 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3633,Z7408,(R u8 Z306 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5158,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1885 37),Z6040,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),(R Z7014 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,Z7517,(R Z588 u44 44)⟩,⟨Z1350,Z5339,Z1350,Z1350⟩,⟨Z2148,Z6304,Z2148,Z2148⟩,⟨(R u57 Z2949 57),Z7085,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z714,(R Z4360 u86 86),Z7688,Z714⟩,⟨Z1502,(R Z5481 u86 86),Z1502,Z1502⟩,⟨Z2381,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2381,Z2381⟩,⟨Z3192,Z7165,Z3192,Z3192⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4917 u56 56) u120 120),Z7791,(R Z828 u72 72)⟩,⟨Z1634,Z5705,Z1634,Z1634⟩,⟨Z2574,Z6928,Z2574,Z2574⟩,⟨(R Z3316 u120 120),Z7280,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3670,(R Z7445 u104 104),(R u8 Z369 8)⟩,⟨(R u85 Z1175 85),(R (R Z5179 u56 56) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1909 37),Z6082,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2774 u56 56),Z7031,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z645,Z3886,(R Z7544 u104 104),Z645⟩,⟨(R u91 Z1381 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z6342,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z7113,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z751,Z4504,Z7719,Z751⟩,⟨Z1518,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1518,Z1518⟩,⟨Z2420,(R (R Z6644 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3208,Z7191,Z3208,Z3208⟩⟩,⟨⟨Z905,(R (R Z5069 u56 56) u120 120),(R Z7813 u104 104),Z905⟩,⟨Z1653,Z5774,Z1653,Z1653⟩,⟨Z2593,Z6949,Z2593,Z2593⟩,⟨Z3390,(R Z7312 u104 104),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7333,(R u1 Z5 1)⟩,⟨Z913,Z5076,(R (R Z7819 u44 44) u108 108),Z913⟩,⟨Z1658,(R (R Z5784 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2621,Z6954,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z434 65),Z3694,Z7450,(R u65 Z434 65)⟩,⟨Z1181,(R (R Z5187 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u37 Z1914 37),Z6100,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2779 u56 56),Z7037,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z660,Z4072,(R (R Z7549 u44 44) u108 108),Z660⟩,⟨(R u91 Z1387 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2220 u108 108),Z6362,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7119,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z757,Z4536,(R (R Z7734 u44 44) u108 108),Z757⟩,⟨Z1529,(R (R Z5538 u56 56) u120 120),Z1529,Z1529⟩,⟨Z2431,Z6670,Z2431,Z2431⟩,⟨Z3233,Z7196,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7360,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),(R Z5097 u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1762 u66 66),(R (R Z5843 u56 56) u120 120),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2656,Z6983,Z2656,Z2656⟩⟩,⟨⟨Z485,Z3760,(R (R Z7471 u44 44) u108 108),Z485⟩,⟨(R u8 Z1207 8),(R Z5219 u86 86),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1971 37),Z6146,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2831 u56 56),Z7054,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z681,Z4164,Z7647,Z681⟩,⟨(R u27 Z1404 27),(R Z5441 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R Z6464 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R Z7137 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z777,(R (R Z4636 u56 56) u120 120),(R (R Z7753 u44 44) u108 108),Z777⟩,⟨(R u27 Z1554 27),Z5611,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2461 u44 44),Z6897,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3265,Z7236,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,Z7391,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1027 68),Z5129,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1824,Z5861,Z1824,Z1824⟩,⟨Z2687,(R (R Z7002 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u27 Z522 27),Z3820,Z7501,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5321 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),Z6210,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),Z7072,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z702,Z4268,(R (R Z7668 u44 44) u108 108),Z702⟩,⟨Z1476,(R Z5467 u86 86),Z1476,Z1476⟩,⟨Z2365,(R (R Z6542 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3158,(R (R Z7154 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z807,(R (R Z4696 u56 56) u120 120),(R Z7774 u104 104),Z807⟩,⟨(R u91 Z1597 91),(R (R Z5676 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z6914,Z2541,Z2541⟩,⟨Z3297,(R Z7268 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z3642,Z7428,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z1107,Z5164,Z1107,Z1107⟩,⟨(R u101 Z1892 101),Z6056,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7019 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u68 Z593 68),Z3868,Z7525,(R u68 Z593 68)⟩,⟨Z1355,Z5361,Z1355,Z1355⟩,⟨Z2162,Z6316,Z2162,Z2162⟩,⟨(R u57 Z2954 57),Z7090,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z719,Z4436,Z7696,Z719⟩,⟨Z1507,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1507,Z1507⟩,⟨Z2392,(R Z6614 u104 104),Z2392,Z2392⟩,⟨Z3197,Z7172,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4962 u56 56) u86 86) u120 120),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u65 Z866 65)⟩,⟨Z1642,(R (R Z5739 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2581,Z6937,Z2581,Z2581⟩,⟨Z3327,Z7289,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,Z7337,(R u1 Z9 1)⟩,⟨(R (R Z932 u66 66) u86 86),Z5083,(R (R Z7823 u44 44) u108 108),(R (R Z932 u66 66) u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5800,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,Z6958,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z447 65),Z3716,Z7458,(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),Z5191,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1938 101),Z6110,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7042,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4096,Z7554,(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5426 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),(R Z6370 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7124,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z761,Z4552,(R (R (R Z7741 u44 44) u104 104) u108 108),Z761⟩,⟨Z1536,Z5567,Z1536,Z1536⟩,⟨Z2435,Z6712,Z2435,Z2435⟩,⟨Z3245,Z7200,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7371 u104 104),(R u1 Z45 1)⟩,⟨Z1002,Z5103,Z1002,Z1002⟩,⟨Z1786,(R (R Z5848 u56 56) u120 120),Z1786,Z1786⟩,⟨Z2663,Z6988,Z2663,Z2663⟩⟩,⟨⟨Z491,Z3780,Z7475,Z491⟩,⟨(R u8 Z1218 8),(R (R Z5254 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1995 101),Z6156,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),Z7059,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z685,Z4180,(R Z7652 u104 104),Z685⟩,⟨(R u91 Z1424 91),(R Z5447 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,Z6476,Z2341,Z2341⟩,⟨(R u57 Z3106 57),Z7141,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z784,(R (R Z4657 u56 56) u120 120),Z7758,Z784⟩,⟨(R u27 Z1564 27),Z5633,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2477,Z6901,Z2477,Z2477⟩,⟨Z3271,Z7244,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3603,Z7401,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u68 Z1031 68),(R (R Z5144 u56 56) u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1860 68),(R (R Z5869 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2694 u120 120),Z7007,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3830,Z7506,(R u91 Z548 91)⟩,⟨Z1324,(R Z5325 u86 86),Z1324,Z1324⟩,⟨Z2112,Z6234,Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7077,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,Z4312,(R (R Z7672 u44 44) u108 108),Z707⟩,⟨Z1483,(R Z5471 u86 86),Z1483,Z1483⟩,⟨Z2371,Z6552,Z2371,Z2371⟩,⟨Z3174,Z7158,Z3174,Z3174⟩⟩,⟨⟨Z815,(R (R Z4712 u56 56) u120 120),(R (R Z7778 u44 44) u108 108),Z815⟩,⟨Z1621,Z5693,Z1621,Z1621⟩,⟨Z2557,Z6921,Z2557,Z2557⟩,⟨Z3306,(R (R Z7272 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3649,Z7432,(R u8 Z356 8)⟩,⟨Z1111,Z5172,Z1111,Z1111⟩,⟨(R u101 Z1898 101),Z6064,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7023,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u68 Z608 68),Z3876,(R (R Z7532 u44 44) u108 108),(R u68 Z608 68)⟩,⟨(R u27 Z1364 27),Z5388,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2166 u108 108),Z6326,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),Z7094,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z723,(R (R Z4456 u56 56) u120 120),(R (R (R Z7705 u44 44) u104 104) u108 108),Z723⟩,⟨Z1511,(R Z5494 u86 86),Z1511,Z1511⟩,⟨Z2404,(R Z6624 u104 104),Z2404,Z2404⟩,⟨Z3201,Z7178,Z3201,Z3201⟩⟩,⟨⟨Z883,(R (R Z5043 u56 56) u120 120),(R Z7803 u104 104),Z883⟩,⟨Z1646,(R (R Z5748 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2586,Z6941,Z2586,Z2586⟩,⟨Z3372,(R Z7299 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,Z7347,(R u1 Z15 1)⟩,⟨Z936,(R Z5088 u86 86),(R (R Z7827 u44 44) u108 108),Z936⟩,⟨Z1726,(R (R Z5812 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2644,(R Z6974 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z471,Z3745,(R Z7463 u104 104),Z471⟩,⟨(R u85 Z1190 85),Z5205,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z1957 u104 104),Z6124,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7046 u44 44) u108 108),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z673,Z4124,Z7562,Z673⟩,⟨(R u27 Z1396 27),(R Z5431 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),Z6390,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3073 u44 44),(R Z7129 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z768,Z4588,(R Z7745 u104 104),Z768⟩,⟨Z1545,(R (R Z5583 u56 56) u120 120),Z1545,Z1545⟩,⟨Z2443,Z6889,Z2443,Z2443⟩,⟨Z3252,Z7209,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3568,(R Z7376 u104 104),(R u68 Z187 68)⟩,⟨(R Z1014 u4 4),Z5112,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨(R Z2672 u56 56),(R (R Z6994 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z501,Z3799,Z7479,Z501⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z5281 u56 56) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1999 101),Z6174,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2917 57),Z7063,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z689,Z4204,Z7656,Z689⟩,⟨(R u91 Z1428 91),(R Z5457 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2350,Z6494,Z2350,Z2350⟩,⟨(R u121 Z3136 121),(R Z7146 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z789,Z4668,Z7762,Z789⟩,⟨(R u91 Z1580 91),Z5641,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6906,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3280,Z7252,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3619,Z7405,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u68 Z1035 68),Z5151,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1876 37),Z6032,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2699 u120 120),(R Z7011 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z560 u67 67),Z3858,Z7512,(R Z560 u67 67)⟩,⟨Z1344,Z5334,Z1344,Z1344⟩,⟨(R Z2139 u44 44),Z6294,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2946,Z7081,Z2946,Z2946⟩⟩,⟨⟨Z711,(R Z4348 u86 86),Z7678,Z711⟩,⟨Z1496,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1496,Z1496⟩,⟨Z2378,Z6562,Z2378,Z2378⟩,⟨Z3186,Z7162,Z3186,Z3186⟩⟩,⟨⟨(R Z824 u72 72),Z4724,Z7783,(R Z824 u72 72)⟩,⟨Z1628,(R (R Z5702 u56 56) u120 120),Z1628,Z1628⟩,⟨Z2570,(R (R Z6925 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3313,(R (R Z7277 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3665,Z7440,(R u8 Z363 8)⟩,⟨Z1115,Z5176,Z1115,Z1115⟩,⟨(R u37 Z1906 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2760,Z7027,Z2760,Z2760⟩⟩,⟨⟨Z640,Z3881,(R Z7541 u104 104),Z640⟩,⟨(R u91 Z1378 91),Z5405,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6336,Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R Z7110 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4480,(R (R Z7715 u44 44) u108 108),Z733⟩,⟨Z1515,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1515,Z1515⟩,⟨Z2415,(R (R Z6638 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3205,Z7182,Z3205,Z3205⟩⟩,⟨⟨Z898,Z5065,(R Z7810 u104 104),Z898⟩,⟨Z1650,(R (R Z5764 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2590,Z6945,Z2590,Z2590⟩,⟨Z3378,Z7305,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,(R Z7354 u104 104),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R Z5092 u86 86),Z7837,(R u91 Z964 91)⟩,⟨Z1737,(R (R Z5828 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2649,Z6978,Z2649,Z2649⟩⟩,⟨⟨Z480,Z3750,(R Z7467 u104 104),Z480⟩,⟨Z1201,(R Z5214 u86 86),Z1201,Z1201⟩,⟨(R u37 Z1961 37),(R Z6138 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z7050,Z2824,Z2824⟩⟩,⟨⟨Z677,Z4144,Z7643,Z677⟩,⟨(R u27 Z1400 27),(R Z5437 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),Z6456,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,Z7133,Z3089,Z3089⟩⟩,⟨⟨Z773,(R (R Z4608 u56 56) u120 120),(R (R Z7749 u44 44) u108 108),Z773⟩,⟨(R Z1550 u86 86),Z5599,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2450,(R Z6893 u104 104),Z2450,Z2450⟩,⟨Z3260,Z7229,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3574,(R (R Z7380 u44 44) u108 108),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1019,(R (R Z5123 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1817 u67 67),Z5856,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2677,Z6998,Z2677,Z2677⟩⟩,⟨⟨(R Z510 u66 66),Z3814,Z7483,(R Z510 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5308 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2029 8),(R Z6202 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2932 121),Z7067,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z698,(R (R Z4240 u56 56) u120 120),(R Z7663 u104 104),Z698⟩,⟨Z1447,(R Z5462 u86 86),Z1447,Z1447⟩,⟨Z2355,Z6522,Z2355,Z2355⟩,⟨(R u121 Z3143 121),(R Z7150 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4680 u56 56) u120 120),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3289 u56 56),Z7259,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3635,Z7409,(R u8 Z308 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5159,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1888 37),Z6042,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u37 Z2714 37),(R Z7015 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3862,Z7519,(R (R Z589 u4 4) u44 44)⟩,⟨Z1351,Z5354,Z1351,Z1351⟩,⟨Z2150,Z6306,Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7086,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z715,(R Z4364 u86 86),(R (R Z7690 u44 44) u108 108),Z715⟩,⟨Z1503,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1503,Z1503⟩,⟨Z2382,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2382,Z2382⟩,⟨Z3193,Z7166,Z3193,Z3193⟩⟩,⟨⟨(R Z829 u72 72),(R Z4922 u86 86),Z7792,(R Z829 u72 72)⟩,⟨Z1635,(R (R Z5734 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2577,Z6932,Z2577,Z2577⟩,⟨Z3317,Z7281,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3689,(R (R Z7446 u44 44) u108 108),(R u8 Z373 8)⟩,⟨(R u85 Z1176 85),Z5180,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1910 37),Z6084,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2775 u56 56),Z7032,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z647,Z3888,(R Z7545 u104 104),Z647⟩,⟨(R u91 Z1382 91),Z5409,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2211,Z6344,Z2211,Z2211⟩,⟨(R u121 Z2982 121),Z7114,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z752,Z4508,Z7720,Z752⟩,⟨Z1519,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1519,Z1519⟩,⟨Z2421,(R (R Z6648 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3209,Z7192,Z3209,Z3209⟩⟩,⟨⟨Z906,Z5070,(R Z7814 u104 104),Z906⟩,⟨Z1654,(R (R Z5775 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2594,Z6950,Z2594,Z2594⟩,⟨Z3397,(R (R Z7313 u44 44) u108 108),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,Z7334,(R u1 Z6 1)⟩,⟨Z918,Z5079,(R (R Z7820 u44 44) u108 108),Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5785 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,Z6955,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7451,(R u65 Z437 65)⟩,⟨Z1182,(R (R Z5188 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u37 Z1915 37),Z6102,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2784,Z7038,Z2784,Z2784⟩⟩,⟨⟨(R Z665 u69 69),Z4076,(R (R Z7550 u44 44) u108 108),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5421 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2221 u108 108),Z6363,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7120 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z758,(R (R Z4540 u56 56) u120 120),Z7737,Z758⟩,⟨Z1530,Z5552,Z1530,Z1530⟩,⟨Z2432,Z6672,Z2432,Z2432⟩,⟨Z3234,Z7197,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7361,(R u1 Z42 1)⟩,⟨(R u91 Z980 91),(R (R (R Z5098 u56 56) u86 86) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u66 66),Z5845,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2657,(R (R Z6985 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z486,Z3762,(R (R Z7472 u44 44) u108 108),Z486⟩,⟨(R u8 Z1209 8),(R Z5220 u86 86),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1972 37),Z6148,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7056,Z2850,Z2850⟩⟩,⟨⟨Z682,Z4168,Z7648,Z682⟩,⟨(R u91 Z1421 91),(R Z5443 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6466 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R (R Z7138 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z778,Z4640,Z7754,Z778⟩,⟨(R u27 Z1558 27),(R (R Z5613 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,Z6898,Z2464,Z2464⟩,⟨Z3267,Z7238,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z247,Z3593,Z7394,Z247⟩,⟨Z1028,Z5132,Z1028,Z1028⟩,⟨Z1830,(R (R Z5863 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2688,Z7003,Z2688,Z2688⟩⟩,⟨⟨(R u27 Z531 27),Z3822,Z7502,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5322 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),Z6212,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),(R Z7074 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z703,Z4280,(R (R Z7669 u44 44) u108 108),Z703⟩,⟨Z1477,(R Z5468 u86 86),Z1477,Z1477⟩,⟨Z2367,(R (R Z6544 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3160,(R (R Z7155 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z809,Z4700,(R Z7775 u104 104),Z809⟩,⟨(R u91 Z1598 91),Z5677,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2542,Z6916,Z2542,Z2542⟩,⟨Z3300,(R Z7269 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3644,Z7429,(R (R Z350 u69 69) u72 72)⟩,⟨Z1108,Z5165,Z1108,Z1108⟩,⟨(R u101 Z1894 101),Z6058,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2738 101),(R (R Z7020 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u68 Z596 68),Z3873,Z7526,(R u68 Z596 68)⟩,⟨Z1356,(R (R Z5378 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2163,(R Z6318 u104 104),Z2163,Z2163⟩,⟨(R u57 Z2955 57),Z7091,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z720,Z4440,(R (R Z7698 u44 44) u108 108),Z720⟩,⟨Z1508,(R Z5491 u86 86),Z1508,Z1508⟩,⟨Z2394,(R Z6616 u104 104),Z2394,Z2394⟩,⟨Z3198,Z7173,Z3198,Z3198⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4963 u86 86),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,Z5741,Z1643,Z1643⟩,⟨Z2583,(R Z6938 u104 104),Z2583,Z2583⟩,⟨Z3337,Z7293,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3439,Z7338,(R u1 Z10 1)⟩,⟨(R Z933 u66 66),(R (R Z5084 u56 56) u120 120),(R (R Z7824 u44 44) u108 108),(R Z933 u66 66)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5805,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6971,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z450 65),Z3722,Z7459,(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),Z5192,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1939 101),Z6112,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7043,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4108 u56 56) u120 120),Z7555,(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),(R (R (R Z5427 u56 56) u86 86) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),(R Z6372 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7125,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z763,Z4560,(R Z7742 u104 104),Z763⟩,⟨Z1538,Z5570,Z1538,Z1538⟩,⟨Z2437,Z6884,Z2437,Z2437⟩,⟨Z3246,Z7205,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R Z7372 u104 104),(R u1 Z101 1)⟩,⟨Z1011,Z5106,Z1011,Z1011⟩,⟨Z1787,(R (R Z5849 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2667,Z6989,Z2667,Z2667⟩⟩,⟨⟨Z495,Z3784,Z7476,Z495⟩,⟨Z1232,Z5256,Z1232,Z1232⟩,⟨(R u101 Z1996 101),Z6158,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),(R Z7060 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z686,Z4184,(R (R Z7653 u44 44) u108 108),Z686⟩,⟨(R u91 Z1425 91),(R Z5448 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7143,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z785 8),(R (R Z4659 u56 56) u120 120),Z7759,(R u8 Z785 8)⟩,⟨(R u27 Z1565 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6902,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3274,(R Z7249 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3613,Z7402,(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1032 68),Z5146,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5870 u56 56) u120 120),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2695 u120 120),Z7008,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3833,Z7507,(R u91 Z550 91)⟩,⟨Z1329,Z5328,Z1329,Z1329⟩,⟨Z2117,Z6248,Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z7078,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,(R Z4320 u86 86),Z7673,Z708⟩,⟨(R u85 Z1487 85),(R Z5472 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2374,Z6556,Z2374,Z2374⟩,⟨Z3178,Z7159,Z3178,Z3178⟩⟩,⟨⟨Z816,(R (R Z4716 u56 56) u120 120),(R (R Z7779 u44 44) u108 108),Z816⟩,⟨Z1622,(R (R Z5694 u56 56) u120 120),Z1622,Z1622⟩,⟨Z2560,Z6922,Z2560,Z2560⟩,⟨Z3309,(R (R Z7274 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3651,Z7435,(R u8 Z357 8)⟩,⟨Z1112,Z5173,Z1112,Z1112⟩,⟨(R u101 Z1899 101),(R Z6070 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7024,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3878,Z7533,(R Z614 u108 108)⟩,⟨(R u27 Z1365 27),(R (R Z5399 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2167 u108 108),Z6328,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2975 121),Z7107,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4460,(R (R Z7712 u44 44) u108 108),Z724⟩,⟨Z1512,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1512,Z1512⟩,⟨Z2406,(R Z6628 u104 104),Z2406,Z2406⟩,⟨Z3202,Z7179,Z3202,Z3202⟩⟩,⟨⟨Z888,(R (R Z5047 u56 56) u120 120),(R Z7806 u104 104),Z888⟩,⟨Z1647,(R (R Z5749 u56 56) u120 120),Z1647,Z1647⟩,⟨Z2587,Z6942,Z2587,Z2587⟩,⟨Z3373,(R (R Z7300 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,Z7349,(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R Z5089 u86 86),(R (R Z7831 u44 44) u108 108),(R u27 Z941 27)⟩,⟨Z1733,(R (R Z5813 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2645,(R (R Z6975 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z472,Z3746,(R Z7464 u104 104),Z472⟩,⟨Z1193,(R Z5209 u86 86),Z1193,Z1193⟩,⟨Z1958,Z6126,Z1958,Z1958⟩,⟨Z2806,Z7047,Z2806,Z2806⟩⟩,⟨⟨Z674,Z4128,Z7633,Z674⟩,⟨(R u27 Z1397 27),(R Z5432 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),Z6396,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,(R (R Z7130 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z770,Z4592,(R Z7746 u104 104),Z770⟩,⟨(R Z1547 u86 86),Z5587,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2444,Z6890,Z2444,Z2444⟩,⟨Z3257,Z7210,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z3569,(R (R Z7377 u44 44) u108 108),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1015 u4 4),Z5113,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1813 u67 67),(R (R Z5853 u56 56) u120 120),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2673 u56 56),Z6995,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z506 u66 66),Z3810,Z7480,(R Z506 u66 66)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z5282,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2000 101),Z6188,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7064,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z690,Z4208,(R (R (R Z7660 u44 44) u104 104) u108 108),Z690⟩,⟨(R u91 Z1429 91),(R Z5458 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2351,Z6496,Z2351,Z2351⟩,⟨(R u121 Z3137 121),(R Z7147 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4672,Z7763,(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),(R (R Z5643 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6907,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3283,Z7253,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z300,Z3620,Z7406,Z300⟩,⟨Z1037,(R (R Z5153 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u37 Z1879 37),Z6036,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R Z7012 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z565,Z3859,Z7513,Z565⟩,⟨Z1345,Z5337,Z1345,Z1345⟩,⟨(R Z2140 u44 44),Z6296,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z712,(R (R (R Z4355 u56 56) u86 86) u120 120),Z7680,Z712⟩,⟨Z1500,(R Z5478 u86 86),Z1500,Z1500⟩,⟨Z2379,Z6564,Z2379,Z2379⟩,⟨Z3187,Z7163,Z3187,Z3187⟩⟩,⟨⟨(R Z825 u72 72),Z4728,Z7785,(R Z825 u72 72)⟩,⟨Z1629,(R (R Z5703 u56 56) u120 120),Z1629,Z1629⟩,⟨Z2571,Z6926,Z2571,Z2571⟩,⟨(R Z3314 u120 120),Z7278,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3666,Z7442,(R u8 Z367 8)⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨(R u37 Z1907 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2762,Z7029,Z2762,Z2762⟩⟩,⟨⟨Z642,Z3883,(R Z7542 u104 104),Z642⟩,⟨(R u91 Z1379 91),Z5406,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z6338,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7111 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z4488,(R (R Z7716 u44 44) u108 108),Z737⟩,⟨Z1516,(R Z5500 u86 86),Z1516,Z1516⟩,⟨Z2417,(R (R Z6640 u44 44) u108 108),Z2417,Z2417⟩,⟨Z3206,Z7185,Z3206,Z3206⟩⟩,⟨⟨Z901,Z5066,(R Z7811 u104 104),Z901⟩,⟨Z1651,Z5768,Z1651,Z1651⟩,⟨Z2591,Z6947,Z2591,Z2591⟩,⟨Z3380,Z7309,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R (R Z7355 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R Z5093 u86 86),Z7838,(R u91 Z967 91)⟩,⟨Z1752,(R (R Z5834 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2650,Z6979,Z2650,Z2650⟩⟩,⟨⟨Z481,Z3752,(R (R Z7468 u44 44) u108 108),Z481⟩,⟨Z1202,(R Z5215 u86 86),Z1202,Z1202⟩,⟨(R u37 Z1962 37),(R Z6140 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2827 u56 56),Z7051,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z678,Z4152,(R Z7644 u104 104),Z678⟩,⟨(R u27 Z1401 27),(R Z5438 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z6458,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3096,Z7134,Z3096,Z3096⟩⟩,⟨⟨Z774,Z4616,(R (R Z7750 u44 44) u108 108),Z774⟩,⟨(R Z1551 u86 86),Z5601,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2451,(R (R Z6894 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3262,(R Z7230 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3578,Z7383,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),Z5125,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1818,(R (R Z5857 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2681,Z6999,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u66 66),Z3816,Z7484,(R Z511 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5309 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2032 u56 56),(R Z6204 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2933 121),Z7068,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z699,Z4244,(R Z7664 u104 104),Z699⟩,⟨(R Z1469 u21 21),(R Z5463 u86 86),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨(R u121 Z3144 121),(R Z7151 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4684,(R Z7771 u104 104),(R u8 Z797 8)⟩,⟨(R u91 Z1591 91),Z5673,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),Z6911,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3291,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z326,Z3637,Z7424,Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z5161 u56 56) u120 120),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1889 101),Z6044,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),(R (R Z7016 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3863,Z7522,(R (R Z590 u4 4) u44 44)⟩,⟨Z1352,Z5357,Z1352,Z1352⟩,⟨Z2152,Z6308,Z2152,Z2152⟩,⟨(R u57 Z2951 57),(R Z7087 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,(R (R Z4408 u56 56) u120 120),Z7691,Z716⟩,⟨Z1504,(R Z5487 u86 86),Z1504,Z1504⟩,⟨Z2383,(R Z6606 u104 104),Z2383,Z2383⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨Z830,(R Z4953 u86 86),Z7793,Z830⟩,⟨Z1636,Z5735,Z1636,Z1636⟩,⟨Z2578,Z6934,Z2578,Z2578⟩,⟨Z3319,Z7282,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z3690,Z7447,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u85 Z1177 85),Z5181,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1911 37),Z6088,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2776 u56 56),Z7033,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z648,Z3891,(R (R Z7546 u44 44) u108 108),Z648⟩,⟨(R u91 Z1383 91),Z5410,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2214,Z6346,Z2214,Z2214⟩,⟨Z2998,Z7115,Z2998,Z2998⟩⟩,⟨⟨Z753,Z4512,Z7721,Z753⟩,⟨Z1520,(R Z5506 u86 86),Z1520,Z1520⟩,⟨Z2424,(R (R Z6652 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3210,Z7193,Z3210,Z3210⟩⟩,⟨⟨Z908,Z5071,(R Z7815 u104 104),Z908⟩,⟨Z1655,Z5777,Z1655,Z1655⟩,⟨Z2600,(R Z6951 u104 104),Z2600,Z2600⟩,⟨Z3412,Z7314,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R Z7335 u104 104),(R u1 Z7 1)⟩,⟨Z924,Z5081,(R (R Z7821 u44 44) u108 108),Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5796,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,Z6956,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z441 65),Z3713,(R (R Z7454 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1183,(R (R Z5189 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u101 Z1936 101),Z6104,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2796,Z7039,Z2796,Z2796⟩⟩,⟨⟨(R Z666 u69 69),Z4080,(R (R Z7551 u44 44) u108 108),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5424 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z6364,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7121 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z759,Z4544,Z7739,Z759⟩,⟨Z1532,(R (R Z5555 u56 56) u120 120),Z1532,Z1532⟩,⟨Z2433,Z6696,Z2433,Z2433⟩,⟨Z3239,Z7198,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R (R Z7363 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z985 u67 67),(R Z5099 u86 86),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨Z2661,Z6986,Z2661,Z2661⟩⟩,⟨⟨Z488,Z3763,(R (R Z7473 u44 44) u108 108),Z488⟩,⟨(R u8 Z1213 8),(R Z5221 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1973 37),Z6152,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),Z7057,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z683,Z4172,Z7649,Z683⟩,⟨(R u91 Z1422 91),(R Z5444 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2332,(R (R Z6468 u44 44) u108 108),Z2332,Z2332⟩,⟨(R Z3103 u108 108),Z7139,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z779 8),Z4648,Z7755,(R u8 Z779 8)⟩,⟨(R u27 Z1559 27),(R (R Z5621 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,Z6899,Z2465,Z2465⟩,⟨Z3268,(R (R Z7241 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3595,Z7399,(R u8 Z261 8)⟩,⟨(R u68 Z1029 68),(R (R Z5134 u56 56) u120 120),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1848 68),(R (R Z5864 u56 56) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2689,Z7004,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z541 91),Z3823,(R Z7504 u104 104),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z6222,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z7075 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z704,Z4284,(R (R Z7670 u44 44) u108 108),Z704⟩,⟨(R u85 Z1481 85),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2368,Z6546,Z2368,Z2368⟩,⟨Z3172,(R (R Z7156 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z810,Z4704,(R (R Z7776 u44 44) u108 108),Z810⟩,⟨Z1606,(R (R Z5683 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2553,Z6917,Z2553,Z2553⟩,⟨Z3302,(R Z7270 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3645,Z7430,(R (R Z352 u67 67) u69 69)⟩,⟨Z1109,(R (R Z5168 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u101 Z1895 101),Z6060,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),(R (R Z7021 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u68 Z602 68),Z3874,Z7528,(R u68 Z602 68)⟩,⟨Z1357,Z5383,Z1357,Z1357⟩,⟨(R Z2164 u108 108),(R Z6320 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),Z7092,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z721,Z4444,Z7699,Z721⟩,⟨Z1509,(R Z5492 u86 86),Z1509,Z1509⟩,⟨Z2401,(R Z6618 u104 104),Z2401,Z2401⟩,⟨Z3199,Z7176,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),(R Z4964 u86 86),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u65 Z872 65)⟩,⟨Z1644,(R (R Z5743 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2584,(R (R Z6939 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3339,Z7296,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,Z7341,(R u1 Z11 1)⟩,⟨(R (R Z934 u66 66) u86 86),Z5085,(R (R Z7825 u44 44) u108 108),(R (R Z934 u66 66) u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5807 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,Z6972,Z2641,Z2641⟩⟩,⟨⟨Z455,Z3742,(R (R (R Z7461 u44 44) u104 104) u108 108),Z455⟩,⟨(R u85 Z1188 85),Z5194,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1940 101),Z6116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7044,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z671,Z4112,Z7559,Z671⟩,⟨(R u91 Z1393 91),(R Z5428 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),(R (R Z6376 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,Z7126,Z3052,Z3052⟩⟩,⟨⟨Z764,(R (R Z4576 u56 56) u120 120),(R Z7743 u104 104),Z764⟩,⟨Z1539,Z5574,Z1539,Z1539⟩,⟨Z2438,Z6886,Z2438,Z2438⟩,⟨Z3247,(R Z7207 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R Z7373 u104 104),(R u1 Z103 1)⟩,⟨(R Z1012 u4 4),Z5109,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨(R Z2668 u56 56),Z6992,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z497,Z3794,Z7477,Z497⟩,⟨(R (R Z1248 u72 72) u86 86),Z5272,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z1997 101),Z6160,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2857 u120 120),(R (R Z7061 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z687,Z4188,Z7654,Z687⟩,⟨(R u91 Z1426 91),(R Z5451 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7144,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z786 8),(R (R Z4660 u56 56) u120 120),Z7760,(R u8 Z786 8)⟩,⟨(R u27 Z1566 27),Z5636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6903,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3276,(R (R Z7250 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3614,(R Z7403 u104 104),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨Z1033,Z5148,Z1033,Z1033⟩,⟨(R u37 Z1873 37),(R (R Z5871 u56 56) u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2697,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z554 91),Z3835,Z7508,(R u91 Z554 91)⟩,⟨Z1330,Z5331,Z1330,Z1330⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z709,(R Z4328 u86 86),Z7674,Z709⟩,⟨(R u85 Z1488 85),(R Z5474 u86 86),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2376,Z6558,Z2376,Z2376⟩,⟨Z3180,Z7160,Z3180,Z3180⟩⟩,⟨⟨Z819,(R (R Z4717 u56 56) u120 120),(R (R Z7780 u44 44) u108 108),Z819⟩,⟨Z1626,Z5695,Z1626,Z1626⟩,⟨Z2563,Z6923,Z2563,Z2563⟩,⟨(R Z3311 u120 120),(R (R Z7275 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3661,(R (R Z7437 u44 44) u108 108),(R u8 Z361 8)⟩,⟨Z1113,(R (R Z5174 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u101 Z1901 101),(R Z6072 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z7025,Z2753,Z2753⟩⟩,⟨⟨Z618,Z3879,(R (R (R Z7539 u44 44) u104 104) u108 108),Z618⟩,⟨(R u27 Z1371 27),Z5401,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2168,Z6332,Z2168,Z2168⟩,⟨(R u121 Z2976 121),Z7108,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,Z4464,(R (R Z7713 u44 44) u108 108),Z726⟩,⟨Z1513,(R Z5496 u86 86),Z1513,Z1513⟩,⟨Z2412,(R (R Z6630 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3203,(R Z7180 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z894,(R (R Z5053 u56 56) u120 120),(R Z7807 u104 104),Z894⟩,⟨Z1648,Z5755,Z1648,Z1648⟩,⟨Z2588,Z6943,Z2588,Z2588⟩,⟨Z3375,Z7301,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3447,Z7350,(R u1 Z18 1)⟩,⟨(R u27 Z945 27),(R Z5090 u86 86),Z7835,(R u27 Z945 27)⟩,⟨Z1734,(R (R Z5819 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2646,Z6976,Z2646,Z2646⟩⟩,⟨⟨Z475,Z3747,(R Z7465 u104 104),Z475⟩,⟨Z1194,(R Z5212 u86 86),Z1194,Z1194⟩,⟨(R u37 Z1959 37),Z6128,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2817,Z7048,Z2817,Z2817⟩⟩,⟨⟨Z675,Z4136,(R (R Z7636 u44 44) u108 108),Z675⟩,⟨(R u27 Z1398 27),(R Z5433 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),Z6400,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3075 u44 44),Z7131,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z771,Z4596,(R Z7747 u104 104),Z771⟩,⟨(R Z1548 u86 86),Z5589,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2445,Z6891,Z2445,Z2445⟩,⟨Z3258,Z7213,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z3570,(R (R Z7378 u44 44) u108 108),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1016,Z5115,Z1016,Z1016⟩,⟨(R Z1814 u67 67),Z5854,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2675,Z6996,Z2675,Z2675⟩⟩,⟨⟨(R Z507 u66 66),Z3811,Z7481,(R Z507 u66 66)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5294 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2009 u104 104),Z6194,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2930 121),Z7065,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z691,Z4220,(R Z7661 u104 104),Z691⟩,⟨(R u91 Z1430 91),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2353,(R (R Z6508 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u121 Z3138 121),(R Z7148 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z792 8),(R (R Z4677 u56 56) u120 120),Z7765,(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),(R (R Z5648 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),Z6908,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3285 u56 56),Z7256,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3632,Z7407,(R u8 Z305 8)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5155,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1880 37),Z6038,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R Z7013 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3860,(R (R Z7515 u44 44) u108 108),(R (R Z587 u4 4) u44 44)⟩,⟨Z1347,Z5338,Z1347,Z1347⟩,⟨(R Z2143 u44 44),Z6302,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2948 57),Z7084,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z713,(R (R (R Z4356 u56 56) u86 86) u120 120),Z7683,Z713⟩,⟨Z1501,(R Z5479 u86 86),Z1501,Z1501⟩,⟨Z2380,(R (R Z6576 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3188,Z7164,Z3188,Z3188⟩⟩,⟨⟨(R Z827 u72 72),Z4732,Z7789,(R Z827 u72 72)⟩,⟨Z1631,(R (R Z5704 u56 56) u120 120),Z1631,Z1631⟩,⟨Z2573,Z6927,Z2573,Z2573⟩,⟨(R Z3315 u120 120),Z7279,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3668,Z7444,(R u8 Z368 8)⟩,⟨(R Z1170 u21 21),Z5178,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1908 37),Z6080,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2771,Z7030,Z2771,Z2771⟩⟩,⟨⟨Z643,Z3885,(R Z7543 u104 104),Z643⟩,⟨(R u91 Z1380 91),Z5407,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z6340,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),Z7112,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,(R (R Z4500 u56 56) u120 120),(R (R Z7717 u44 44) u108 108),Z739⟩,⟨Z1517,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1517,Z1517⟩,⟨Z2418,(R (R Z6642 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3207,Z7188,Z3207,Z3207⟩⟩,⟨⟨Z904,Z5067,(R Z7812 u104 104),Z904⟩,⟨Z1652,(R (R Z5770 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2592,Z6948,Z2592,Z2592⟩,⟨Z3382,Z7310,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3491,Z7356,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u91 Z971 91),(R Z5095 u86 86),Z7839,(R u91 Z971 91)⟩,⟨(R Z1760 u66 66),(R (R Z5839 u56 56) u120 120),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2651,Z6980,Z2651,Z2651⟩⟩,⟨⟨Z483,Z3754,(R (R Z7469 u44 44) u108 108),Z483⟩,⟨(R u8 Z1204 8),(R Z5216 u86 86),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1969 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u56 56),Z7052,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z679,Z4156,(R (R Z7645 u44 44) u108 108),Z679⟩,⟨(R u27 Z1402 27),(R (R (R Z5439 u56 56) u86 86) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z6460,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),Z7135,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z775,Z4620,(R (R Z7751 u44 44) u108 108),Z775⟩,⟨(R Z1552 u86 86),Z5602,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2455,Z6895,Z2455,Z2455⟩,⟨Z3263,(R (R Z7231 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,Z7385,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1025 68),Z5127,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1819,(R (R Z5858 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2682,Z7000,Z2682,Z2682⟩⟩,⟨⟨Z512,Z3817,Z7486,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5317 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6206 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),Z7070,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z700,Z4252,(R Z7665 u104 104),Z700⟩,⟨Z1470,(R Z5464 u86 86),Z1470,Z1470⟩,⟨Z2361,(R Z6538 u104 104),Z2361,Z2361⟩,⟨(R u121 Z3150 121),(R (R Z7152 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z804,Z4688,(R Z7772 u104 104),Z804⟩,⟨(R u91 Z1592 91),Z5674,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z6912,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3293,(R Z7266 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z3639,(R Z7426 u104 104),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5162,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6048,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3864,(R Z7523 u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨Z1353,(R (R Z5359 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2160,Z6310,Z2160,Z2160⟩,⟨(R u57 Z2952 57),(R (R Z7088 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,Z4424,Z7693,Z717⟩,⟨Z1505,(R Z5488 u86 86),Z1505,Z1505⟩,⟨Z2388,(R Z6608 u104 104),Z2388,Z2388⟩,⟨Z3195,Z7168,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),(R Z4954 u86 86),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z859 65)⟩,⟨Z1640,Z5736,Z1640,Z1640⟩,⟨Z2579,Z6935,Z2579,Z2579⟩,⟨Z3321,Z7284,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z406,Z3691,Z7448,Z406⟩,⟨(R u85 Z1178 85),(R (R Z5183 u56 56) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1912 37),Z6092,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2777 u56 56),Z7035,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z650,Z4052,(R (R Z7547 u44 44) u108 108),Z650⟩,⟨(R u91 Z1384 91),Z5411,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2217 u108 108),Z6354,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7116,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z754,Z4520,Z7725,Z754⟩,⟨Z1524,(R Z5507 u86 86),Z1524,Z1524⟩,⟨Z2429,Z6662,Z2429,Z2429⟩,⟨Z3211,(R Z7194 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z909,Z5072,(R Z7817 u104 104),Z909⟩,⟨Z1656,(R (R Z5779 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2616,(R (R Z6952 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3413,Z7315,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38081 ok38081)
