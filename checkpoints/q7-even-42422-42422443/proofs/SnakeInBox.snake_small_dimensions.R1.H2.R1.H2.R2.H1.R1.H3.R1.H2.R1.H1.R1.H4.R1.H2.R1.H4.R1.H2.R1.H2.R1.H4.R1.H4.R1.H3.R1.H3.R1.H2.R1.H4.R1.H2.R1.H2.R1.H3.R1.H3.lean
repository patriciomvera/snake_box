import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s39129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 8117504223624242528278) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1135019265344110668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248428193) (lf 918836586618650682) (lf 17248428193) (lf 17248428193)) (node (lf 141302345441489) (lf 1022408385884373028) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1384593) (lf 3244349) (lf 792723698397610020) (lf 1384593)) (node (lf 26941055082509) (lf 131950321729636) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 1144026463994839116) (lf 5167996995) (lf 5167996995)) (node (lf 893003) (lf 972881979761164350) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3539307) (lf 990896377800671292) (lf 1204243)) (node (lf 132503030833321) (lf 9371864818334892130348) (lf 132503030833321) (lf 132503030833321)) (node (lf 16175079633) (lf 126451891093604) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 140746884087820) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120409073868939) (lf 1008901983103090734) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515577) (lf 9298140893534214635566) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1022424877485293588) (lf 123159866687688) (lf 123159866687688)) (node (lf 17114783959) (lf 7010483405318030360596) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335431) (lf 3211543) (lf 8560172040397571784730) (lf 1335431)) (node (lf 11745435815) (lf 117656804851798) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 3440973) (lf 1153040262869221412) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1135033558995271782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1080981565830103126) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 1130522267685158992) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 8117504245614475083838) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1144052852273938552) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 7010438366023221690382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120957017686156) (lf 1008905281503756340) (lf 120957017686156) (lf 120957017686156)) (node (lf 34638710399027) (lf 9372026949020989390894) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555817037) (lf 1022424877619511318) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007675) (lf 1153018271562596372) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3326247) (lf 7969786161343779700768) (lf 1613957)) (node (lf 7046832169) (lf 119855828107354) (lf 7046832169) (lf 7046832169)) (node (lf 118210990497987) (lf 9372080998813587701818) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608413863) (lf 140754334122032) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11611021453) (lf 3211609) (lf 855780690384879664) (lf 11611021453)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 9298167939321234718810) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 639588116927201292) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 3473791) (lf 1153042464845299792) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 8264952088618760306734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063285182484) (lf 1022431474018287628) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056439) (lf 8560009904213916385294) (lf 2056439) (lf 2056439))) (node (node (lf 516123) (lf 1144013270459334708) (lf 516123) (lf 516123)) (node (lf 33539064504365) (lf 8855401024664405458996) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 1130507970409906202) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606910172) (lf 8560280123490093989908) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 204817) (lf 3424565) (lf 7674728328156437577760) (lf 204817)) (node (lf 3959808043) (lf 1035951068658057312) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1008918473428697164) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 114355853721660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 3457381) (lf 972878680487854136) (lf 2214731789)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855843971214) (lf 9372081016405773746266) (lf 130855843971214) (lf 130855843971214)) (node (lf 17114734831) (lf 1153009474932572172) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563942553) (lf 1035922479140667397) (lf 14563942553) (lf 14563942553)) (node (lf 12416606359) (lf 8265060175009817395246) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 1022425976594284558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024117) (lf 7969930266636251168782) (lf 1024117) (lf 1024117))) (node (node (lf 3422855203) (lf 1135009369000722439) (lf 3422855203) (lf 3422855203)) (node (lf 1564847) (lf 1080962874132430900) (lf 1564847) (lf 1564847)) (node (lf 6510321745) (lf 87967574491168) (lf 6510321745) (lf 6510321745)) (node (lf 17248952545) (lf 7969714098252183502870) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 7010483408616565243930) (lf 286727)) (node (lf 774711505958748292) (lf 1144026464598868044) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140750240481440) (lf 8265105217603160948794) (lf 140750240481440) (lf 140750240481440)) (node (lf 1153045214430691536) (lf 124805576097828) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1646761) (lf 3547567) (lf 7010591500505180471332) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 8053882887) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107521035) (lf 8486484176279750525014) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355))) (node (node (lf 5570207763) (lf 3441009) (lf 140750642249788) (lf 5570207763)) (node (lf 16174686377) (lf 8855401020266358947884) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 1144046255204073572) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 8560262104693537964044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832378011) (lf 1080959577006932014) (lf 14832378011) (lf 14832378011)) (node (lf 1405189058262892584) (lf 8855446057362144362542) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1008925627905540248) (lf 1022438071625023508) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023639) (lf 1153009475469443092) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597579) (lf 3244321) (lf 1153042461221421082) (lf 1597579)) (node (lf 15503515811) (lf 1144031961552699399) (lf 15503515811) (lf 15503515811)) (node (lf 97926681079912863791333380) (lf 1008908579166224442) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 1022438072832983078) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 1153018272770555942) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1144040758250029158) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 1035945570093285462) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 140754334384208) (lf 2056363) (lf 2056363))) (node (node (lf 3556974613) (lf 3219847) (lf 1153042463637340222) (lf 3556974613)) (node (lf 12550824099) (lf 94566053871660) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 8559964868217642598414) (lf 974947) (lf 974947))) (node (node (lf 270363) (lf 1035926879402246196) (lf 270363) (lf 270363)) (node (lf 34638576115739) (lf 8043618184630142189620) (lf 34638576115739) (lf 34638576115739)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 8117396136133673811988) (lf 2056379) (lf 2056379)))) (node (node (node (lf 319495) (lf 3522861) (lf 828750296393383968) (lf 319495)) (node (lf 12416524455) (lf 1135026961925505114) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 8486466156383682871372) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 1044931877553012784) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 6862972516317008347180) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 119854821310554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 6493920523659648335884) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 810742494416699397) (lf 1153049062720471132) (lf 5972893717)) (node (lf 101716973740181) (lf 7527109347266800336942) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401671) (lf 140752723214348) (lf 5973401671) (lf 5973401671)) (node (lf 2056403) (lf 1153011674090078222) (lf 2056403) (lf 2056403))) (node (node (lf 516111) (lf 981886982274367546) (lf 516111) (lf 516111)) (node (lf 1423171021246464044) (lf 8486484157588052852788) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510305367) (lf 1130517866014703642) (lf 6510305367) (lf 6510305367)) (node (lf 1153061709118619886) (lf 693636810013884438) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 598041) (lf 3211577) (lf 1153030366995988512) (lf 598041)) (node (lf 11611234443) (lf 123154228772960) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 9298167931624653324364) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 138003205521468) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436088337) (lf 3408231) (lf 8117423177522647384120) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8043618180232095678508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192781) (lf 1135030259721994336) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 7674584201973245181964) (lf 1958119) (lf 1958119))) (node (node (lf 6107127827) (lf 94566926450732) (lf 6107127827) (lf 6107127827)) (node (lf 16577405079) (lf 9371864819434403758126) (lf 16577405079) (lf 16577405079)) (node (lf 6510288983) (lf 1044959917650018318) (lf 6510288983) (lf 6510288983)) (node (lf 958517) (lf 1153040261392826382) (lf 958517) (lf 958517))) (node (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1035926878395613236) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 1130507970812559392) (lf 6510223393) (lf 6510223393)) (node (lf 3227907) (lf 1153011674626949142) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3162383) (lf 1153018271965249562) (lf 548875)) (node (lf 1368103) (lf 117656670470230) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 1022435873675477028) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1812045835) (lf 3293509) (lf 882795691481989156) (lf 1812045835)) (node (lf 97318390292621) (lf 139646903238756) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9371927891819419615318) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 1044959921273897028) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 3391859) (lf 140751447654460) (lf 10403094675)) (node (lf 3959857203) (lf 981879283478380588) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9298240003512342544486) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 5903624714399380570126) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805747853) (lf 1144009971319816197) (lf 10805747853) (lf 10805747853)) (node (lf 1515701) (lf 1035923578652753966) (lf 1515701) (lf 1515701)) (node (lf 104576584816600607743361050) (lf 1022405086409916438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 1153011674492731412) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 738678303845810208) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 119855693725786) (lf 2751782949) (lf 2751782949)) (node (lf 112163408068740) (lf 1080966172667314234) (lf 112163408068740) (lf 112163408068740)) (node (lf 65427989127207) (lf 96763667513392) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887652990688889487364) (lf 3293521) (lf 990883183661121574) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 1144046255204073479) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 9372026971011221946454) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 1044959922884509788) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3441021) (lf 8560262135479863541828) (lf 810731505810817156)) (node (lf 31339638579221) (lf 1035922480349102124) (lf 31339638579221) (lf 31339638579221)) (node (lf 5570600981) (lf 1022408384273760268) (lf 5570600981) (lf 5570600981)) (node (lf 811059) (lf 1153006176531857422) (lf 811059) (lf 811059))) (node (node (lf 4228128783) (lf 98964099989511) (lf 4228128783) (lf 4228128783)) (node (lf 94905178115550791936065562) (lf 7896125296833490157620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369933) (lf 1022405086678351898) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 140747420958740) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1368199) (lf 3522863) (lf 1153022670414479392) (lf 1368199)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 15503909063) (lf 9371909871923351961676) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498697) (lf 1044959920468590648) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11745239183) (lf 3490139) (lf 8117450194722365145136) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 9371729710346070769708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415751) (lf 1035947769116541018) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 837764097616855084) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025301) (lf 837765194913890350) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 1022405085873045518) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 8117396132835138928654) (lf 1728691) (lf 1728691))) (node (node (lf 1319065) (lf 1008908577555300359) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 9371927873127721943092) (lf 1564735) (lf 1564735)) (node (lf 794711) (lf 1044959918455324698) (lf 794711) (lf 794711)) (node (lf 141304359002353) (lf 1153006177068728342) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1253511) (lf 3326265) (lf 8117540257918819696672) (lf 1253511)) (node (lf 12550758563) (lf 1135030260460388448) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 112158239916108) (lf 15638012103) (lf 15638012103)) (node (lf 131957033582760) (lf 127550328954940) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11879456911) (lf 3211625) (lf 8117450199120411656248) (lf 11879456911)) (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226405969936) (lf 9298194964217533874272) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958063) (lf 8560081960708442816524) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707987) (lf 1144008871808172039) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577454231) (lf 8855401021365870575662) (lf 16577454231) (lf 16577454231)) (node (lf 8120967257) (lf 1022405086275698708) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 1153003977911222292) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 112159112331340) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 9372026952319524274228) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 1130517866417356832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 990874387568099350) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 140747823611930) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1080981567373705302) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1022418281623388198) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3260743) (lf 8560145024297365651492) (lf 10403029131)) (node (lf 130304007577741) (lf 1080990363466727526) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1008923972329013334) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1022438074980466758) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3252619) (lf 140752253059132) (lf 12013723795)) (node (lf 11289668610479358230546) (lf 9371927868729675431980) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 712787) (lf 9372081023002843512934) (lf 712787) (lf 712787)) (node (lf 9445818464107210014896) (lf 5682272792713718054926) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87971266199692) (lf 918833288956182580) (lf 87971266199692) (lf 87971266199692)) (node (lf 1515673) (lf 1144009971320258606) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496542763149099064) (lf 792714902304587796) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 565253) (lf 3162407) (lf 1153012774809681952) (lf 565253)) (node (lf 3288670245) (lf 1080983766262743130) (lf 3288670245) (lf 3288670245)) (node (lf 12027736542807803314182) (lf 9371981919621785370682) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108202919607636519910162470) (lf 1022435874480783408) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 828759092486406192) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 139646903238776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 1008926170010091610) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 140753059471464) (lf 8389501029) (lf 8389501029))) (node (node (lf 963853893275631750) (lf 3359103) (lf 1153040265150922822) (lf 963853893275631750)) (node (lf 33538930286613) (lf 1135001672419835948) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241689621) (lf 124803965485068) (lf 6241689621) (lf 6241689621)) (node (lf 2056437) (lf 7231844330904412749838) (lf 2056437) (lf 2056437))) (node (node (lf 4228079639) (lf 1135006070465789959) (lf 4228079639) (lf 4228079639)) (node (lf 1126004372998078618) (lf 918833288083767348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224653533) (lf 1153025968144105492) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 204807) (lf 3309873) (lf 7969849211738563002400) (lf 204807)) (node (lf 1400875) (lf 123154362826848) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 8855419052257054507084) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 107758783856700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3514795) (lf 1153040263674527792) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 8264952087519248678956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855844004038) (lf 9298239996915272777818) (lf 130855844004038) (lf 130855844004038)) (node (lf 8523735143) (lf 720652910220017676) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 981879285692973100) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476296319124) (lf 9297996778346138517550) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 1022418280012775438) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 8117423154432903200782) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100813465) (lf 1080966174076698682) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 1008905280631341108) (lf 8523341871) (lf 8523341871)) (node (lf 1040475) (lf 1022408385615937568) (lf 1040475) (lf 1040475)) (node (lf 17249067249) (lf 6789122477532624715798) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1253509) (lf 3473723) (lf 1153042461624074272) (lf 1253509)) (node (lf 33538124898341) (lf 1144037459715145824) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564335817) (lf 1035940072535146572) (lf 14564335817) (lf 14564335817)) (node (lf 131957033337000) (lf 17181925436) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 14026940557) (lf 3342697) (lf 1153040264211398712) (lf 14026940557)) (node (lf 11879702673) (lf 918828888695078956) (lf 11879702673) (lf 11879702673)) (node (lf 15101206733) (lf 9372026976508780085344) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 8117396131735627300876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627467) (lf 918829990421299246) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287270038) (lf 981880382990008366) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769369) (lf 1022418280415428628) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894308389) (lf 1080976069681348684) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248542881) (lf 7896125300132025040954) (lf 17248542881) (lf 17248542881)) (node (lf 123709890961569) (lf 1130524463487221792) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 1153040261929697302) (lf 548869)) (node (lf 99517413499043) (lf 1144026463994478597) (lf 99517413499043) (lf 99517413499043)) (node (lf 104465954111648) (lf 9298077849736501100602) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 1022413883442593828) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646737) (lf 3277117) (lf 7010555471708161441828) (lf 1646737)) (node (lf 33538393350157) (lf 131948912345095) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 9372081008709192351820) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1022435875420307518) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3285391) (lf 1044939574134423612) (lf 1543675923)) (node (lf 11879686289) (lf 8043744281021662281772) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1135033558256894052) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 8117423153333391573004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 981886983751221386) (lf 95666437914670) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279119913) (lf 9371927869829187059758) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 1022425976996937748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089207) (lf 7231844334202947633172) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597575) (lf 3293463) (lf 1153035864151556122) (lf 1597575)) (node (lf 15503532199) (lf 1135024762768031830) (lf 15503532199) (lf 15503532199)) (node (lf 6778560579) (lf 1008908577824047162) (lf 6778560579) (lf 6778560579)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3457357) (lf 1153042461892509732) (lf 13624270987)) (node (lf 1062946280693907596) (lf 1144040757645852677) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 117655798054998) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 1022438075651555408) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 3449251) (lf 8117540274411494113342) (lf 1220629)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 16845135932) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7231799294908138962958) (lf 974965) (lf 974965))) (node (node (lf 2214813719) (lf 1008905279020367879) (lf 2214813719) (lf 2214813719)) (node (lf 34638710399019) (lf 1135002771931463726) (lf 34638710399019) (lf 34638710399019)) (node (lf 68725987057755) (lf 1022425977131155478) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 7010591491709087449108) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3375405) (lf 8117360113933724549152) (lf 1105927)) (node (lf 7046897705) (lf 1135026961187028997) (lf 7046897705) (lf 7046897705)) (node (lf 127007083520195) (lf 8043744298613848326220) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 101161714024504) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 3277145) (lf 882802288551755824) (lf 13758505101)) (node (lf 97318524477583) (lf 1144052852273938439) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 9371954915616207143002) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 7674485122781442850828) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 3539327) (lf 1153049061915164752) (lf 5972893719)) (node (lf 93091568007182266614972436) (lf 810743598491795502) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262308438036) (lf 1022435872064864268) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023651) (lf 1153009475066789902) (lf 2023651) (lf 2023651))) (node (node (lf 4228046863) (lf 918836587491065914) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 963869284357554228) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 1022424877887946778) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 1153042460818767892) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335889) (lf 3473717) (lf 7969876233336327274528) (lf 335889)) (node (lf 11745468587) (lf 1080987064797626464) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 8486511192379956658252) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 124808529051708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 3506533) (lf 990893079265771576) (lf 3288473613)) (node (lf 62125695688745) (lf 9371756731943835041836) (lf 62125695688745) (lf 62125695688745)) (node (lf 130855441318030) (lf 1035951066443448416) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974511) (lf 738667308729532428) (lf 1974511) (lf 1974511))) (node (node (lf 14564139161) (lf 1035922481355735084) (lf 14564139161) (lf 14564139161)) (node (lf 12819308711) (lf 918829988206706734) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270018969750) (lf 1022431474152505358) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566517) (lf 8117504219226196017166) (lf 8389566517) (lf 8389566517))) (node (node (lf 2886000675) (lf 1144016568860000314) (lf 2886000675) (lf 2886000675)) (node (lf 2089151) (lf 98964100382772) (lf 2089151) (lf 2089151)) (node (lf 6510321697) (lf 124805307662368) (lf 6510321697) (lf 6510321697)) (node (lf 1157564759124345056) (lf 8117288050842128351254) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 8117288053041151606810) (lf 548871)) (node (lf 810740302977712260) (lf 981902375437156438) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1153025970560958624) (lf 8486466146488078221370) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1013430876934635680) (lf 1022421580024102948) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7379454317793767374980) (lf 3490115) (lf 8560118002699601379364) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 9060679780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 8855419057754612645974) (lf 1679563) (lf 1679563)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3457393) (lf 140750776483900) (lf 1812127763)) (node (lf 16174686353) (lf 963864886311043116) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 138546787582052) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 1153040261258608652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403094669) (lf 95666438078510) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 1008901982096457774) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866572952) (lf 1044959918052671508) (lf 123159866572952) (lf 123159866572952)) (node (lf 66528440295513) (lf 6493992585651732906004) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1335443) (lf 3277089) (lf 6125057710773940551712) (lf 1335443)) (node (lf 15503581351) (lf 1144031962157006934) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342723) (lf 9298167921729048674362) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3211601) (lf 8117396146029278461990) (lf 1155085)) (node (lf 26941189349415) (lf 1135039056419192944) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 9371981935014948159574) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 1022438076188426328) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 8560181070686570725444) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1135001672419672108) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 1022401787203895308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 1153003977508569102) (lf 974931) (lf 974931))) (node (node (lf 2214780943) (lf 1080962875541815348) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124558541550665770) (lf 8264979113515059462196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 1022438071759241238) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 8560117993903508357140) (lf 2072701) (lf 2072701)))) (node (node (node (lf 581639) (lf 3359023) (lf 7674674284960909033504) (lf 581639)) (node (lf 15637749927) (lf 1144034160575987717) (lf 15637749927) (lf 15637749927)) (node (lf 14430036163) (lf 8855401037858544992332) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3391835) (lf 140749300006960) (lf 1171471)) (node (lf 96218744414351) (lf 8486285994806401679404) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1135026961187111002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 666609714691473420) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 3825475609) (lf 3825475609)) (node (lf 99517816152213) (lf 7896044228741662457902) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986683991) (lf 1022398488803180558) (lf 7986683991) (lf 7986683991)) (node (lf 2056371) (lf 1153012773601722382) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 981886979388424199) (lf 1318945) (lf 1318945)) (node (lf 1423205656064114740) (lf 8855419039062914973748) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8523620443) (lf 1022435873004388378) (lf 8523620443) (lf 8523620443)) (node (lf 9445881521099734106302) (lf 7010456384819777716246) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598057) (lf 3227961) (lf 7969930276531855818784) (lf 598057)) (node (lf 11745452195) (lf 123153356161031) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 9371954907919625748556) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 120952923586620) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436219409) (lf 3424615) (lf 1153025970560024632) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 8264979109117012951084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418129) (lf 1144037459110953056) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1153011673955860492) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959644171) (lf 1135001673023848492) (lf 3959644171) (lf 3959644171)) (node (lf 12819259543) (lf 8043744282121173909550) (lf 12819259543) (lf 12819259543)) (node (lf 8120901719) (lf 140752723230734) (lf 8120901719) (lf 8120901719)) (node (lf 16980549813) (lf 1153042460416114702) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476967587) (lf 963882479503720524) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 9298194940028278063156) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 1022424878290599968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260675) (lf 8117360108436166410262) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 1153022670011826202) (lf 286739)) (node (lf 56628003282983) (lf 117656804687958) (lf 56628003282983) (lf 56628003282983)) (node (lf 97322144410151951708749891) (lf 9371909862027747311674) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746396616225063072) (lf 1044959919126413348) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 2885787659) (lf 3342661) (lf 990882084149493796) (lf 2885787659)) (node (lf 95119232770189) (lf 139646433263623) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 1008923970986836054) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 140752723673156) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 3424627) (lf 990910671452045372) (lf 12013707411)) (node (lf 3557187619) (lf 8855419034664868462636) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 9372026979807314968678) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 7969660050658608447502) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832378005) (lf 1144009971790233646) (lf 14832378005) (lf 14832378005)) (node (lf 12416622761) (lf 1080959575597547566) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 1130491477466808342) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 13872496543863466164280) (lf 8117315071340380995604) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 106501) (lf 3227941) (lf 7231862355198526914592) (lf 106501)) (node (lf 3288670247) (lf 119855827943514) (lf 3288670247) (lf 3288670247)) (node (lf 112163609419908) (lf 102262635266106) (lf 112163609419908) (lf 112163609419908)) (node (lf 57731273252903) (lf 124806381404208) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3342673) (lf 140748628918310) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 1144046255808168048) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 1135024762164019286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389533805) (lf 140752253116508) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 1153040265016705092) (lf 10256777027746147745798)) (node (lf 33538661834773) (lf 9298194935630231552044) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241853509) (lf 1022413881831981068) (lf 6241853509) (lf 6241853509)) (node (lf 679987) (lf 6493974567954688507918) (lf 679987) (lf 679987))) (node (node (lf 270351) (lf 98965107179572) (lf 270351) (lf 270351)) (node (lf 94905178124557991190806554) (lf 8043699249423435006004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 1130491477735243802) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852565098911132447113276) (lf 7231979442191768993812) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1630343) (lf 3211569) (lf 855771894291857440) (lf 1630343)) (node (lf 12416589993) (lf 123152013983749) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 140752723574840) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3539291) (lf 1153029268558086192) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 6862999537914772619308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415695) (lf 9298194960918998990938) (lf 14027415695) (lf 14027415695)) (node (lf 7584211047) (lf 7674521151578461880332) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 837764092583575559) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 8486340039101441851438) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1022407284896333838) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 1153022669206519822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813465) (lf 1008908580172857402) (lf 15100813465) (lf 15100813465)) (node (lf 4228341807) (lf 1008905279289163828) (lf 4228341807) (lf 4228341807)) (node (lf 1040481) (lf 140752723329050) (lf 1040481) (lf 1040481)) (node (lf 141304359002337) (lf 6051252714582900473878) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1384583) (lf 3359035) (lf 8560262115688654241824) (lf 1384583)) (node (lf 12550758539) (lf 1144037459110920197) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1135019264605716556) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 127558583386172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940559) (lf 3228009) (lf 8117504242315940200504) (lf 14026940559)) (node (lf 132503030849709) (lf 7896125292435443646508) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078722576) (lf 9371981940512506298464) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 1153018271025725452) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 1144008872412823596) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577257623) (lf 963865985822670894) (lf 16577257623) (lf 16577257623)) (node (lf 6510288921) (lf 1022407285298987028) (lf 6510288921) (lf 6510288921)) (node (lf 8121147495) (lf 7969687075554907602964) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357404707) (lf 112159246549068) (lf 55528357404707) (lf 55528357404707)) (node (lf 17248542905) (lf 1135006070466347060) (lf 17248542905) (lf 17248542905)) (node (lf 12986944727638820388896) (lf 1022435873407041568) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 140747555176470) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8117423161029972967450) (lf 1597573)) (node (lf 10847144907794660253702) (lf 117655797940229) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161600707) (lf 8855419042361449857082) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 91266109374502) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3293511) (lf 1153025969217847332) (lf 11476770955)) (node (lf 130303739076749) (lf 126451891093509) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 9298167937122211463254) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 1044959921408114758) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3309943) (lf 140753058463804) (lf 14161207443)) (node (lf 1482931) (lf 1008900881242652716) (lf 1482931) (lf 1482931)) (node (lf 745555) (lf 1135039055815180400) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 5903633721598635327502) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120957017735316) (lf 963869285229969460) (lf 120957017735316) (lf 120957017735316)) (node (lf 12416622761) (lf 8855473078959908634670) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1024123) (lf 7969786154746709934100) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3211559) (lf 6789194540624220913696) (lf 1155205)) (node (lf 3825541157) (lf 1080983766396960858) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 9372026955618059157562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 1022438073504071728) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11610988683) (lf 3490133) (lf 8117396151526836600880) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 139646433427463) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 8486511200076538052698) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 3383707) (lf 1153042464174211142) (lf 1253401)) (node (lf 31339638464533) (lf 1144008871808794668) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711205956) (lf 1022421578413490188) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2007267) (lf 7674566188674247294990) (lf 2007267) (lf 2007267))) (node (node (lf 221207) (lf 1144013269854748677) (lf 221207) (lf 221207)) (node (lf 1126004372998013082) (lf 9371864822732938641460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 84669039607834) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 8560172037099036901396) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 335879) (lf 3195187) (lf 8117423164328507850784) (lf 335879)) (node (lf 3154485291) (lf 1035951066443415557) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 981896877006602316) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 124807723647036) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731791) (lf 3375461) (lf 1153042462697816112) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 810742497637990444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114362766901390) (lf 9372026973210245202010) (lf 114362766901390) (lf 114362766901390)) (node (lf 7449927727) (lf 7231844329804901122060) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 1008900883457245228) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 9371783754641110941742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 78071969841166) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 991349) (lf 1153025967741452302) (lf 991349) (lf 991349))) (node (node (lf 15100813457) (lf 102263507845178) (lf 15100813457) (lf 15100813457)) (node (lf 1564859) (lf 9298167918430513791028) (lf 1564859) (lf 1564859)) (node (lf 1040471) (lf 1022413883174158368) (lf 1040471) (lf 1040471)) (node (lf 17249067233) (lf 720658407778156566) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1384581) (lf 3506491) (lf 1153049058693939232) (lf 1384581)) (node (lf 24741897609229) (lf 126450683117573) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077641) (lf 9371981929517390020684) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022424880303865918) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3359083) (lf 1153042463234687032) (lf 11879587985)) (node (lf 16174686383) (lf 8855355984270085161004) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1135030259722158176) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111115) (lf 963865986695086126) (lf 14698111115) (lf 14698111115)) (node (lf 1107986675349635222) (lf 8486484154289517969454) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048137830297584074776) (lf 81370504724500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 112159112495180) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416589985) (lf 8043699252721969889338) (lf 12416589985) (lf 12416589985)) (node (lf 141302345474257) (lf 1044959918857977888) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 8117450180428713984022) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 8560280124589605617686) (lf 90119)) (node (lf 99517413531813) (lf 1144026464464650316) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750240546992) (lf 9371864826031473524794) (lf 140750240546992) (lf 140750240546992)) (node (lf 141302345441441) (lf 1022418281489170468) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1384601) (lf 3309885) (lf 8560081973902582349860) (lf 1384601)) (node (lf 33538124849165) (lf 131950455947364) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996939) (lf 8265123247394833252438) (lf 5167996939) (lf 5167996939)) (node (lf 909411) (lf 1130522266477199422) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3375473) (lf 140750239547452) (lf 1812111379)) (node (lf 16174686381) (lf 8265105209906579554348) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1144040757645852772) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 1153025967607234572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805797013) (lf 1035923578652311557) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119897) (lf 1008901980754280494) (lf 66524279119897) (lf 66524279119897)) (node (lf 123159866687640) (lf 1022431474555158548) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577781975) (lf 7969714097152671875092) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3326231) (lf 8117540254620284813338) (lf 1204363)) (node (lf 11745419427) (lf 1135024762902249558) (lf 11745419427) (lf 11745419427)) (node (lf 6778593349) (lf 8486511182484352008250) (lf 6778593349) (lf 6778593349)) (node (lf 59930430971941) (lf 1022431475763118118) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11476885643) (lf 3490125) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 1062944631225090188) (lf 1144040758115811430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140421) (lf 1144031961552814166) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 1044959922079203408) (lf 1859755) (lf 1859755))) (node (node (lf 1677893651) (lf 3473785) (lf 1153040264614051902) (lf 1677893651)) (node (lf 1466531) (lf 1035922479141126188) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1022395190134030348) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 7969669057857863204878) (lf 958547) (lf 958547))) (node (node (lf 2214813711) (lf 98964972798004) (lf 2214813711) (lf 2214813711)) (node (lf 34638710399003) (lf 1144009971320422446) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869901) (lf 1022431474689376278) (lf 6241869901) (lf 6241869901)) (node (lf 2089211) (lf 7231952420594004721684) (lf 2089211) (lf 2089211)))) (node (node (node (lf 122887) (lf 3440941) (lf 8560081971703559094304) (lf 122887)) (node (lf 11342766245) (lf 1135026961791287386) (lf 11342766245) (lf 11342766245)) (node (lf 14430052551) (lf 8265105227498765598796) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394278) (lf 124806918275128) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 3293529) (lf 972874282441343024) (lf 112711552868493)) (node (lf 131403519221927) (lf 1144052852877934716) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1035947767908565082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 1152999579327774732) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 126452897726469) (lf 8560280160873489334360) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 9297969756748374245422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262711091220) (lf 1022438071088152588) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023635) (lf 6493992582353198022670) (lf 2023635) (lf 2023635))) (node (node (lf 188431) (lf 963872583764852794) (lf 188431) (lf 188431)) (node (lf 68723570860077) (lf 9371909858729212428340) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 1022425977399590938) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 5903651740395191353366) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598033) (lf 3522869) (lf 8117450185926272122912) (lf 598033)) (node (lf 11611234467) (lf 1080987063388209159) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 8855446073854818779212) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 118753900298300) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3539301) (lf 1044936275599523896) (lf 5435957261)) (node (lf 62125695688721) (lf 7527109346167288709164) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 1080987063388242016) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7010501415318493364236) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 1080958477495304236) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 918829989548884014) (lf 12819308695) (lf 12819308695)) (node (lf 1108003719927611542) (lf 1022435872199081998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958565) (lf 1153035863346249742) (lf 958565) (lf 958565))) (node (node (lf 3422871587) (lf 1144016568389681159) (lf 3422871587) (lf 3422871587)) (node (lf 17114325167) (lf 1144013269855141940) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 137999447195680) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 8560009908611962896406) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 1153009475872096282) (lf 155659)) (node (lf 810742502000967812) (lf 981902375571374166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140749837828256) (lf 8855401027962940342330) (lf 140749837828256) (lf 140749837828256)) (node (lf 1153045214430691488) (lf 1022424878559035428) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1138699) (lf 3178821) (lf 1153022670682914852) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 138547391594596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 981902374564741206) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 3422773267) (lf 3482023) (lf 972891874627551292) (lf 3422773267)) (node (lf 8855234388183685070992) (lf 9371909854331165917228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556881) (lf 139646433427556) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 1153049057351761932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832328853) (lf 95665565057031) (lf 14832328853) (lf 14832328853)) (node (lf 1405189058262794264) (lf 9298167915131978907694) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1794139) (lf 140752723279892) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 7010501419716539875348) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597587) (lf 3359011) (lf 6493992592248802672672) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1008926172224684122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 9371954898024021098554) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 140752723427366) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217674763) (lf 3244369) (lf 8560118003799113007142) (lf 42334217674763)) (node (lf 34637904994343) (lf 1144046255204073477) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 1080981566367072342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023323630321834) (lf 1044959922616074328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3391869) (lf 1153030369411907652) (lf 12147925139)) (node (lf 1482805) (lf 1144008871808630828) (lf 1482805) (lf 1482805)) (node (lf 5973368901) (lf 1022405085738827788) (lf 5973368901) (lf 5973368901)) (node (lf 974899) (lf 5903651735997144842254) (lf 974899) (lf 974899))) (node (node (lf 4228128791) (lf 98964099989509) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124558541550665754) (lf 837768494790950964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1044959918186889238) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 855765297222090772) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1171591) (lf 3408175) (lf 7969822190140798730272) (lf 1171591)) (node (lf 11879653541) (lf 1144034161046044762) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 963882478497087564) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3154255887) (lf 3440987) (lf 8117423173124600873008) (lf 3154255887)) (node (lf 105015105904783) (lf 783720901215895596) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 1144034160576069722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 1153002877862707212) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 810742494416699399) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 8043618181331607306286) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401623) (lf 1022399588314824718) (lf 5973401623) (lf 5973401623)) (node (lf 1859795) (lf 792711603769704462) (lf 1859795) (lf 1859795))) (node (node (lf 6509830169) (lf 1008908577555300357) (lf 6509830169) (lf 6509830169)) (node (lf 1423205656064114732) (lf 981883682867068980) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 794715) (lf 1130522264061280282) (lf 794715) (lf 794715)) (node (lf 1153061709118554302) (lf 7674539171474529533974) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 8117504229121800667168) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 123154362990688) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1035940071327170636) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 124809334456380) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3457383) (lf 7674728341350577111096) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 837764095402262572) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 8855473106447699329120) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089199) (lf 1153012773467504652) (lf 2089199) (lf 2089199))) (node (node (lf 6107127819) (lf 1144008871808172037) (lf 6107127819) (lf 6107127819)) (node (lf 12013854871) (lf 8265105211006091182126) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 140754333843470) (lf 66526963769431) (lf 66526963769431)) (node (lf 16913440948) (lf 1153049057485979662) (lf 16913440948) (lf 16913440948))) (node (node (lf 11476983971) (lf 981896878013235276) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800609) (lf 1022425977802244128) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293443) (lf 1153018271696814102) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 855768595756974106) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 1035945570965700694) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 8265123232001670463546) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 140752723410980) (lf 1859683) (lf 1859683))) (node (node (lf 1812062219) (lf 3162439) (lf 140748494700580) (lf 1812062219)) (node (lf 97318390243469) (lf 139647037456484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794251) (lf 8486511197877514797142) (lf 1794251) (lf 1794251)) (node (lf 2056429) (lf 1022431477910601798) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 3473779) (lf 140751984590908) (lf 14161191059)) (node (lf 3959840803) (lf 981879284820557868) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609772716176) (lf 1135033558257041510) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419117745) (lf 8117234003248553295886) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832377997) (lf 1144009971319816199) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 95665565499438) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 1022407285433204758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 13872496543863466033208) (lf 1153012774004375572) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 172037) (lf 3260709) (lf 1153011675298037792) (lf 172037)) (node (lf 3825541159) (lf 1035947767908483077) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1135009369001066554) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 1153029267886997542) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 138547391594616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1144031961552978006) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 140752723869788) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 3506557) (lf 8560280149878373056580) (lf 14429659287)) (node (lf 29140480991253) (lf 9371981911925203976236) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241853461) (lf 1022418279878557708) (lf 6241853461) (lf 6241853461)) (node (lf 111830139851395718072385586) (lf 6789122473134578204686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 516129) (lf 1135006070465789957) (lf 516129) (lf 516129)) (node (lf 105015911211163) (lf 8265060178308352278580) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218715) (lf 1022407285701640218) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088509751603462204) (lf 7969849205141493235732) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 57349) (lf 3244337) (lf 972865486348320800) (lf 57349)) (node (lf 15637815465) (lf 123154228609120) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 981896875664425036) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 104460248924220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 783705509597364358) (lf 3318163) (lf 1153030368069730352) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 7527082324569524437036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 9371981937213971415130) (lf 14027382927) (lf 14027382927)) (node (lf 8523751535) (lf 8117243009348296425484) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 12416393367) (lf 12416393367)) (node (lf 828761849185206420) (lf 8855274920576303972398) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 1022408384407977998) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 990869989521588238) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 102263507681338) (lf 1319057) (lf 1319057)) (node (lf 69823216705583) (lf 8486511179185817124916) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523571287) (lf 140754333941786) (lf 8523571287) (lf 8523571287)) (node (lf 17249067261) (lf 6125039690877872898070) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1646727) (lf 3391803) (lf 1153040262600785952) (lf 1646727)) (node (lf 1417261) (lf 1144037459580928096) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1144026463994675276) (lf 14564270277) (lf 14564270277)) (node (lf 128108541313192) (lf 17180680252) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10805715085) (lf 3260777) (lf 8117540271112959230008) (lf 10805715085)) (node (lf 11879702697) (lf 8043699245025388494892) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461164236816) (lf 1080987063925211232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 7231952416195958210572) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 810743599364210734) (lf 12550627475) (lf 12550627475)) (node (lf 855785096216887446) (lf 9371909855430677545006) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901705) (lf 1022408384810631188) (lf 8120901705) (lf 8120901705)) (node (lf 8121147479) (lf 8117261028144852451348) (lf 8121147479) (lf 8121147479))) (node (node (lf 29140078370853) (lf 1035940071326973957) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819243169) (lf 1144013269855305780) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961617) (lf 1130522264463933472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 8117423158830949711894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1153025968546758682) (lf 1138823)) (node (lf 11342766243) (lf 117656670634070) (lf 11342766243) (lf 11342766243)) (node (lf 14161633475) (lf 981886981401952314) (lf 14161633475) (lf 14161633475)) (node (lf 811043) (lf 124805710315558) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3342663) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 792728653582860428) (lf 126452763656294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 9371954913417183887446) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 140752723689542) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 3375481) (lf 7969876249829001691198) (lf 12013756563)) (node (lf 12550840499) (lf 8855446056262632734764) (lf 12550840499) (lf 12550840499)) (node (lf 680003) (lf 1144046255204139120) (lf 680003) (lf 680003)) (node (lf 9445818464107209818288) (lf 6493929531958414721038) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120957017735308) (lf 981883683739484212) (lf 120957017735308) (lf 120957017735308)) (node (lf 12416622745) (lf 1035923579860729902) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 82470016352278) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8117360107336654782484) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3227943) (lf 792721499374354464) (lf 1220741)) (node (lf 7046766629) (lf 119855693889626) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858438) (lf 1135009369001230394) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3539285) (lf 8560118009296671146032) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 139647037456504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 8855446081551400173658) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 6051171644292049518604) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 3408255) (lf 8117540284307098763344) (lf 1677910037)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200349672228290580) (lf 1022424876948422668) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2007251) (lf 7969714093854136991758) (lf 2007251) (lf 2007251))) (node (node (lf 4228079631) (lf 1144013270325116980) (lf 4228079631) (lf 4228079631)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353243) (lf 124804905009178) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975724) (lf 8560262109091584475156) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 204805) (lf 3277107) (lf 8560145022098342395936) (lf 204805)) (node (lf 3020251171) (lf 1035951068523839584) (lf 3020251171) (lf 3020251171)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 108858295500860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473615) (lf 3391845) (lf 1153049059767681072) (lf 3288473615)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1135026961187274842) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735087) (lf 7674566187574735667212) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 94566926286892) (lf 14563877013) (lf 14563877013)) (node (lf 1098977826827436180) (lf 7896125293534955274286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 972895731106496662) (lf 124804099702798) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 2617548835) (lf 1135009369000722437) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 9371954894725486215220) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1130500274231050272) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 7010483406417541988374) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1646725) (lf 3522875) (lf 1153012775078117412) (lf 1646725)) (node (lf 33538124898317) (lf 126452763508836) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638143177) (lf 1080976068808933452) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1022431477373730878) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3441003) (lf 882809985133166652) (lf 14027071633)) (node (lf 132503030849681) (lf 918828890037256236) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101206729) (lf 1144037459111116896) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510795824) (lf 855760899175579660) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698373275) (lf 981880385204600878) (lf 14698373275) (lf 14698373275)) (node (lf 1107989974287171734) (lf 8855419035764380090414) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709622509769) (lf 124804502355988) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798732086666477748310) (lf 6789122476433113088020) (lf 13798732086666477748310) (lf 13798732086666477748310))) (node (node (lf 88253503491431971867082756) (lf 112159246712908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248493745) (lf 8265060181606887161914) (lf 17248493745) (lf 17248493745)) (node (lf 123709890896033) (lf 140752723378208) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 720660606801412122) (lf 155655)) (node (lf 6641602578041397330052) (lf 1144026463994478599) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750240546976) (lf 8043744288718243676218) (lf 140750240546976) (lf 140750240546976)) (node (lf 141302345375905) (lf 90166597746724) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1646745) (lf 3350935) (lf 1153018272636338212) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 8926462052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 981902373222563926) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 1044959920871243838) (lf 909387) (lf 909387))) (node (node (lf 3422724115) (lf 3408241) (lf 990899676335603772) (lf 3422724115)) (node (lf 132503030833297) (lf 963864884968865836) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 1135039055815114852) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1153035863212032012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805797005) (lf 1035923580733145134) (lf 10805797005) (lf 10805797005)) (node (lf 1405154423310975000) (lf 8486511175887282241582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311374549144) (lf 1022435872601735188) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023655) (lf 8117288049742616723476) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335435) (lf 3211553) (lf 1153040262198132762) (lf 1335435)) (node (lf 127005338427555) (lf 1144031962022789206) (lf 127005338427555) (lf 127005338427555)) (node (lf 6778626117) (lf 8855446063959214129210) (lf 6778626117) (lf 6778626117)) (node (lf 57731139018789) (lf 1022435873809694758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624369291) (lf 3539277) (lf 8560081975002093977638) (lf 13624369291)) (node (lf 1062946280693858444) (lf 1144040757645852679) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 8855473100950141190230) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 140752723771472) (lf 2056395) (lf 2056395))) (node (node (lf 3556941843) (lf 3187075) (lf 8560280146579838173246) (lf 3556941843)) (node (lf 1466515) (lf 1080958476085919788) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 1022398488668962828) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 8117243010447808053262) (lf 958515) (lf 958515))) (node (node (lf 4228128795) (lf 1035926877187244037) (lf 4228128795) (lf 4228128795)) (node (lf 33539064487963) (lf 9372080992216517935150) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369947) (lf 1130517865746268182) (lf 8389369947) (lf 8389369947)) (node (lf 2056411) (lf 7969822183543728963604) (lf 2056411) (lf 2056411)))) (node (node (node (lf 188423) (lf 3457325) (lf 1153018272367902752) (lf 188423)) (node (lf 11879653543) (lf 1135026961187028999) (lf 11879653543) (lf 11879653543)) (node (lf 15503794375) (lf 963882477154910284) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758734477) (lf 3342681) (lf 990888681219260464) (lf 13758734477)) (node (lf 105015240155279) (lf 6641611587432091074604) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1080983764853358682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 783720902088310828) (lf 1153042465382170712) (lf 3825410069)) (node (lf 101716973740197) (lf 9371756733043346669614) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1044959917515800588) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 738668408241160206) (lf 2023603) (lf 2023603))) (node (node (lf 516119) (lf 981886979388424197) (lf 516119) (lf 516119)) (node (lf 68723570810925) (lf 8265123228703135580212) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 1022431474957811738) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902529086) (lf 6493947550754970746902) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335897) (lf 3178809) (lf 1153029267484344352) (lf 335897)) (node (lf 12550774955) (lf 123153356161029) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1008918474770874444) (lf 7047094345) (lf 7047094345)) (node (lf 108807456308923179341512744) (lf 124809065988156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288604689) (lf 3359079) (lf 140749836877880) (lf 3288604689)) (node (lf 62125695672337) (lf 7896044227642150830124) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 123153356193888) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 7231862344203410636812) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959644179) (lf 1080958476085460999) (lf 3959644179) (lf 3959644179)) (node (lf 12416508055) (lf 9298077843139431333934) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1022438071222370318) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 8117540248023215046670) (lf 7852564533) (lf 7852564533))) (node (node (lf 87650737709102135901454371) (lf 1144016568994218042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 6510288929) (lf 1022421579755667488) (lf 6510288929) (lf 6510288929)) (node (lf 3195139) (lf 1153009475603660822) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 1153011674895384602) (lf 286731)) (node (lf 810742502202318980) (lf 1008923973335646294) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1597507) (lf 963872582892437562) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 1022431475628900388) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1006739467) (lf 3227973) (lf 855774093315112996) (lf 1006739467)) (node (lf 97318390292645) (lf 139646433263621) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 9298140915524447191126) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1022438074846249028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 3359091) (lf 990906273405468732) (lf 10134659219)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1144052852273938532) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 5534689832924518449166) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832328845) (lf 1135002772535476270) (lf 14832328845) (lf 14832328845)) (node (lf 11511308765289616048152) (lf 9371954891426951331886) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241869851) (lf 1022401787874983958) (lf 6241869851) (lf 6241869851)) (node (lf 66527500640313) (lf 8560027921910960783380) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597603) (lf 3178789) (lf 6789140497428692369440) (lf 1597603)) (node (lf 1384489) (lf 1008926172358901850) (lf 1384489) (lf 1384489)) (node (lf 109964384813188) (lf 1035930175722520634) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217707533) (lf 3260753) (lf 1153022670817132582) (lf 42334217707533)) (node (lf 26941189316623) (lf 1144046255673950320) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 9298239994716249522262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 140752723837016) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3416479) (lf 8117540277710028996676) (lf 12147957909)) (node (lf 31339638579237) (lf 8855473077860397006892) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973368853) (lf 1022407284762116108) (lf 5973368853) (lf 5973368853)) (node (lf 811091) (lf 7010456380421731205134) (lf 811091) (lf 811091))) (node (node (lf 270359) (lf 98964972961844) (lf 270359) (lf 270359)) (node (lf 94905178124558541550600218) (lf 9371783757939645825076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 140752723296278) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675347516) (lf 1044916484390223892) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1237127) (lf 3457327) (lf 8560118000500578123808) (lf 1237127)) (node (lf 12416524453) (lf 1144034160575987719) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 9298122895628379537484) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022438074040942648) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 1153025970023153712) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 9297942734051098345516) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 8855473103149164445786) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 5903633720499123699724) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 810742499986800684) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025317) (lf 8264979110216524578862) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1153018271159943182) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455625232) (lf 1008908580038639674) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423205656064065580) (lf 9298140896832749518900) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8523620439) (lf 1022438072027676698) (lf 8523620439) (lf 8523620439)) (node (lf 1148555360443678910) (lf 8559982887014198624278) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3309881) (lf 1153035864554209312) (lf 1187975)) (node (lf 11745452171) (lf 1135030260326170720) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1080976068271964236) (lf 14564270279) (lf 14564270279)) (node (lf 131957033582792) (lf 138003473989692) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10805715087) (lf 3178857) (lf 7969876246530466807864) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 837764096744439852) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396644407632368042000) (lf 1035951067651424352) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 7010555458514021908492) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107389979) (lf 1144008872278605868) (lf 6107389979) (lf 6107389979)) (node (lf 12819161239) (lf 963865984480493614) (lf 12819161239) (lf 12819161239)) (node (lf 6510288969) (lf 1022399588717477908) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 8338730055520019054755) (lf 1008918475643289676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 1080962874669400116) (lf 12819308721) (lf 12819308721)) (node (lf 53332555735073) (lf 1022431475360464928) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326211) (lf 855766396733718550) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 972862187813437466) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 981886980059775034) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3211591) (lf 8117423166527531106340) (lf 9597722763)) (node (lf 130304007577765) (lf 1080990361923141637) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 8855446079352376918102) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 1022435875957178438) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3539315) (lf 1044956066809086012) (lf 10403111059)) (node (lf 3959840787) (lf 9298140892434703007788) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 1144040757646000230) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1153002877996924942) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832279693) (lf 837768495663366196) (lf 14832279693) (lf 14832279693)) (node (lf 1515689) (lf 1135002771931299886) (lf 1515689) (lf 1515689)) (node (lf 1126020867820175514) (lf 1022408384944848918) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 113643491687329514818043960) (lf 6789194534027151147028) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3309861) (lf 6494001599448057430048) (lf 303109)) (node (lf 7046766631) (lf 1035947769988956250) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 1144016568390025274) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798886) (lf 1022431476434206768) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270128132100) (lf 3424597) (lf 1153042462026727462) (lf 9887797121270128132100)) (node (lf 91277957880799342247591950) (lf 139646433427461) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793849485) (lf 9372081014206750490710) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 140754334482524) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429642899) (lf 3539325) (lf 1153049061109858372) (lf 14429642899)) (node (lf 33538930286629) (lf 9372026947921477763116) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973254165) (lf 76972458213388) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 7010483402019495477262) (lf 2023669) (lf 2023669))) (node (node (lf 1812127759) (lf 1135006071070359604) (lf 1812127759) (lf 1812127759)) (node (lf 1126004372998078634) (lf 918833286741590068) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305051) (lf 1022408385213284378) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 8117423157731438084116) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 139271) (lf 3260721) (lf 140748226265120) (lf 139271)) (node (lf 15637881001) (lf 123152013983751) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 8486484170782192386124) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 138001460478012) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3490145) (lf 1153035865627951152) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8043591158634331406380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 1080983765390327898) (lf 16040730767) (lf 16040730767)) (node (lf 7584210991) (lf 1153006176397639692) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 963864887183458348) (lf 14563877015) (lf 14563877015)) (node (lf 1098979476296319140) (lf 837765196256067630) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 1022413881966198798) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 140747018305550) (lf 8389599349) (lf 8389599349))) (node (node (lf 1843361) (lf 1035930177937129530) (lf 1843361) (lf 1843361)) (node (lf 8523341883) (lf 8855446060660679245876) (lf 8523341883) (lf 8523341883)) (node (lf 745559) (lf 1022407286104293408) (lf 745559) (lf 745559)) (node (lf 141304358904033) (lf 6493974572352735019030) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1187973) (lf 3440955) (lf 8560280130087163756576) (lf 1187973)) (node (lf 26941055131661) (lf 1144037459110920199) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 8855473095452583051340) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 17181728828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456909) (lf 3309929) (lf 8560262128882793775160) (lf 11879456909)) (node (lf 132503030849705) (lf 8265060173910305767468) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432137) (lf 9298240000213807661152) (lf 14027432137) (lf 14027432137)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 837765197128482862) (lf 14698111123) (lf 14698111123)) (node (lf 1107989974287270054) (lf 8265123225404600696878) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120901657) (lf 1022413882368851988) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 1153006176934510612) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528357437477) (lf 1035940073541779532) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248542897) (lf 9372080995515052818484) (lf 17248542897) (lf 17248542897)) (node (lf 141302345474265) (lf 1022438072430329888) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 1153025968278323222) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 8117450182627737239578) (lf 1204359)) (node (lf 127004935774371) (lf 117655797940231) (lf 127004935774371) (lf 127004935774371)) (node (lf 8338874188302428700867) (lf 9298140900131284402234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022421580158320678) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3375437) (lf 1153029267752779812) (lf 10403045515)) (node (lf 1062946280693907620) (lf 1135033558256893957) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132727140427) (lf 1035945568885309526) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 3408249) (lf 8117450202418946539582) (lf 14161240211)) (node (lf 12148170915) (lf 1008900882584829996) (lf 12148170915) (lf 12148170915)) (node (lf 679955) (lf 9372081028500401651824) (lf 679955) (lf 679955)) (node (lf 9445818464106941382832) (lf 6789077437138304417806) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120956615032972) (lf 981883680853491719) (lf 120956615032972) (lf 120956615032972)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 124804636573718) (lf 6510321755) (lf 6510321755)) (node (lf 1007707) (lf 8560081965106489327636) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3309863) (lf 7010555469509138186272) (lf 1351813)) (node (lf 3825606697) (lf 119854821228551) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504384708614) (lf 1144016568390189114) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 140752723509296) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835723) (lf 3178841) (lf 1153022671488221232) (lf 112711552835723)) (node (lf 97318524510351) (lf 1144052852273938437) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1008926171352268890) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 6493893502061884063756) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 3441023) (lf 1153040265822011472) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 6862999539014284247086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711205908) (lf 1022425976460066828) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007219) (lf 8117288046444081840142) (lf 2007219) (lf 2007219))) (node (node (lf 221199) (lf 1144013269854748679) (lf 221199) (lf 221199)) (node (lf 9224227823600260169882) (lf 8265105214304626065460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218701) (lf 1022421579353014298) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 1153040261795479572) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 335877) (lf 3375413) (lf 1153025968949411872) (lf 335877)) (node (lf 3959791659) (lf 1035951066443415559) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 9371927886321861476428) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 124807857881148) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957263) (lf 3424613) (lf 855785088431390776) (lf 5435957263)) (node (lf 26941189365801) (lf 810742498980167724) (lf 26941189365801) (lf 26941189365801)) (node (lf 130855844003982) (lf 1144034160576233562) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194343) (lf 8117288045344570212364) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458905) (lf 94567060504620) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296204436) (lf 8043699246124900122670) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108004270019068054) (lf 1022424877082640398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 2885984291) (lf 1135009369605242938) (lf 2885984291) (lf 2885984291)) (node (lf 17114325179) (lf 1035926877187637300) (lf 17114325179) (lf 17114325179)) (node (lf 6510321753) (lf 1022418281220735008) (lf 6510321753) (lf 6510321753)) (node (lf 17249050849) (lf 7231844335302459260950) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1253521) (lf 3195197) (lf 6789194542823244169252) (lf 1253521)) (node (lf 33538393350181) (lf 126452897726564) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 1130517868430622782) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 3457387) (lf 972881979022753852) (lf 14027202705)) (node (lf 11879686313) (lf 9298077842039919706156) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 9372081019704308629600) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 972854491232043020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073868947) (lf 981880385338818606) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989973884518550) (lf 981880384332185646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509721) (lf 1022421578950361108) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 720657308266528788) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 1135019265209892940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248493729) (lf 918836585276473402) (lf 17248493729) (lf 17248493729)) (node (lf 141302345474209) (lf 140754333990944) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260681) (lf 1153030366324899862) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23cc5fa85b1244a24cc495890d127623b449c87b90e5a26c23dcc6c917de1b545f186170f421a6434887c707a20f545a182f10f720b4a4d8c9ad15be23cc5fa83d724622f0c4d8877717d21dbc349869108a248ac8eb8648a4571b2434b86930d22114426c864308f619e24d8c9ad15be1b245f788f317ea1b543d087c7135a2b7c5f1875f0c2e1b3c5dc87a1127224fc49d89231256244c91287350a2e26c28abc90d11d926c634b86950b3a16a42c98bcc935b1e8435783c5135a24ec49587610f5d26b612f83c50f421a5443988f317ea0f5c1d7816522ad23ce05686950d221e0c1f187ca8f73084411591ef17d102b69158bf5015a17645e640ada4562fd405687b90d2e1a543ef8bd90b9e164c2908bc2815b48ac34b869517e602b456f86c90fc648c45e185210b6e164a451c93910e614763ce87c70e5a0eaa056d22b17ea0ed45d6825f078a48b49128931124622dc499890d1146238435789b1135a1d8491986870d0a1b5436c8bef0d8e2ee45f18427095a18a431784b101ca119c11e81f3015a19ac47988f71232235445688010fda13cc03685730a76147428f8014a46724ac49d887324562fd41da8bad0f3a48cc39683d7075548ce49c922b17ea0ed45d6879d07ae1f1a918d22b245f176c5fa522da4562fd491685210bb62f0a916c6970b3a1a542c9522b8d2a1a441f18670a453460c49552278df60b7416952258f421abc3d6875f17c5488e351874d0b31488624a86aca3e31ea4136832323e1487e36287dd0f79487624584c4a3ef11dc04551518f52453c1de915106520cac8fb517f8f521efc3e0873f22fd1ffe3ff806ca29f1ea4355827104e6453a90dc82910d72464435486f91aa21ba90cc6410ce9485e3638716876f1d1c1db52158dca1c7247fc8ff0d1d484e37087c8a4031b2424a9200a42316d43df873d0b2547d63c087c8925b1ea43a88329065647d42cd47f18fe224b23fbc7f712561eba907c7a904da0f741dd520d8fb62fd2905c4f90c1547fe36780c70545232649d88c8a38f11448a548d787b61ea419183b88fe71fcc46b45858702160616e84028ac716040438584876b0ed45fa85630ba62f622b1c3b517ea158c139827104da1aac35087a9136626bc2ec85db22ae2f345e1817f0062112c27184d90a0603521dac5630d421ea41da8bcd07be1f3c3e68781178617248ff43b58ac609cc13886ab0d421ea44d989af229a0ed433845638ac6471c24a8bcca38f48342eb8bc28ac748345e185630bae2f322b1c7a9241e471c2b18bf50f521d1490551c78ac6471a907c17d0b3548362b18bf50f021ea4376920b87be1f3a8ffc7db17b1158e8ff87a906460efc2ec817d179915762b187450ab9480637186aca3ff48048ff5209892e124c01852018bb62f0c1e887a9136626bc2ec85d3179a2f6424a818102fe14848f585930b3a16d42d98bf317721d8435f9201240a2fa4903c79d0f5a2144901520588a21e1432484e309b20b3c07980d4a4071e743bb86d90f8d48063ce86e90dc62fa45f7877723b621443d6463d8c3218f28ffc7a922af17642ed8bcd22ae2f0a8fec61f0dd211443c28648a3f71afc3dac7610f6947e630f8623045907660ec8399080d23ee3fb88fb0d1d23463f988d0919724bc46551f7893647d624c8030a3e712442468030a3e30f741db51ef8c9a18da8f6c8eb127d47ae3108623006147a649991e7921a228a8f2c5bf0d961f028f1c6fb23c324b44978906a3bf454c48251dd8d6e474c37d884b127624128edc6d523b31e743e34851a38624e23fac7f510a1475e3bb822317d1473619191cc91d7248c47551d584c20ad28e9c25b05c20ad28e8c6a10d3a0eda8e7c68f119e243447f51cd8d421a741ed83b6a3970c1414f51c9818e0a928e3c6ed17e9471646491c3927624aa427c90d109d4706427890d128146fe0878130a37b0e348ddc06d10da1ffe48187fe8c7f0c9c3a9811b06f10b16028863f058a08b21afc03f048a07a4105435586aa1cfc1af51b99252209a8dbc5210b29044e08a81130ea5017e031805f012202c28dac31d076d46ce3c48138a3630c6c1bc514b8f0e452a8d7c7470ea2156a8d6c03d02b6022a8d5c1e9041146a6028826304ca08b28d3d1a10d5a1e9c0c151a5848e091414f51a388d611b426251a18f52099c356519f8dd2122c356502b846608e4815519d80a20924045519b847e0e1a000c00f000208ec0fe51999252214a8cbc05308e2022a8cac3f307de411a8c9c47b0e1e19da8c8c3f107f60ffc8674831925220c28c7c011000a000403684370ff222564938894a31b141c045518b8dde0f943e5518988f6022a8c3c67d0d061cd41d58913124621da8b6c7a722d9461637884e2a30724ec439514da29a166a8c0c6cd0545458630b87670d7a45828bfc699076d45f618e835ca2f71e243a95179880607c416e8286a2ef1e9c2478598a2eb1e8c365848f0f861cf42cc517382de0eca8b8c1d1040a022a8b7c7a70a4245b624a8592a2d71e9c8ab51698ec61b041e387aea2cf24f443ac92f10e945962de8592a2c70c441d5516183f618ba8afc5d31a254576136915b864645663d483b6a2af1254290859aa2ab1e7c0b783aea2a724ec49c51518b321d441de514f8b32453629385290061452e30f86eb04561922338c7830f9d19be33780890ce1) (ReplayFast.packedGroup 6 0x24be20a845292531bb43e449278ad61e42491c6e924092486019926692371e9c4d64919809a4a7a48bd27f1361245617091dc921f1e9c8a6467f8cfe461a486c7a724210ede3d283b692171e848b949038c324a42480c7a1220523fe30c925891fb1b2493942c180a20b021d7c7a1075d23e636b91d291eb1b3c8e448e787e2465231dc6190c7518e630c86388c53185c314412b806a04aa31ac6190c6907fe01b81fe840300dc10041fd806e07f2214c039085102d601980b4816f00cc05b40b1806602c2059c033016502e601980b88267011c09940cf808a033a10bc049042d08660248218842b012410a421b8092086a21cc04b087110ee025843a886f012c21b443f809610fa21ec04b087918de30c863691bb24bc46e482d927620b20f3c93b03cd236649d88e68fd7240c3f54835920620d2405c903101522be48188f490af240c42b4899920622ba447c90311311fa648c87e891132464447483d923220f240bc919102d2196444886490932224424441391b2104a45dc8d91175229646c88a491ef243447f48df921a242a46ac923124121864918860916f248c45b48939246237a443c8871125231e44388f89167221c463489d910e22ca445c88711391df646a877c910b235447b487f91aa221242cc8d510b120fe46a883e906f235441b4801925220023f3c9290fcd2176494887e8fcb249c3f24839924e20e23bec91b0ef91cd648b873490b7245439a482d921e1cd2347c9010d1d200e47e868e8827222c209431990ba0c62400c85b0631079e41681e680db200c03647fb900201b23fcc7fb00d91fbe3fc806c802b1fbc00a47eb8fd600523f6c7ed00291fa63f480148fcf1f9c00a52a5884e1aec3b284b101560a94951c1f10c5d47be369861923dd0eae3d083aa87671e841d943ad8f420eb21d8c7a107611eb63cd87ac8f671e6c3d945918f3e1642315c6170c5518b630b862c8c5f185c31749438d92250a942c62125091b863d286e0a4c3187c930528389f64a0a919c6c72465487e3d1921ea4271e9490951f58f4a47d28d9c04f23650b1612382c4a37f00f48df51e58f4647928dbc7a7236d46d63d491b4a35709148d5519384ae464a8c5c7a5231508b6028822c88a7014c22947cb8f4a1f2a3e6c7a50f991f263d287c88f9f1e943e746718f4a19c2104c03f0411165e3d385968b2b1e9c2ca43bf8f520efa2cdc7a70b35164e3d385928b331e9c2cc51758b7245d23dfc7a30f7d07be31181ee883f188420f46498c3e192209cc04f0271035602680d4819300ec0644131807a04c2323c61f0c8d191630f86448c87187c3214207807e081a107c03f041d082e01f820a841b00fc106442d808210b2218c041086110be020842e8867010421943b98f520ee21ddc7a907750ef63d483bca2d31e6c8b447c38f461f0a3e0c7a30f811ef63d187bc8f771e8c3dd528b8f364a2a940c03f2501488e3d39222a3f301448fc52a1850609fc77547e58fca005294fc0d50142028c356529d80da04ac40a87faa537114c310841b0ea54a66352827304e21d4c94bc5230a4a00c294ac6a50d4602a48f552938342066c04c80c8a5231b6431b42d5809a014416a528f8d7a07ec143528d8ba61764660528b8f3e1e74670528980a61572943c6230d4a082c1504943860e250a942c46f08ea107a941c6e30916137a940c0730042082a93fc04f00a20dfa919c6e309f61c724a1c6e3246521f643e888912851fde3cd87f6a4fb454c46d527b84c249e61ea86dd11471e6c4515277828e46f293ac75f0d72185c3cd88db10be24ac31783450a721eca8e1c75f0d721ebe3cd87aea2c7218c423c90d108d1ec63cd87b0a20709848b150fd8dc6140438e48a38f5e470c4514873a206189c87e47f78fee21ca939c305054d250e4a19202a2fb00f401f917ca4e30cfc470c8e1121a218a937c8df12462112936c4652495212e49d884aa4d707ec7045269846238aa925d24b00d9499e036924b01714996213909e8dc31b843e552638dc6140438b52618dbe191292fc6e505f61c6292ec32306ed496e48688e0a4b31b6431a47fd92321ff4036525789e648b6916806ca45f01b491781fca4ab237c491893093af055404542c1858208b240fc927103d244649789110e6926a64eb83c3135120564948814a33316a46354807900e4664177525387862baa928cae3249f0f0c578524d80da02c4925d23f0ff5492641481cea48f16c46295245a48a167c2d28c68a48b33042d58c5ca37346e440345138a26022a921c7671227248c48987349023249c4085241915648fe4948806a47b058407d808aa4770f141e1894aa47303f40455237811603f4206523589f6171a919c5050e3948c652a8a59011548be41887faa45b1ff448c88aca4570c1c0454833923220ca912ca91152a022a8ebc0f3011545960b1808a975b0c2c184808a875f097c1e283ae93630dfc1bb811702aa04e24d6d2230b321ab4294852704d20994018493986560ca48f947b990fa222446943b58f4a1dfc37387ca815b02b41da8bac876f0edc3e540ad815a1ee45f989390b7a2f32056c6970d2a24e45e689ad178602b434885930e8a1f2491749ad92722f343dc8bf30d2e1a542909164927302b434a86910bae2f0c8fa88f38bb22fd2476c0ff01151f1e444887c8f7326b456f86cf1772)) (q (ReplayFast.packedGroup 6 0x1e42a32c22d06ed518ea1d862aa8c3038c17480b1247e214aa2fd43b0f2151763c892db0c6914be8ec868907550d0643088d512260d042978794a8b71e4ca2cc8d51211515e3c7853a90b723dc42d53a7a74e4762a2ad25b119d514e31484ad28a32294471544f866220b2a26c4770865512e18d8752a893097c1d554478c960b7437d54458f0e1d4aa14c6d50ee21964a1491d8a43b13e490e52d7928224fc92d88d50c561e4c0f892d68e8f1d1c1ab5431a8622502a21c62b2883237448353bfa77e24faa1fc6590c5650ec3c9543d8cb218a2a1dc8dd123d50e68a991d8a86f0c840968358a86b0a9c151820304d200c2a19c64d0c5150c646f86faa85f1d8c1e187aea85b1084951542b8c664522a14d1df0df1509e2d694258ec21eb2a11d15f19d95086a10859f0b5a2c5aa10cb0f0b4e2c8208cc11b02321d4aa00c48b0de25002a0fc6eb05a55076a0987eea7d7055c9f5541b8d221a7c26444cf899e1a5c26344b7898612dc3565419865209c41de541782560e1c437881aa82b18cc10b54139072085415480d4a8231a6435584caa81f0d34098540d8bee17d438e44e19116209226dc4db09c1216637387ce85d71fec42c82eaa817222c21b540981fe1452a03c4bd0a294c862dd9320a80b1a4434f84caa80715c42b48b0aa8031b3c9b253ff8c9a32a28f1c6b323c54ff622e87fca7f71e1c375822b0c894fe634b86ab053d4fde366837d8ed61f0a1bac37d0e8e0dd29fac25708fa19e29f9c48b09954f1e07693c6a7e317d42c153ef80d2019403581fd106e206c40693ed8256003405853eb8aaa04e29f4c36906c21d4a9f3c36d0ea54f9641b880ca7c720cc9f0c80901613e0629a8f80a7bf08049eec219107220ba9edc1dd04314f6604780cea7af1d3c3a1837a8a3b1e849ea88f710f2250428e53d58e521cc49e9d1d922cf459c1d553d1849a082a8f1d1e30f594f3e9049394a79b093c10453cb8ec216b43d851f7808247da9e4c4650be203a492b53c7812e03229e2c48b2787170497d53c18b5a169c65d53bf91aa1e4a9dec6dd16ed4eee33d91d8a7731e549dbc82d12394ed692a8628a7671b7413088a2a763119475248b1910a22c29d7ce971c4e18cc75653ad8d824eae3b087aea3db4a5c2af48ff8eee480c8f688fea7531704262492f88d624ba9d3c8d5127d4e960ee81fca7470a5410453a19b160cf4709539f8d721b04583539d8f520c8c8bd539b8a3214fa9ccc6e9045219229cbc12b102a20829cac6e90d594e4e0db8f36a72311448a58b7ca5831d84960538f8d764d6a9c6c80b10314e2e24184b0a7134a648ac538784560dfa920c0e509ea490405a5385822e04e29c1c26122a94e0636687bca6ff0c8c1ed9158a6fb1ba43c284510c854dee0fd87670c554de61e18900a6ef0f6c9bac391080d4746325862a876f1f541ef91d1076e1ef29b9c77312254dc63b587bca6df0c94116536d87a60984485536b87a6098446987c712154da613182a2a6cf072c201536584c61ab29b1c78312514d860b783b0a6bf07ec19f4afb8d7e2bea9aec6b90d822c9a9adc4270c5d1f3637687cca6b313e424593038dd24c0a9a4c7630d824d229abc09700610f9637783e4a6ab1b043d653538dba2e6a1eec3dd26814d461ee934f85e210229a6c56b0a754d2e18e83bc95f71b0457d5349878e1eca9a3c31d07714d1613983baa687192c322534184da46d299fc0c70d9e098c17882a2a67b220440b812aa67720b449553398e5e23da99bc089010a162a99ac6ed0f954cce3ab92a8a45b119c91653318d560a8a1dbc6910d320eda8e8c7370e7e47443e5532f8dda1f3a996c07f0a294cae18e8358a6530fdc3e743e587ca1f3a993c8150ff14c9603f858aa6471a043d65321891e4bea98fc17d26294c7612f831107614c6e36687c2a633146429d531784ce456298ac48f0b761662989c8b711aa244c29f83310f2948b691684f0a6231fc43d6530f8d721d7c3d6530d8d9617143e1530b818e1332984c26723694c1e101829ea4b3123c92c530589f216cc307530388a21362980c41908594bfe3bf86e70f914bf61ee92bca5f71b3c06384caa5f31da448952f78c964bd62b3879090a321443d752f382fa4542978c8bb12694bbe18883c325db1ebc91483aca5d71aec2b487650a3216ac974c4270a7612b495bd1e7117116fe2df92b6a5cf11f432152e58c92190c971c24b0cf14b8608b91b28c13170c30452df83ae184296ec91909b94b6e46c891ca5b311f489c52d787020d5a96ac09f01a94b4e3f8891ea5a3058c2c552cf8eb2193c3c952cd84ce0ef2965c7fb107e0852964c8590ff54b1e83d90750f1e4142176c7fb10b20bb2962c64f135b1aec4d652c3a38a1eca960c6c10f654afe2e08612a57b09b48ac52bb8b76131295cc133103e1fba95bc6cb0f754ad627c848b09b10be617c82f501154ace1f286ef0f994ac618883b2a55f16ec8a352ad8c524aae29d88bb11c54aa62d792a78d7e1eb294fc7812315484624a9210a52312542da8592a4e7171436587c0a4cf10d431a52598b66164a908c5b70b2548167a181ad1e5547763c08928a3a708fc8de51c9849a083a8cac2550ce5461e18182ff011545ce3ad85710f2145363fd885905dd440e35f85af240d26c62908592935b109c314493b84c20eca26dc69f09b5) (q (ReplayFast.packedGroup 6 0x1cec3e185c50c4210c46f58de30f7a1d3c13a87ab0fba0f3c63b88811106543440b885706ba0d64095829529ee0fcc03380611bb637646f382ad05d12036366873b0f861a943de819508020a8a1e6cd9f0d9a1cec3e186a50f7a09d43d5880d10fe0f34a8782a505464f44200832d28c9543e0c781951b610f3640488171b3e1b3439d87bd0f861eaca878195032e378c6b88105079a377ca88c339028e04aa1e6cde3101a21fc13a83f3079a0e946f3550faa22203443f8d9f0d9a1cec3de8d2d07fe543aa88c80d10fe1b3439d86a50f7a02ac15183fd2a1f1b3435282a3054a4f44196873b0e9e367c3e182750f560d640c99465879e378a63ec4790b1531de30f8c77084e31f463cc64d18f131de32c864f084e31da6cfc6cd0e761ef4a328d9eaa1b187c5f0cbdf17c6194c5f054fb90d20e1aa32c74f0c3e1d0c31183fd05e20bfc1fb9464a9e31b343ee87bca9db53b4748845f1d4949a6a7892691c25539619e93a4a99b1c443374d9f8d9a1cec3e185c50c4210c42e186a52a0e1ef430f82750f560a8c14f818f0176065ca7b8d9f0fba19ba99ec14d028a361a6cfd4cd1b3e5364a7d94e51ca2362c127933ca9f704ec0a6813f028a361c6b7858b27ce11e4a7054e5a9ca53ec6bc8d811aea35dca5184630092039c19687fd11020f3aa7dd33d01120214127858b1c8e14dc726533d8c46082c19694fb267a04140818d8ea9f7013c8f58101267953de35295070e9a1d3c39d805106be47ac1ac83670241367ea728e731c6639146de8d7d1cb6090407394a3028a0414231832d025620643ff8049008e38741b38d9ea99b1d3c311873b07020d64105928106be0224042822f23d6162c08094cd1afa396c29b8e66a99b052c1c094e52a1a543c19c94f7299a35dc024846901ce453437994f529f5543e1e7888110d6205c1c7812b0f1e361aa86c14b29ca38f47488d8b1c563ab40738339025601242309326aa1703b4a84c09701a9541e01f803b05494cf699e83cea9fb1a943a786230e760a8c14f921329f954163ff878f10da0e3aa81c0e12a03024405853d18c464f42a7fc15d0b1553f61ac820aa9f7539430f866f029e53dc02494fb1b0a362c6bb846701d61bdc8a654fb867214dc72d54cd9c9a399c19c8d86a7ff187c65693ff19452fbe30f878f29992fa65f78be8a9f353e46be83371ae553e619c833b1c1153de70e83391ae953d62fd9406a9e7398c2f88e66a9e308f411b8e00a9df00e401b8e0ca9db119c2318e8aa45f077491754eb81c203a46a054e98ffa1fe440493ed902a4fb2a73c4c10861539601a80391b01538e01a929ca9c31a6c35184d8a9bf0d34a5154dd9d4a17c475654db809201146aa54ad8dee52b2a6cd4d91c7a08cc71554d9848208dc70b4a5f8092297c71554d7a9ae37cc2f28deea9af17a42f38e9ea9ab361c2f88d84a9a7058c237858aa9a30abc6b454cf8c3e327c6548659194d50a635894289aff35fc29b8e7aa99b2fa45f18bef8c9a2fbaa51c6232945532e727878f1d5533b6a658ce30cb233b2a65c64f0ca63392a64d18310bd531e7258e47094e34d2a62c6271bd5530e02580471b455306073914ca97f1d0c3a6855ea97b3ae4757878f1ca552eea5d85f10bde3aaaa5dcea30bda3a7aa5cc623296f094410552ad8d76109c95654b59d2614dc75754b39bd614dc6f954b18c4210ba943c077010203e407f9286a95f22143fd54ad855e0baaa55ceaf1d4e17c46fe44b9897211cc2165213807a484aa54c64d14cb384c6c5833b1ca12976239842e93df187c03e807b007619cc351861f0082297452a8a63099a19344f78eb11a8e12ac7484a5f8c3e295c52f864d14c9501e07c9406a5934b2417454a786be0b4aa52c7430e9e187c311808502c608b41bd54a3849e082aa50c2470459484e088809923d51f463e89212a93f05ec0bb8030a93b1b543b891d8a43311c490c43b5808e0ed479542d78d221a6416b43b580923d2c0258f5f076a0d9c7a9949d27ce3da4a50847108d63db4a4f8f5ca94301247a5804b1ebe526c7ae92191eda527e5448f490a6e0d4c78b549d80963d7ca4e93e71ed15276a4c8f1700963d7c29b8f5d08d6012ca4d8f5ea433092c90c4a898f1e189c544549b882a10ba1dac04b1ebe0ed49f3c1570aaa263623785868ab3125426f441b8aae15643a943b580923d2c0258f5f1ada35ac1da85570ab24f9a1dacf6900923d2c0258f5f083619047b6836f06ce08ac7ad83b51ea61e3c4c683d91575106e0248f4b00963d7c6b68d6b08360dbc1b983670c7e04e220dc08708a6106c1b993e6a93305448df549783d2081aa4ac24704aa191aa49c3230f0e0de2194c32904e24562a48c6cf054950f63ac943c88571b1c284842b0991523e2038715080545460be85bb22a1523607792d4a9171c3438286ac925b1d4449654898d5609c4139890ea8a7109ca295487860a1c62a42c48b09f64c0aa41c48f0b255206127820ea3a31c7c0f891d0a8ff1b149b84721975a1c7e39086910e3d51f6363850b0e2d51ee0a98138a8f347142c85267a4ce1362a3bc7ad25a61e42a3ac6350f2210d42b3855aa8b3516437c5473886a139426c547191b224aaa37c93311be1be2496c59b093624b2a36c4510f0a156a924c7fd249151ae32c8790a8d30cdc315519f8c3e467aa33c93f11aa) (ReplayFast.packedGroup 6 0x584c32c87712c2a1e440a7952310da466ab0bc6e309bd585632c93bfa77e5272b09c6d50d62527432c9430ac23096c94752278dd64fec115864b244d57be372826305e61b24169835f053d1a26289892b0d1257bab07c26722b5583613186c90d594f1627c93c4ac1716dc979490d8a4249622dac5b50f821a5c486545ba8b61beab01c3c12c0558261e3825b05c245a4b03d28f10a3212449b451390a24762288c5110a255816a17922926f1512618883c12891580e188825f075621e443b884710c21d9c0fd928f067e580616e838108094f3e30f93cea7131ea49c449238c3e248a9f2c23127c954a611b95288693056c1a454fd8d2653f2001c04b000553de34994f6a82f051ca0b53c9829a4f2294cc7a925314a6e029929aabb3053caec53198ec24c62a22d1f928894f5634293d4abff1f7c8f249158dae2452ae3c4732b8d48e60279238ab5f0e44ad742d984a60b62a99c1472a6554c60719530aa7f118ca9f40b581be02d2a72c23129c927be34989eea82b08dca0a55fd88fa19d2afdc2570ced4b3e3b992ce83cf18740f355f988ea161a209c61b082557de12895dcabeb0544aa7552f84a254baaa2c4752a894e9611893a48857123421552878d264a1aa1ec6b12879367e3498d9ea94b055ca52540f82b6503a9ccc78727314f6606c93d8a74709349d14afb8d662bea9aec6b326b9240e3bb89028583091c160524781da491a1dac0450769526e235949aab8311d4a5848598efe21628d5c03f23550c8619095c0927347cc49c8175077957ce1799368abe31f1c49b87b0abdf460c1d555ed8b8a1f02af5c7b9076119ee33d868327a557a63c38648abcf11f42c5516584a64592af2c24d040d578e23d871304aa19e2af0c46501d61fbaaefc4790b0d577623b8674abb71bc496a55d98f1e0e32323c7850c8d575e02381430ff957560ee81feaba70a5c18655d18d921c6aae7c0f125a9573635086ab09c546e68dc81ceab970944ae58275041200bcaa055cba47e0944034806508aa4fb405c832d093a082c017842cab931a44350829eab8f010407c84bb0116008c21655c590ae20aaac3c0f92b0d462625d955e814f09548c440a5814e029435655c381fe0954389830cab830c7c01855bf8dc6122c36386ac82ff243c0bf8030ab7b1afc24185a9095948e60a99238ab7717141be51a1a59a4684adcc17902ea47aaadbc2c92b6b03c448c53198b624c62ad9c5710b5a1e54395853aab63478437e55af86360d5a16cc24f05390b4616c86a105a156b636b82b8ab57186436988faab532e3c8a58cf2ab4f1efc3e0876b015956968da876b0d321f0aad1c26305e20b5c15155a187c20de2acfc32307b64c5aacec153027214a42c944c7a936131aacdc93324b618baa19c6b1286556663a28378ab2f0e448d855958e7e0de2ac9c6c704aa1c4c8fb84c4ab231acca1746e18fb21b82ac7c7ff2b1b230c2bd558b885a557c20b84d8ab1348fcaad558789760322ac2c09d08a5560e2549581811e0364059429385261ab2abfc4112aad55f60ee8214aaf700e422f87feaaf311bc045557780964922abac80f2ae722742775571911601b2ab7c7ef112a10f2ab6c49d016555ae048955caad3127421647078e0e19e2153c5f902c2162a14ec29d0d320a9a270c13309c210eaab3c7870ce954ee0b0953aa88b00ac1168327288955962088436aac7058cab0c47d0b0d006600f801908e648e2aafc41508d610b2aaec0e5094e02caaadc091016555663c0932eaaaf116421b555584ae022aaa9c1190271554641381ceaa9f043c09c554d84a2465a9fec04b27f9552e00c801f01150d3e00b801d01150d1e1a783470ea54fb691f93ecaa9312ac0595547882e10b2aa2c4c10859550e12b8674869304c41a483510ea5027637486448137026c04e86acaa8311dc2175497848a525aa9fc4110c6610e205ac08f094e02d2a9ec157270954ee01d80f5011554e626984d70d5954de23c86010a29542626d848b09b25014923c6f12a114916a9b92450b5a491aa9bc5a724890b2615f82c90d5954d607c84b5013a03229f2c0b727ca4e92a99c105067604aaa98c281016954be23b8678aa5b0124a95c7fb10de0e1aa94c04908ba18cc3fd9527907e0862a92c42f005a04c2447c22d004e0352001c88f0ffe000c21b518981fe4622a91c03908c21ffaa90c76b0415547e6ba86331b0554762a78dacaa3746941608378aa33179c7565517813e47aaa8ac4271d21544e6e585f11b8d367e3528d9eaa1f013c02893d6a9f317c472654e3a9f23814722833d1af152ce06d8d62a8cb1154a7a94ec9b3f0a949e882a290ff1bdc6f7480d9ae205246f943cd8d9a1cec3de87c30e861d34352861f0c4209d42e285c30862367c1e6880d1bd621fc0cb82a5054634b4a6693d1110637ec1a68def1bbe1c54a04847908da37cc6f6855b0f1e15249ff487f9b3e20346f183cd0d9a1cec3e185c30b8a1ef46b8946510fe0cb419e83391bae528c6ef54658c4210c46f586a504ea063c1518d2d110637bc38a940908f252ca441c4a701ca02e243fcd9f101a35c4366873b0f86171431084311bd61ef4352861f1b62066408280bb10fe37ec337870f299a37bc14f8ddb08be53dc12880eb1bb219d4024823308fa37cc0a494e290ff20340cc80bb1b3e35c46d881050d9a)))) (q (q (ReplayFast.packedGroup 6 0x4f52b98c6dd23b15cbe36e8b8cae5b0914116572b8daa1acc28957298cb250f42998790a87350e4495572786be0a729ead3d50e6a244c3e3893f0a5d4f5634593d4ae4b521465d55a999e61144ad457238b4e1eb2af8d5f112015c867ab81b320ad5c7e88a91090a6e3ec2b8ecb230bb22c3ab8dcc150bb230b2b06c6e52c195c6623a858aae2f1b1c020803b2e1d02960528182ae2b05f49a357138ad64452af6ccc10d9657b466040c589f60312b88d67d25054fce36384fb27e5515e3ad9457259d5c3e27d970d891613228d0c4fb09164bea49cc31d04ce468447a820312715c2e055829cae131eb498786bf18c15c1e0b7966aae0b0844b5e52bdad0213321f5c3eb25795c0e18d812f072a0d62b80c6e70c855bfe3ba96fda76e249a9b2c6cd079a4d92b7dc47508655be69be8cbaadef05bc39856f38b5615c43ad969d0cb25bcc92d872b124a1e42b7ac927177d5bce3ad842725565a72a9bd53708f24c92b78c29d2ddf065c1aa56ed8a165baab44c5192d115a66b4c8932add7123c9e156e98f2214cc31456e7826e14940905457935a109ca2b56e58f0e0dda9b9c61926e51e2e45b87610f36185c4d6842712261e2c29d40c589161b8c36384d92506526c06284c8a5331e2494c40c5817e031406a56e38b62169c62f5679899659e426656e18d461d4ab6fc4692b1d5b762db96acadb72e0c1158cd4adb31ba432156d7825e553ab6ac4e50c15511e0f8935a844f089ca23452b8b4e14aab69c6f109bd35fe6bf8e82ada32cb43268b34ad9f051c29f42bb8092011415d56ab884e5aaab66c7910a5a50f2b65c64b27f55b2602880530c9152263699488ad8f194c49356c5a7ce1362951c42725460d52b61c1a92cd55b060f4837aad7f07a411656bd8da6194c3b98636ad77139497d51b78b6e05f48db56b98f36185cb16882d03c207f2b5bc10502555ad601a80390a855ace32987730f252d4e5a5937d16a5141e2838527085d5a3e30c968ead6320fc3f656af82ca5ab2b17c3252c5d5ab624a8596accf1d9435a966713595aae2a1938b024602ac0cc46f5884e1d9430b84830b4a1ad492d91e711ee26b437a84acad53126c24c83210062080c1ab56a78a6e41c2b52c6bd0c515046063941123fd5146a28938aad4746ac1aa56a18a421d4a9c5c5a527155a7e1938030924f1d6c49356218de21254b14826b2c4159663ad9658a69b14649a652218de24882b4ec427287958fe1158376ab774fecb1f914a9def1b2cadd49278eea249a77acef7094a3bd2b4dc087010a19e2b4cc84705155a5e35b81fb0cb250fc315872d24e15a56a1e9693a8821be2b48c0ab0246067aaf5d5eb2cd55a3e3bd8912ad1b213c46f82b526871bec1089342ad174f9c26d568584220e041bb51cf8ca6340a7f2c5c1018e3ea47f247318a361b5c13087a10d6a59ac8e787290e625a12b44c56b0a7d5a1e0888130ad0b1e8446688d312261f1c34583b286831d6c1a0568388ea10b2b35c5a52cd543be0a4958e9f53074c0978f6e9f4b43bc7d28fa8a39f169424191ce9fcb1b3c35094052922541c102918c9e833d040e28fe4ad031a5c35582a49a37122c68d44c7899e11ac263567f807e00ec14e4671830604440d043ed8dde0fb4338567d818602f406a567b88fe23da250c4a10df959e6283842e98e71ad43588c72acef13e49f95675805a060a879c0c3099d3be687984a71df159ce2d29454ace303dc06451cfa39e59aa7efc20305493ce679c81c51fbd3f867f081c51e7943be7d485350a7243ba79acf3f038a3f8a78fcf1f1e693f6610283549f4b3e942998fa69e6b3f640e28f349e3f06bc0d98f1e9edf170406381a09e233dbc0e28f109e3b06cc78e54898ca61bea68dc4f909bd24b6a44892d0779344668d8d079a0e193c688566f8cb23452b36c5391f6951563b2842728aa59ae28d966aa54b496c8f392a4a87f1ac4a1f566b89061642b34c6b10cb2599ca1e565f8b4a597ab33d4410df5599641688daa8ab515431756638d22598634f84c4882f105c218565f8eca1ac432c851b084e120c31494550b21597636b86fa8feb068407b92928d1f06fc34787f5057155ceab9806cacb716dc8db56598eea15ac3ca565782ba04c2b2ac053089e00c2b29c24904594b9e2c3898d25cd5946227855aac9f473c2c8564d8c9a3462b25d44126f5236646c8904a5bb1a8435286ab25b959260ab8138a83f08aca0f53878f0e4e1ab10d6210b2543d63298d049f5343d47d4853721e114ae28d8590883b10742955647a2b61a8433852db8ee61b4c329863725b61e4ab22c6b70515590e26784cb008247cab20c79f0a362442b1fc25708e219e2b1ec3052c771b2438e5639a1360a1478247478e6e1d1a983c265260d5806b0996012c2958de92d88df0c5609fc37d56358636080cb17563382aa04e2b18c22b0f0e4fec1bb864b07021e4aa23c6eb05a6511c322562f84d608940f7562d8d721d7c315562b8b6e58a6293949f0b2a165c2949627893600c2293c5270932164ab12c48f018e588e36784ccac431d34356561f863a4b328c6c50d23195876358865924b6237ca1e84a50df1586eb0d87510b254fe61aa93f9053a062c2cc5619ac26527417182e5128258644278049008a0af2b0dc5970b261cf429383570406527ab0cd49d1282496ca1e893f11aa) (q (ReplayFast.packedGroup 6 0x23548a996312406176c64a4747875220dc3b8875b0e8e2f562ed8c090d122efa3a3c59d2ede20dc00a89d307730e4418d87370e8a1e1c3a383592dae0dd40f48245045a12542cc8185080e0ee420149d387220c6c41b801524fe565c1bb96d72a9e0d5401f82032c5127463ad8577070a1e524e7c5272c4e164a4e6c211120520de00a9785106d126e0bd849b0b3520de642801507521dc43d3875b17aa274c4e689d1139e405c5d588370b762ff435f9755126624c449588df11aa454c97b83d9169e12548b5817b02ee06240c791eb238e309436c977b036a309c17d960d08062bac1c083c70f2a1e4c81e8ed90aee15d412080e305d94bde90391d9184a1b74228914b169d240e327890297ab321400a852107521dc43ad83d70d12405c8b785bb176a1afcbaa920712622f5446a9285a6fa4bdca3650178f120054bb7831b07220ddc41b916b0312063420384032d460c143f14837a2de00521d4c0152ede0ea4bc28c2c87535dbc41b8c9d0ac60ea43cd875b250a2f741e183110f62405c49852858ad614643cd875b065a33ac9878931116e235480b853f2cb2249c18b92798cc2505a65dc243282d20de3ad83a92ede20dc5ee83c30f6224ac4988311002a1e6c65d8b2322de16ec63586bf2eca2e3c13182f1283e33cc30c877306820e0420284030fc606548adc6c9054532ee8c183110786097cb9e83b0906f1e2400a83a92ede1d6c18d839106ee33ac35c930f1266496c41b8b2322de16ec635969d26b633e40f896ef11f920de675930f1256460c13a883722d50ea6bb785b118d632142b18c9d07522f7418883c31df61e6c80b887712620eac8b483d31975405e3ba856b0a321d6c46a968f1226249c6798e810c960f4c9fd8b8e87535dbc6428c9d0ad6158c00a85b118d6123c2ce83a9267e4bec5c784fb07a61f8c89243a9aede0e446428c9d0eea15ac28c8563002a16c4635848f0b3a1e6c3ad8b23078a5ddcb898e6521fe24c449587e312260f4c8c183a9171e405c17d8837080656741ba4efb84c2097c65dcb8f267e2c8a642c01514e716748b7483782ca2c8cb5183af030a0f4c2018407171e0ee617d87e2802b00541ed976f077218f605b85d901890ee600a976f0771160636c863c87731e243ad85810bb20c8c3c4927f14ea456c19483b927121aac13981750e7a00c422585650ab604d4942858a8b030c8c98b8cc3161e1dc4360915b23e20ee412c8b770dba0f6428991d9078e25045e3884f07220ddc10896a3056a06142c04315878a097c3609278802b0054bb780b70bb25dbc00a80b7018b175c64e40b7990a176c6614015aede00541e883e12e3632ecbb793bd28161764bb793bd016e4c3c67540b7aede4ef4a058b8f04c205bc5398a770a360e44196875b126624ac92d88c9230614acb35890b075e1a1c243848918d61cb418b83152e3a031c3f687e9106e202467580b7018a1f8c67c8efb0cb2478c11f96b8a817330c5bb87710dba476449e87f1261e32e29dec32d0f365dbc3ad859d248a169c6618b770ee21b7413091d9128224f492d87f12eee508436780c71972185c35c88f72c3211fc65e84cd285a23f2991c8cb0fe24c8c2954e5785e2100a00ad76f2e36005465dc75b1976169c28d879b0bb22f741e183110f6224c4495937323064e0cad44cbb99862f1c3b8868987ae0f0c188867b0d1250ba00ac75b2ede0c6c3c4839106ee084472b8cbb0bb205bc00a8ceb261e24cc495884f119214acb35868d0d0e31ac99f8b8f07a60af415a80cb05ba4a0c3f18404802b29cc53b816f0a3608442a3875b2d462c8c09183c504be5ddc49989311256455c45b88c9230614fc295938326c215d43438487091256a43968317062a0054a05863c9977330c3b883d72c022c3c65c86b9261e481c4958cbb22a6507c9de91d8ac03330c1e286c1220a440490387e32e4a171a72bd76f07220c6c3ad859d248a169c661877107ae580466192452ec250841e286c1220a395c9d987e32b7e2ddc1659282ac03468465c87e32c0232f2bc3d1f1065208b2bc2c17d11ad591e1cb837887d30fa4b23554f8722553a8d7c7732d7a194cb5982110c6a1e441c08377086a159c8d754d38abe534c2b25783891e26c2bc0d49903315dfe3ad85190ad61dd47328912aefb194c8f1577b8ca65acc2c286faaef316ecb125777878a4eb2af8c3c32be15dd65c6941f84c60bc4a0f5773a6222132bb8c105282d5dbe1f1976d8f064cbabb5c87726c15da68c19360aecf066c0d08099030524561e98914aecb0f4cb02576381f6091c186554fad4604bcaa79596a6bb4d743d657618e765d7e8d58356aebb0f8caac575b8f065d661f186e0a7070f4c9c1575782fa4b32b9bc48509025cdabaac5b1254d5a7e192969eaea7445488d878f21cd5d4607992d4ae771aecb9d574f8d56126424d950700615d362de93f6ae9748a41d7574988e613624f7c7a724fe1d4c3108623244627bca4f57478d561662ba2c17d22d55cfe3d385210f125cfaba1c03f007a0d72ba0c5bd22dd5cfe3b5944aae7b05948b5573b8702109c3ad8893116e4d6c4d681f10f1e0d540918544ae27158cb898c9cadf3596464292cf2df12c7636286cd163a2c6c93ed49d24fa5a72b9cc42717a55cde18b83150fca20bc0fe5735a89a10cc2398716ae6716e43e153d58f3a) (ReplayFast.packedGroup 6 0x542de8c9b13de2f5c1888ce50c2e03143b8879d0eb64a8c63284270d764b0464e8c96a5835d0400a52a38b7a4606365848f0f86405e39e859293df16f464d89ef202d327628c856b105a236c45a891d26b6150419d9658992b1adc35a8af69203176406242bda93a2504427893f0daa1dc43ce891326e6186c30e87e50fce20ec48086650cc608643fc80cd05792406a4e893f11aa250446f86d50ee24efc37d86f90f220e0caf042d9818a0b6465e8901178e0c4465c83a9190b196430b87710f3a1d6c4a0893f24b62354b6689129203031416c8cbd002a1dc43ad8ef706361dac62986b51972196496b83a987ae527216cc015018a1b143ee8c9b26e217145e38cb918a60b641e883e107522dda3cbc13700611cd635d935b135a07c432595c90e310ea636e86bb0ee21d6c8ec8941127e24f492d88d510ea4d6c4d68901066e192cb7c42d98fba32e43629371178e326c90f83d72c062c3c18283a9080a065416c88fd23020994a9040c5990a00543ad80c507a20f6c1f08c2d171e1e841308c95198616f46758617193633e432c86b125462f7418892c1193a14642b5877512221cd4416891f0f8e236c3cb946907554b0664280c507b630b400a83e1171e0f4464a974119854a8e36b8ceb1dee5d346358b2322ab109c170966899371b143ee87c0992b09843d0875b02de325467c86d70e6231ac77b85c517ba0c44675936d0c2e1964358887924b6237c47b937b0df211fcb5d8b22992b05bc36287dd0f824dc42e28bdd18d60c449b5966a818b321453a8a79002a325461683232b3e5e1497e88d726fe2c8c6618b8f02ca326c94c80c499371dac5ee8ceb0d7a07ec64d87dd19f240f61708ed98dae1964b2586fa993749cc8bf8c6b0b3a515264acc85002a1d6c3d08c9519f2326c67586170cb23b6464e85190eea405c5ee83112df9405e18d83910ed65d341ac83572dae3bee8d583749db30054ba08c9a9d03460c46d49ef8a421e242de831b0ed627ba64dcc85198603146428cc302de005464a8cf90eb6326c5c783d30e6231ac77b85c509161b2c5ee831119d64db432c86b110f2496c9bd943d164610849854c9b8f1205bc28d8c85002a325467c87a10eb6326c8e3966b19e631ac77b8efb267e2f74591831107824dccbb54c9b91a61f1c4679157119a1e8464d8ce917ba0c449b98cf3283e2c8c12f83c126c133a618d839106ed326e108822b2d7a33ca64ac6c50fba4dc43e08bdd19d616742de85c5198631ac0b786bb28aa07c40fd8b23060a0ea40ca829c990b00545eac78307c61f5499a4b4186224dca575d6852d6529c649e88752891248e1e2974b25811a261cc81d108150cc60b785a722aa21ec3e388d1126e0cc21d4c30508110cc63d986810a550056bb7801519fe1dc41988bdb0d120f441ed83e118562e34188826107524a3449e8875076605948b589808d131a2400a976f19fe0f5c1ec8c2b23e22e32344d76f002a33fc3448923002a0cc45ed83112ede33fc3b8879d0eb6158c64d85190ad64f5474083c112262c8449f91d924061b74bba8cf0924700541988bdb06225dbc67f8771251a0ea449e887528922c844918b8d04c25cf41d9492384c60bc4378916f22d60b4c0c79726875333fc8ec83a92e5d0cc6bb7801519fe0cc4344cc2b2f0a4a32198d76f002a33fc4c0868907a200541f08b8d06625dbc67f87710dba476449e8875127e235445b894124b60984674916b02ca05ec1d9873314e212548b7859d0b76248c634945719e11a26bb7801519fe1dc41eb83310d122e3436e826123b225044278aeb13012c16a0b853e95d70e4418d878906ee084415a82dd080627368b7818922d51a2600a839106365dbc67f87710eb60ea44a0893f22ae2354b188cf10d1226062ed8c9a8d130c6c3c48377139a33a21d4ccff2406176c67891c719350cc6bb78015251a33fa00ac3a907b60ea400a976f13022c143b883d10f361d6c1f08689169e2eac36e91d9127e24f445b88d50fe25d548b48bfd15d616ecb12842116da158c60485190ad659642a0833106725dfa344c7710eb61a245a086dd23b224f43f89755176a2f545b6c5bb22dd2c166168bdd07c22e3cbb286b919d529ce35082a293035dbc00a83a9190a176cbb78015075232143b8832d07a21d6c4c0893d0fe25d541f08a7318122db4622977704c21b742dd8b05018e324cb0c93f3192d29cebb78015075232143b88981127a1d6c29087f1170e29ccb844b878b76520a4c0c3d123b2480c36e83e116da2e1c4c08521092a126c4914c8587a21d6c616839107c22e3c1308c85193a3b64baa977718d62c8c2dd80c72c4a33ac21086b92342325467c925b0cb224944934ed9993a15ac28c832d0eb624c449588b711aa460cb2c892704863b6429f9417020a041c1d94ed994ea29e42ce85b118d6123cb0d8597164605941d74c8587221d6c67586b9190a29cc3d64c958c5e50f40f888fd19f132162908ceb1266496c24a85930b3616ec0c692a318d520de112837689331d44b4f84990b351d1e49888b70a7d0ee69dd87ac87530054bc2883707521dc43ad8bd5075220dc1dc83d70bb630221dcc31b0e8e0ea441b87710eb60ee44958c8522a6476436e89d38bb62db21dcc837002a5dbc3ad89d3192a0ee24e9c0150eb6274c64ac5bb2e1132163b889311256))) (q (ReplayFast.packedGroup 6 0x4954987524ba496540abcdc6c72f355eae24188f6af530f1488c57618e9e5d829adc76526b5585e2809616abb3090caec541f87c2507a9c7c765271d16063bb8580aeab1d84baa570f8d8e5c3a9b2c7a326c926b63b289ac98e71acc639537b8d7a4deaafdc47d2bf55e9e3e985b4a83b0124a0e52d78eb24b5a989c75d262554b601b952caf2b0e6cbca57a585e21032bd1c64b0c9e190c68c57a181021452938c6bd26f607ec938579f8d221a5c3e487450b255e762d385b118b102960eb85c1018e1b3c7b7819d02220292b80c77f2e014b0618292c0891b142c26584cf280a1234aa0947caf37142c38e57998d964dc2bcbc4fb09b15e561288354af270f0459e5791aeee4b4c493578f849a1032bc6c5c32d994ade95b84b0af1716e4bc4c6cb06f95dfe3d686b31a115dee28d851919215cf6b9e930ea58347fc35092c0a877193c52b943b22e55cf6327973caeeb148424a916f28da17d4981532581064c92bb5c5ab19055c6e3ef971aa8b31b4c3299458ae8f1b4c37c573f84be57aab9ed2d322e52216063829c8fdb22143f657338fb64772b97c7d523b95166a2c9172ae5331d4596933f17315c960b795eaa76f185c9db946aae3b49cc5dd56d58b865b52b18c7852c615c6e2e187c0ae2749543d653f7892a4fdab84c6e309b95bfe27486b50df95bf636a86f895eb168c2d78af48773247c48e87f122a60ee2b7cc5ad228d5bd624a859aa4431e9c910560d8fc25832336c7e10cd95bc6285963caddf1f84b6cc1d72d1d5b5e3b5921eadab1f7cb66c76b0f7d5b1e3ee9272ad77170c64d56b98f42097c35b88f6a8d71d64a3553f78f464fdab30c6c70a1611f423a966128f957f62808611081a43f438f86972606095cafe5695a78e59c424b84dead1f1404b2556898d9a4dc2b3dc5db191d5836285960cac9716dc307563188a21592b13c079025e1fd2b12d60302c61832b0dc1d7080d58660eb8408ac1b1b1c0b356038c1a577c3075601851e0a5c3564fd9830a3f6404555ed8df61be4af08790ab53075c206554f8222595a336c3050d9243f2224c66d0f0a1b7c2248642aa431704285860ea9934f1462a548387020b7420654698c96194c9be8cd2a8831d6c32c93d32882517e3c886f90ace5b52a2bc0bd0922132aa2ac17d2db9511e369977aa87316dc8b743a78fe24c8c1d387b0a85b1b2c2dc87c0a6870b849a188f88cf719ec28953bb8a364eeaa14c1f12817048c1aa53f984c248a29fbc6f126c94f5612d82e105114f4e3ad972899c7007c6714c95860a47fc3508c94a5831b1c1828c9525821c62914c3ab22e348a43d94c958d920c1438c963d08f6031c2878c9511fa45c420653bd8fb247729ddc5a70cf924460988085041519f6488867d0d0a50e43d6536b8eb6109c58e533b8faa4c5e36687c0a6231f543df873712514c2eb7893f8a5e71964b4a52c58cb258da960c305018e47fc47e8265296d4856430833ea377595432451818b7a4bca8a6c75b2d11339635987ac99c701c40984cb984a646b264ec07f061932561ce839b175a022c287871c9927185c99d930e990b112c20f4c65808200ec2664c6182fa5d1c1dd4a7194e25272611c5bd19351cd6182873498132254aab426b82ae579a113c26b044d2f5e988891e97a70f1c2894b8981ba45325c2c25f078a5ddc91483aa963b1964a2f943c94af1d6c96249118f362444489893d12620ee2529c6530c6927be182923293a31d6c28c96fe9203187c3378eb88e5f49bc947468b8f0e5b622cac2dd0702102a197c3d923b10b66365973282d70c4412f81fb076253241a2416785f64852062c3d50dba09849e940b78cb21ac43b8875b05b100564808015018a059c05b816b0b2a30542de832e8b2b5e14acf832325fa2c3c5bb83d905c2584a197c659182a46045fe969d24b645bc492892718110b664a0893f190a496c46a862b065e1e4a05bc0c50bb202da15ec323072206341ac40b782ce005405b97850b7a326c61340b7802a059c06287c50f5630545178a2d197a4dfc8e683db11ae05e40ba83290fba1b1464d86ab016e062494b80312bda101c204973507322eb4220841e82d732e4bc28c2282cf059c48082d882cf03143b8875b0b2a0f44345949d128224fc92d88d51712059c32c96152c2650a4642943d0f2208fc0758311007211840a78387134646ea0b3c68b018a16541e8949d002a16f45c483e1127a21d449f88d512821b543b8879d0eb6295c5298bd3170a0c4495189d12892098463083b30d6a2c740b2816b02ce1f0c15e873d0e5e27ba5c4c0150b7a24fc46a80c50ee21d6c9fb831b1dee1dac1be83912e063254349943706ae5cfc8d5813906f61e1c5c4865925ad2e2664996c719c51a2e2ca83d1002a16f406287710eb60f8464d8b890dba09842de8c9b19ca185c3ce91d9128224fc49e925b10ea1a2c5eb83112546244c1d98c650a2e059435d89efacf61662345cc9b19ca0c6c77b876b06fa0e4463286af288e0d5a2cac0150b7a031464e89ef25824a8c1eb8311002a1dc43ce875b293a24fc49e8c8510ea3184a248b1d0f861cf42ca89130a3245bc64945958d160ecc0b28594a5ef1cf45c352c18b7a1d6c5e9865925822ed4b4e925b22de2494b7a52c18b7a2f4c3b886cb091e45d41eb96152c2650a41c082dd09ca100c0c384ca993b) (q (ReplayFast.packedGroup 6 0x1b748ec83b9127a45cc3f8864b2666509c9aa86af0d662e1c6378af90dc6521a4f7cbff15da27bc6184b0598c20f448d180d1172e1d5439d8739160a4fd46668cc51466480c49e87f12eaa5ddc62a8b1128e33f9405253f584c20f442d393670db64eec8bb839103ae103416e83052efa34229ddc7732776480c1d3c3a712794d9e2ec8d04a5a71764684517787a22cb41e28330960b30dc60b8c0b0b4e481c35986bf0d8230c45ff8aed0dc65bc22c0c733062e2c12110d2d32ea903460688015044216045cc873716c71f6c494458181a200542c087f38fb64aca2c0c3e10442034400a8b970eaa1cdc6828ce90422160468493c3043e24522c0c7e11229088611083e10b0117ce2d991768b03088406880150b0217cc2ec8b970e7a4d046178c17240624f43f8975524b22ffa2f9c5d90be62e5c49e87f12eee5d543f98c55267e2c423f9cb97127a1fc4bbb97550e7e1cdc93f87f3121a27c457c96352c551fce2db8f088be71cf4901921119890e9e2d383a68b03088406880150e7a17641eb921107ba305a110c0d1002a2e4411082d78bb22de2110cb97044215aca1c8b6e84431cf492c8b632eaa24c446a893322ae16c43aa86bf240e0f443b8873f0e6e51043ca8b930702140424a86e309b210d42c0821106ed03469fa80d10ba62e62068d3f50ae22e5c2d687550e6e51c43b994410ba634241f0839105f633a4acb822105ae24c449a88d50fe645cc325936701a10b5ebaa93552e51034637285f309ca1c6c34b82d709b203442e88ca5026a111491254718ba634129fad3f507da2e42a20c7730d66194ca3b53f5972e16b43aa873f0e6e0e441f1975b06ee08449e18b930e6e0f929e1c6b32d7a51c43d6520bab3e5a8a5cbc76b172e343c8d1c73707c64cba8aac1412a5543de4368386972f1dac6858b9720e7174c00a4f9b81de03525cbc76b0e6e2e5c68797d31251318639e9210972f1dac39e85d92422332a48ac1d726e90d4617c85b10b4e0d443f08cc686a31f842ce8c6f121a3c2217cc76b0e6e087c839835105f21b5448a8ce907220844bea82dd07ae52744a0884f22ae5af4681822b23aa2e5a48acc3507510be63ed876b03ae087c83983510b3a1cdcbe9865919d20e44acb82112faa3e6c67085a519063c2409a82f90afa482a17ccac1158a0be48c38ba7122a2cf261ac941127e496c46a930486a341cc10f876b0b3a1cfc39e90f70daa0d4461a92fd261231848aa85d918b945562d28b81162e45546654c3598e61b543b881d70b3a30d4601961d124a51021a8c35121ef1f6c3b59073043e1cfc39e97d3158a2b0462086b10cb24bf498491b5268e05d41948179174e2cf435580310dae0b84beb96690ee61dd42108d19196e595420f43518ed641cc10f873d0bb243dc358865927860d4287bcc35263e332a839c21f0fb61dac6908f9f0bb233727cfc59d1f371cf48b6421f8b3a1cf48b6821e9e13075c39b8ce90722565cbea95f503420d5414a96a2947f1cf492c43518ee21b54beb421f8d66169c2d886f30b3a1cdc51f864b1f36194c32c8c55146228cc6628f9f06a20d4c096812f2faa3c2410f82dd162202ac0c59347182e097cbbb83c52d313e7e0eb873703423dbc06183912faa0d54b51824d1f3d3e6e51f864b0b4e16c42ce8cc918b619349e18cd10722075c37987372faa3e6c1aa81a11ede46ac12680f71f3f1914375830c9f3728f4520873706a604b40978f09162a087c055818b1f3e4d1c4998c1d108e097c1e29644843f3e6ca4d84cf043e463434882470c893e6e3219495231a501210fc4cd099e1a7c8f9918d043e1912784cfe50d9e461c06396812346190a51fc6b30b4e16c43ed86f30b3a1d54bc88a3f1992337c5208c5b147a075c36a93c30df6242448388930fe218a4b1687af084214cc212853903e23e6c1fe8355025e3e7c26786012bc6463487b8f0920e608bc0708285029624827cfc0c703162c549a3977718393e6ebea83511f3e4fd47cd57d78df659a4484853311aa51aabc8c7db21e61b543b885a70b6216743aa81d72f221e4c3c883810ace14ccbea82dd2cd2482c62a57918daa1acc49288df0df64f0e16e83912fa943ce2d3873f0e761ce4b7190f30dae1b4c5c18cd528024bf49ac8b1918425e4464850f3adc6169c66686b30b3a1d548798925123e237c3f886fb0df21ebc16e84e52c6e504458c50f3999a16743aa8737124e324487987930f220e0429997d505ba59a2879ca51149a1bcc3b98cd519d20e44acb8229044608acbea8135026e0b748c691f32cd24f0c21090f306195f560eb8402afa71f6c68757cd8ca61934685427b84f612c2a57d4af0cd54c163b893d2984b1a44b8d45078b665bac28397789833075c9824c0baf9a30642ec85cd0bae30e4612973318155f36be694392f9a302cbe885db18715f463ed9362af9f11bc22957cd984a5f342e88c0aaf9b3094bae85d318715f2e18291feaf930c148ad57c7822e5f1604f8182af8703acab9555588f65552be0c5bd0f815efe3ea927297af1d6c35985a717ae249a948c521252148be118922eaf7b11d4020804d01e24592bddd0d91f4214dc86957b9a0ce41d429b8f88af6f26b42139450af6b2c344868b18af67122c27d84c4af6305f4b565215a6920f1c0fd92151261485e27d86e3242d5ebe32597adac5a) (ReplayFast.packedGroup 6 0xf5c9018d010cfa2e54582877906a6328a49cc0032f0a30cc1c88a8715162e5c39e8938960b000c2ec8cc92f0a30cc1c88a8715162e5c39e86dd23b224f43f88939aeaa5ddc6388b29065e4c521a9c0030bb233243bb8d010ba65dd4673432f8b76031c990977908e60cbc0d08353025e24768c3829c865f07440ea8fd8814b24c446a893322ae1dcc3aa873f0e6e18dcb4287928007029483980a50ee224e4495915300060b5e36e832e800724e449591531262235448e80a500062dbc1e88b0516a25c5416b4b6f83ae1dc4a4e8b930a021f844f8964b16de17545bc4b0587ae02924f8c7550e7a4a1249cc73d242227c40528b9700061d545828939182e5ddc5884b05972e0294baa85d9299127c65cb80a52eaa1cfc4f897570bb228c45198c5501a31b3c06849f18eaa2e5c052975500061cf449c89f118aa176c9ac8c8693e34c7c0be89f313e224b249cd7550b4e17543d6935526ba4e7ca428af8923b19f4001484d82ca0e9a33ec39107c20be22c0c47104a219e2243c6b3284d0296052800307730f8c42c43af818e5c3a10fc7e12c79029610f83db186e02940b2816f199a1cf4b7a40a58eaa087c1ed8c37172e0f441f08b9904c20e4419684d1165a029400a85ad075e5d5463a80c72efe45dc47e83f906a606842dd83b38b9a33321d7c571126224ac45b88d523060ecc399872d062e14fc8b98cbb0f2902965cb8c3709a22cb454a8a910e7a029463a83a724223332052c1d70e7a1cec39c8fe51f523dbc05283532dd64c2c17f918c874f59ac8e2975485f31cfc39b963e843f000c39b83af074e121c61b839119d208441158b9905f21f8400a85cd043e333217ccb970ed61d5468487e307721acc17c9772877334243f186d707725f52268d74b2eed121e1d383af00062e5c3aa873726824c248da9715268e2e6459686a1199a059436085a7160a4c8c684884d120e1b5c9a143a7875e000c5cb87550e6e0e9c9a09309236a5c549a38b99165a096466681650b4e2c149918d09109a33a436b82e10422072415b43af80061cdc1d783a7268e0e446749375030a482a1d3c3a7186d0ebe54a8a9100061cdc674891526ea088c00a81d103aa15c4045912508fa4df42b143a787a633a41158b9886a3169c99140d19fca24e2001d1a301a22e5c39e8c95074e000c6828c2f0ee21b741ea91d9127a1fc4baa8b8718d9000e06891a3192a0ebc1d380030fc200543aa8b970b5a15c42e98c3704c21dcc196873d043e0f442e88ca5170e45ac63a81652eaa24c449588b711aa460c8b987950766195c2c0421f843e1744652421f87220aa44e686e322d6523c20195cf0ab1000e1d791a30ed61f8c1d38c9501a22e5c3aa8737090e13440018d0919d2087c33e4003972e1d5439b800306a20f546188ce90cfb08449e144d1875e468c3b587e301a21b6c3b98c95172e1d5439b8925123e24748ab87f122a613448ec835107aa1eb43598c3089a33424b828ce8890f0ebc8d1876b0fc6034436d8773074e2e5c39e83d1090e247c48e87f122a65d548ec925918e9121e1d783f907a2468c3b587e30ee60e9c64a80d10eaa1cf439b80031a12194c3c889270ace32942ad85b70b26134430540038db61dcc5cb832d0eaa476449e87f12eaa000c6188c6f2eee141c59340038db61dcc8ec894111be455c35986532d7a5acc3c888ff0df6249c10985750aee0b948cd800310d90e9e64a83af234603445cb876b0e761ce41d38c17198a333451987730db60f548ec893d0fe25d54bbb8c551622121ca3887e2890f0e9c1d791a3199a1f8483943a78eaa2e5c06891a3075e32541d38487160a19f2243c6db0ee618642d3851b0f361acc32993c328821eb48f18bd70092084c2bb893312620aac8ab88df11ee22dc46a86350df2121cb5a8c092bd919f6684867d1861325639b839107b6235c67497872416091c0c28402960b1f844f7c5cd00290ebe1d783db075e1cdc67483912f0e091c20243afa346034439b83af13de341461787710dba0f5413091d9128233a41c8884f04220ad416e840493df468c0688b970eaa325461b8b05002a16b42b8944107b2440c90386c113dd2c168d18c95186e2c141d780d107b22e5c3aa873d258216748b652c1a252481c2d986bf17fd32565cb92c123460ebc3aa80d10e6e33a41c88c9504221b6c2d693c31a12101416e8305165a4d54499884f07a64752960c0d10ee62c141d78b970eaa1cf41ea9203127e24f446a87f12eaa5ddc48a80150b5a15c4a208795070210145c38c6f060a2be264ac91500292c165828015075e245233ec3d527750e9e2d3851b1a0a30bc3b886dd07aa19f41d391d8960b0ebc8d192c10b9a468c0688737199a331436e83d5240633a41c889410422101442783b985ba47521d7d1a301a22e5c3aa83d1160a00542d68571075e4b041dc92d30b9a33346629103192a3152969d33325a651049b35333998a510466352c1986e172c60b4c95a2ee172c5198a31192a2c428bbca91152a325459643b984c20f4413a86c1078a4ecc8bb8ccc875f2c1400a8571172e16b41e891a30eaa0ee46828a91152a30dca2083911a120ebc96085bb2f522cb21d7c755172e15c42d694411a121cf463a9333092a24ac8c185930b3605940c483af081a0c1459643b9960a00545cb85ad07a203443aa873d0ee2))))) (q (q (q (ReplayFast.packedGroup 6 0xb2e0928cbb00061ae4a13817f238a0b2c64086c7000632ec35c873b0e7224cc4238485084256fc27d848b2e1e096426280ab032e19ac14681f11fc919ae8e282cb190205fc65d83c5187e0f748d1451f8ad24e6a286c18f098912168e28125090a173466f4485a38a0b2c640873d090a4c7c0b291c51266496c0018cbb0d721d5431781f11256460c49888b7024a16b461f83c504be0ec439983912816150a242d1c50596320439e9314859747140018427024a32ec2d68755250a5d5466f89331262496c45b938f185e07c48818cb4824b05fc8e2812519fa5bbc3f08abd1572337c28085d7196a4b7c2bf857d175a075cafe4125824a05fc39d87392b7e122c27d86c70e6e0b2c8d144818e6e1b1c39d87392b7e13ec24582cb07221b8c674848129365c3c26281972d4512061c8873b0e72137496e95b503aa100a165c6e305f60f8438d8ce924320b2c26e41f7ac1a1f8428586c70e761ce4adf923306164b742e0949b243907ce8638f55055e42c2092c50d024a176465f41258a1a319c65d97550a1a04940bf830518ce000c39e893324b64e3c0f883912615049665d850d18ce5d542868b1f0006319c2138cbb0b621ae43cd817f0de6185c499925b23ce4e3c4d6827b03ee19ac2418cbf024a0f14bc28c28824b1434001861719761e6c35c893318ce16c42138b1f24b64e3c0bf86f3135a479c13d81f70cd6120c65f8481090a07cc0f88931116e211c5338a6b0eaa0494057851f02463f9228fca6714d61d542a2854308d21464ac78c99029e05344e6839120910496259828b08ce03ac2799257115a1fa428f81250a8514360018cbb0e7a1434499930f0b4e4c8a286d33302fe1cd43f0850c8e6b32ec92d8003271e26b411e864b084e16c48f386b90f3605fc379861704f61404335847f0d0e1f8438f82dd05f61cd2335d1e711ee12b425886d908ce039433588b109e53c2614291088e6b213c0018cbb0d721e6c0bf86170e7a23dc241873524222dfa39ac5010dc60f6415c80cb09bd14363aa800302fe496c39a89ad0c96140438f82fb159a1b74784850d15dd3c260018cbb02fe1d5439e826124223c2239ac6c90e6909ee346827a9e13496c35c879b0c2e23dc24185011e122c52999c73d2422176462d53238b62484462d51d1815623f2784c30523a23c22984c1652d214b4eb18845126064e6409b9208a58332349be8cd0a57f05f42cd5285a61e24c445b893323ce146c21395bd0bca14ea905c5cd0bae326265dc76b197634848e2c17f0e6e5d628dac50b257d468e27d848b0dc64a0c26c967d29365c3a8bbc7e10e3d440e8b7916b031a3f961c88354985f14646174fd98a36109c2d285429e131b24ae4871c90e721cc8474d01820604f49cb4cbb8ed617642ed85d319ba32cca1c8cfa985f15a429d4c098e761ce4adf4b97884e51449c74b79906a21b2582c39107c2586a321c5b703ae183a0bfc64302fe2e5c5828b970c8605fc2e98cbf0bb6323466b8b7900061d5461785b11812316a617cb970c8605fc2e98cbf0bb632340018b790d721d54903868f19a1302636a86b9278a4d6458a8cd10c9a1ddc90185132c6e25025cbc73d170e05fc2e98b7902fe000c6308cf518ce5d54499925b135a193467785db157632625bcc6430ed633745bc8c6119f52de62e9817e96df1cec39c80d128e12c161e883d907ae2dfc9a08c1c95771ba424a873d0e6e1144981946d08f24b9255bc2470e720d54b51829703d24cfc147919f0459143639b937707220f6c46b81850a191a3e374873d0e6e51b4228857d25c9190e2ec817e8c73096c17095ac8a1b482c674417fa346000c30b876b1a3a3484358879b0c7230fc0bf8cdf0a1a320424183a702ca587c59d934726960f4412c826d174a1b5c170868e8a1b18e461f817f19be173467e873707ba0e441ed959f19d2235c9bf97d50b82091cb5186990d560c340c5850d099506060b288d682ff18e461f873d263e000c640876b1a4218e461f8d1d157a2ae439e87372eaa24cc92d89ad0c96193468b84950dd2190c322844d0b360604114817e8c73000c68e876b1a421cf431c8c81084e247466f9755126624c492d88b7135a192c3268d1726fa32d498c8569242233f248ec16f074d18e63b58d210c720f1459d839f157a2ae439d87390ef6337c2e6947119f91dee063873d0e761ce439b9779262a24749904639800634743b58d21157a2aec55c8ab7065a1d5439e873b0e721cdc31c8ba50dae0f4c130833119be1dec59d8b0519025de498a9321018e24761978473068e0e7448e4b058f361ac430b85b1160a1ecc914865d1266496c47b9737271d1dee3aa8d1d0c722e941e9876b1a4209841988cdf00061ac439e877b190216c421387b3245224cc498873324b622dc2a1839128524e3a3bdc3d3262a0594268463980061ac43b58d210eaa19f468b864d160a320431c859d0b5a169c67e8cdf121a0f8478446398eaa000c3b58d210d6219f468b864d160a32043698abd15721cf439b87b3126624ac92d9157230618a4b16842103e20f84acb8ce92c5e08448f786390e5a1dec21a8cb5026e47cc20f803104de2dbc12f8b3b017e52425b7c3b126c2059498a8cde960b16c44d692550f6524e6326974686a7146cb55400380060d4c8d18d0c86a7000c2ec8cc9127224ac8a997851866) (ReplayFast.packedGroup 6 0x5435c94270b5a24cc498925b116e2354b1691730f3207c43958381281614fa3c5c48f0b661312240c6c72575111e99989ac821b24c4baa4107988219ac61040d1800603443aa8125014a041c223848107720cb42d486610cbe192c28d9755120624c445b96b5021a4df451444818cc2193c32f832d18f62a9c551810d884e146c2d286b92eaa0e9c499893124b6479c45b878b2b7a4e2c7ec853b021a03940a4929c888f034400181070d72049432780a50eaa120463d84270b62212c6799427126222dc46a84469097000c092864f014a12046308cd48903120463080d10772041c32580a5024a000c9be890319211dee36494868903041c06883b90b62049400186b9002a509c498875511aa109c45b8447ae7656ca068d2f70006049432786590c96029422380d12846336c67c937d0b9232c2068c6c7088e4bdc00181070d720494327864b014a1d5439d873901a233549e08cf3218e146ca138931116e14ec21086e3242e13ecadf970f0e360a441fb848081a3111c97b8003020e0494327864b014a1cdc930877b2db603449be8c908ef71cdc32586df24c21b1c00181070d7204943aa8015218e146c2d39427126222dc29f812309f61c6c1c88ab6888f192c2238f55088e029409280030cb2192c9fd8ba1020e03449be8cb0888f000c092864f014a19640fb8d12820f0494052876b020e000c325864f1a320494052876b002a4df418bc5d1196d0ade2db89b0820f1cdc3b58125000619640528d1f0c96193c68c92610fc20c5c38f824705ba1b7c38b8697043e2cf4a3e8c830422041ca4d8ac1158a1d5439e82fb06162e9c15b859d0b4a42c45338ce0856f096c32c8d1f0c9e346436f864b0fc251f464184270d761774330865f0ef6236c471884b114a0adc25684b101ca2afc5608ac3158a495c223813b01151dee12d86591a3e193c68c86df0c961f84a3e8c83084e1aec9c7877b1172479c42782b71e1212c215bc687056e032cb0b477b884e4df49a68cb6862f000c052876b024a19642808d1e820f193c32c8d1f1a321b7cbd140d1a5ee0c5c00186b9024a1dd405287551912041c3258927123e1fc4335942714a2293400a80d116321dec7f28cda820f0c5c97b8c89024a1dd405280030eaa041c2d385ad186a294452680150ef6034458c41078f361464092877500060cb43aa8107261d32263cd8519024a1dd40528003065a1d5461085a70cd6041e6498931116e23548a689272cb2041c93c477b8d72196436b8c9505c25f5a18bc125065a1e6c28c87750ad6029400187550ef6249cb2c946b0c96198497b8c35062e4c3a61ac5a70b5a336c7aa8014862f324c4988317116e505c8a6477b80061ae40528125124a247c92d87f10cd65ddca138015186a192c32c8f5515662cdc557877b19b530d6001962d03e20e441aa803d0a8e029439f873d0e6e57d41bd805124b22dbe5b78b1887730ee40528c8918a230d462f873d0ba248446354c89814a0ee46444c35877230d264ac6590dae0b848f14c35814a281450481250b9a175c00a8c3518a132265028a090e7a4df4a36963108fa055c61a858a814b0494052873d0ba62c16908801494cf4df4a36977504d658c24bfc3d7078a144a481c56b25e102962ec80a48cd7169c98740a5a20604942e985db002a02941ee8c9516d625f44bf8c34814b299c09285d3002a4bd488180030e6e2d341f0867d19d2302c108864f0db2240c052866b11d2455c9878c1b11ba24949824a67824a174c00a85db00064bd435c91030ee21d541eb8a6707c22dac4be897f160a30d639e8c8894cf0f5c09285d3002a176c881873f0e7a1cdc93f8a67186a2dac4be8b7b1913468c3474c3587ae299c39b95970e7e49fc67481250ba600542ed800325ea19f41128a37191204dc9049319199e19bc32c9341293a30d462b85c1224d4c6637887e10a025b1496f52f5a2061dac5c083dd07c219f460f8cd307ae299a8d1c50125a5440e8d181250ee21dac88185db05ae323c49f88d513e1440e8d181250ee2000c3aa86b90ba6176c16b8015128224fc49e925b11aa1fc49879755186a5ba432589f12206310a8d1c12500061d5497a86b905521dc416b8941127e24f492d88d50fe24c3cbaa8c352dd2193c62b91a3199d4bd6092877100061dac3aa873d0e6e334c2ed83d905ae193c97a8c8e960b2dec3279203160a481a978c4272eaa4bc498c53478c9e51729a1d219070d4d06b4e9333a4aa5d52991c59d261d4bd697a88fe94cf299c90152f5886a24fc2ad88d525e94c2e37184d8a5cf0f54b09521b851a038c14352198cc2471611d962ca2073d5464550c78ae20052858c1d70dbe0c24b13851125ce184a7f2c5c10a161b1c39d87392b7e59dc245921d04da59f4a4d97089eab1b7c65dc7e128f930be22584d894cf299c49f4b05928224fc92d88d52dd129ae39e87370ab5299e46a88eb024a000c39f873712065a1496748b18296073c90d83868e6b1254b0b466b8fc22c121d7c30505970e44ad4417fa6fa302a092c17f0ba604920bfc66b1266496c0bf91c505962cec65d80030d721d54371873509f60c14ae8864b0c5210841d7473582fe1b8c335893323ce496c8e282cb1676049465d85ad00061ae46408427271e26b40f8864b060a574447e84e5015612ca335c1251976000c242c6b9284d)) (q (ReplayFast.packedGroup 6 0x4af2083c7e10c21034e1c092ce81a31b6c31a40a58d9257ca001c76b01a6029409281070ad632dc2bb85750ace05a42ee800303a6347c3588abf158603443aa873d0e6e51b42ad8d19086a1dcc369863511d223ac8ab88dd12122494b4e862b0df61be4967823b2f85041e05280d30ed6041c670816d0bae32da0b6c1690ed6074c05280d31a3e049400187550d1e34643b986d3268e4dac58e8435190610842e0848b09f2487434884d882d30294069876b020e33844f78124820f000c3b581d3014a034c68f86b101a204943aa873d020e05a43f190c7262a16ec5b68cb70ac61dd44939147163a249429c842124b63efcbbc862b03162cf488a82851e1505a651f810780061dac05280d301a204943aa873d190607dc58240d383a6000c068844701a619ac8e181250d72509c00a930f02d202943b5816d2dc6078408383db21e507860528a4d14a20f145b7416d8006034c7cf930e82d3029439e8aaf156631fc66d85f3263e30ec1e28b3707220cba069c1d301a20294092893111aa249c0b480d31962344c0b68cf90b9a2aec66d40d3824a034c39581690772000c35c80d10eaa24cc92d8629084a58b401b893111aa249c49588c9116e074c052876b0e6e078434386d10dae14b42a084810fc6005486387990632486433e84f709da324431b859089ef173466a44ed88a24df4324824b0cf213dc23e913f227213b4ab7467d8ed61f8c5b68563255d120639e92590dae1a1c24085910c6e1a1c2c881650dae02940b79359173e483c61c4637814a2dd40b791f11825120605284811921078609280d30e5605a41dc80d11262235449388b71266237c92d81d3014a000c19687550a5a15040f08aa714520c6434790c683c31ae437d86f901d658b411c8629084a00dc22387fd115a13bc2b881e10f3115062bb96cf0f3114b605281250e7a16742d385ad002a12048b68c9089030294486868f19a90c66052876b0e6e012c5538a2908a24df4374868f25ca1f8c96c41e18d721bec37c80eb2c5a08e4240862881a705a41dc80030d7203443aa893324b618a4212962d006e049449888d5124e237c22380a52dd21e443c99173218e15dc90c81e101a6478c37c80eb09de0c644568a290ff91206abd886d26850c6627788ad26b22a9c3fe41e1824a24c446a80d102d2249c0e980a5196227c468940d383a624cc92d800301a21d540b48125126223543c890c70ace0ee4b1681f1124e05b436b81d3014a034c655867d16e9034e36b86d1014a1cf439b868f091613e45548aa5173e136426f855f2c5e112c069879682db0294658868f1a2505a61dc80030d7203443aa893324b618a4211962d006e049449888d5124e24ac464879b03a6029419687730c765ba43c880150a5a324c0f084810d0e1b4c5588cb1121a336c2c8816d02de05a43f5831889031d54001812512622354068893324b61ae43b996e90c521e442bb8567084a249c46f915703a6029439e87370c6a10d42a086f909011506092877301a224cc8ab8635086a18dc49888d50eaa1e442b3800324b64b3c90c962d014a0cb439e87372a5a03ac8f184818ab632c21dcc0030d7203443aa893324b618a4212962d1262235446f9157088e074c0528125065a31fc1dc8c7b0ee61b4c8f792cf0f221bec37c82310aee03aca9641d381a2000c2408447000612040e980a5024a0ee463d863b0a82005231dc7730b5a5cf22a0c125014a074c2a080030902034439e863b2872314231dc927123e1fc4991916c8a8312043cd81d301a202940928003065a1d5439e87372dc64c3c49989311256496c8ab88d5119226b4b1689270772317c6288c7b0a361dcc96793730f2248640f085670ab610d431a863b0d0e1b6c10a8591107605bc0b488008903074c06880a500061dac39f8c83135a236c46484810a823384b35970702ca0ef4620454183a61dac052812501a2000c64189ad24b624944938cb70a82526cb7d8a6a8a8304943aa800301a202943b581d3190607dc00a89ad24b624944938cb7056e04943aa800301a202943b581d3190607dc00a87e1084e16dc0eb860f20ce134c0d98f5c89031dac05281250eaa000c06881d3190607dc00a89ad24b624944938cb70d56120415b8ce089031a640e986a10ed6029409287550006034464181f7002a1f84b9a89ad11b62324213873b0e7259acb8381bf188243f47ae826d2b6907de4d6925b124a15c42d591730e564ab20e9c4fb03a607dc2108c090d5612020fbc0d1024a000c3aa81f7002a150435c93b5284d150627d812503ee431c00a81d318121aac35086c701a20294001876b0eaa1cdc9908b3d2d4a238c92d88bb124a45cc3cc872b0ee60e0429d85411a32167409184c529365a8c32441f783a6302435586a10d8e0344052812500061dac3aa850b121a16cc26581f70fc232dcbcd89270522249459e925b2d4907de486858d01a2029409280030eaa1cf435c86291126496c49889252386249c98f932118260f14bda41d398121aac35086c701a2029409280030ed61d540fb8ce114a21ae442586291126496c4988925284e4c3c49380150b3a1f84648850b1976132cbcd80c32b2615fc0e991b4909702943b581f719c2302435586c701a2049400187550842212c28593a8956f1ae49da866a83ef04940fb89ee92071dcca3a484ba18e) (q (ReplayFast.packedGroup 6 0x42c62399097899610c2556cdeb1a7a370c070814524951946684861f1a261a94349862321624dfc61d910321de19441cb83912282082c84b46519a122ab4558861f1a2644e47228de31c6639cc121814b01ce193c32891bca27344e45f883c107862cdc1e68d1ea273342430f8d132272193c31a5167a86e02ec8f551398e9e1cec1ac832d0d2637ec7288e3d029608fc073919b10da215c17783c50506347c6a381970f8543be8818d090c3e344c8b3913907ee43ba8b3c6a526fe30ec684861f1a261d3c311873b05ea0bc41048b3722820d5c5f883c124d544e6352937f1876342430f8d130e861d3c3119139166e4504a508376a2830e041c8863517e21d6432783c1062249c289cd1030d4a4dfc61d8d090c3e344c3a183cd05fe347c8fc8ce917e218d41e1864f1ce5440e30f866ea1e7045ca8b50ef8c6a193c75c50b1839642c431a86a526fe30ec684861f1a261d0c3a786930e76193c3378e7321de0f343de8b3707f20f041bb976117e143be68f81d70c760052858cd090c3e344c3528693072219bc31a94a317e2193c7098dfb03f60fec84bc29f166d3f96a688e2a9f3f0f842054f558d4a4dfa781c47b100134765fa8be50c9e2fb267ec6990d421c6267dc47923ad33d600a82bc99df41e42f4914099cf41e48a385f12281335e2f785ed227d32feb4f917a96c71afc3ab865328de4a9a573ccbf15d245b48b7874515ce176c5b18af0997f17642eb8af12e662b9a65dc4f909b532b63ab94408dc312543704c998dda122c2714c9780ea01c42c14c938fba1eea644c07100ea162a3bfc6e70efe5b22633c07100ea161a632c46f08f21362630c03f2a9930363b9943a925b3034ba2892c9873013c0298564925b30e4606892d18c2176c2e98c9698c35154606492d95662abc4964c278b6613e42674c0d987230ec60685d3184d30362db8c39187645bc2ed8c0c98730f8c61c932f092a1d1495f4c39987255646064c398ba218dc6134c3580a655e2614c6ab0d323192604c5cd0ba6337a496c17d125918d6bb78d1d0ba618d23e6c155270918d615e87cd19ae176468e83e30c692f661ef863697a70f1412f83d517171b743914b6f89fa182a58fc25306192c163608bd2957716a495347cd8b6e1f3255bc49f11ed1f363e68ab722de32b255bc5db1a3929ae00182032b5d1f3624a85930e8a2d8a31ac7c50f0618d23b5c7610f611c9e06a92d526891b8637684e28c6f1f6c3e64635a65e34722f9c48b2da5166e2368452857b0af43938cfa89671e9cb70859a857b12cc2f982bd18521f543b544b3857a30a42598cbf0b7a17cc3ea863519fa18dc3bc86e08be712cc65f82bd185217cc5358cfb0b7a4c5c58f8ce70d7a2adc6338abb289207ec43c925b26b52aee2598cbf14d633ec2de95a6956f29ac9398cfa94db0f04ad34a6ba6c610aa2f9c2bd18520f5c2f98cfc94d30c445c24a3f845257a24f8c51b25f112ce259920b0e4e5cbc67d49ef81ca43ba46ec7d50f79228e05e84cc8fef1fdc1d844b38bb233f2257c4b30d0212ba400c61f0ce91c9ebb7842a8dc345bc64c442b88561ae4673442b8dc233d439382bd18520f1458f83c317b21b241829307000629b453483912b5e5c0ca1b8ce703e208143b0879718ce5f2c06391f30d4250d4215808b0a1e574499084c90c9632fc2108ab68f2f5d5492a938e8e730c1405283e10322100a393ccfd100233f439386d919de1b745c591c70e711c9e67e82bd18521c8c130825f17162c7c3cb892b22a6480c46e46e199fa1b844f78b1e8e47228c391872722cd27be15e8c29078a27bc49e87f1275927be15e8c29078a097c36a86b310021c8e8ec872311451b8667e86b3057a30a44f78bd92b220f0c3b1892b24f6454c3708b8a93df339c3af86b30f561bcc3f189ef1256454c499925b000656bc4f881f1271e319a4f8c00319fa0af461495af267e07c45c5862b07aa5cc4325864d0ef233bc9be8c9893df000c5368a692e06339c987859d0b4e0e44ad79755197e50dcb54820518ce4becbbc8473230e48da46ed41f19dd212e1f187d52d121e0c00183912ebe33a2400c2bd07ae30a23f5c7d52d111e6635987ae8a5f0c442974797a386339a3b5c3d719f91ce62ed8c988dc3507c67783d724050af615e88d68db7094410442bd857a05f465f468f8646000c1c88356857b176467e83b719f60f7c2d382bd0d1e063436d83df0652567c001831d06ba0d641cd82088d1f0ca4347959f163e44041428283212e43341f5c24d04110af61db8cfb07be1a3cacf8b1f07d61b841e38bd9063a0af4781818b07220d62370d101031e3bf21f5d59f163e0edc67d86c107be1cdc39f80030dc20fac8ac8bd919ea2e2c12c83c726920b84b4c46db99ce0ca4347959f163e2f6410683c703f6423a347c3e919fa47c41ec8b8a8d0f0264018467d8f4e5a82324c3e1270d18de6738765193633d436a879d0c2e47644a0893f24b6244c187831117b2000cbc4839118ce0d5c0f8938e8c6b146464c851b22de32fa2f9c3d325662e2a2c0d0c719fa15a465a452d800600fc01e835a89ef46ac32485810c8913b61f195968903205c3f4805902550ee632586592e02341a197c48b2f2d0c660ee93dd27490786024922e8007000c39b932f07c6000a0e9c1f1110905b62729681099105a606381258d9e) (ReplayFast.packedGroup 6 0x1a4c2158cf30e363a0c0e684790a0a4894a5281572b410736325869301021a6c679871b09fe3a0c325869301021a6c67987190e3610ac6868341257a1f8467581cd0ada3294a5f81350a0a48920e6c0810c961a4c34d87190e3638e432a81cd2449195630f8d050cae19545498a8f01021bcc3a1874f02764afc6f980e729820bb48dc82a923f20dda95fc7430e9e0fe40a98378839b03f40e68df29d071a6c349864b010233cc38c842b1a1a0d0495e8089010a1f84675858b0b5a15c471c8eab0d4a07346f983f903124dfc7338e831b960e9461b41cd81021f84675861f1a0a195c32a8a93151e1bcc0e694c1237206d474151b987b630dc1e28e670f1e3912679c42b1a1a2a441a0864b19e60202215c3410c96020430f91a5085646e468b8cf38e861d3c18482fb19e647e495f94bca4d709341828208a3730d0421592bd0c9e02043a1874f0c3e188c39d830905f60c1410491f922720ddc1ed8c3f06ae0f149358d1c99e743dc0ab950f0e861a6c3a7869306120bec5d691f908f20ddc1fb87168857187c8d283412a1e4af432580810e861a6c3a6874f0d26188c310873b0e321f84679864f08563024a4f84b299e7187c311862119e617442e68cab237233528d2caa50c9e2ae27aad3d7234a0d7a1a0d2bd1eaa0d0434986a50c3e188c1cb83910416347414f9139078e49aa89ccb3b0c9e2cd230ac59d245e46621a0cf55257a187c6828d0d0ee61a4c1c0879b0d4a185431183970722082c68e937f053e30dc59683c3062245a41a089309eab0e0495e80810c3e0b741c883fd060a34747aa9139165a0f1c73b5139a63e193c605913916694c7e59d8c3f22730f1c89c5319ab720ef295ecd0f0c3e34643278d20a1ef1d0c3a7861f0c460de416093d6a1eb53146eb46518b423382040c65121ea0202532d64d1a1d0206532862321ee0cb495e8e5101020f3410693068103299495e8e5121ee0cb43a1874f01020ddc1af93079c260cdc739408181020f6c62080811582299495e8e5121ee0cb4a8787430e9e188c3108e7306720cdc1e08d8b1c262cf41af8d9f06f602ec91b52bda57a43da982d103167a4be61e08e08a57b0cb4a5c8a65257a4b16a4c94e2a1ef187c33790f6a577543c3a7852d0d4a1a4c311873b06ae50dc36d91eb228302ec15150f794ca543c04087430e9e187c311873b21ee2b045fb835906ae4b1410292f905e24504181822d02a2022c1bb83f72bea348495d857d29794be604086a526fe31045608e7314ca543c3a1874f0d26187c3118e3d054653f46e883a51d0e0f841168ba706f63f94087809723d54b1639d8a650e9e0d5c04086510e86188c59e976104120ddc12683e11c7a0b845d350f79ce6299472886510e861d3c34986230c421cec1e687bd0fbe4b141ac83572ec208241bb8e2b011208bc12683f9009210bca7f8e3d1bf63a4475680e70296548c87b52c5879a187c5f28bed15c62fd45ee86b10da61d643b99637124a45ca532c0810ca21a4c30f873b0722528c33790f51c2629945fb83cd15c639cc3de827f07fa38f2532c61f0cde194487a83912946384c04086a50d261cec9bf8e732742299488187bd0f860fcc1fe818d1d0e38f46e8827f074a2bc2881cd0f03f62cf2532ce730d4a1a4c1e6829f054a2b1462083ef24263a1c1d28dd08103194435286930c3e1acc04083810722528c33790f514ca1d8c9bf8e7307860f1c6058c3f15e21b4c3b9829f05ba516a532d0f50c3e19bca5183810d661a943498be517da2fd43af86d312025acc1fe89251ce60a7c9628ae28103194431186212a1e020497a910325f24c147288d8b028e4c1c5328e1304760e1ca0b88690202041491f91eb1ba2527c0bc8099013e2f445d78d471ad22474ac053078d4a188c31093d1041608340448e7323fe0ce42168bbb2a2a2f92982d0f50ca14be630f803f137a2a44a548aa4a5ef0ceca0b52f58e9e1cec1ac40818c3e19bc04052bf87ee0dda8dcd49f22d5020604086510c3e3414369803d2a1e1eac35286210e7643d495d8d0d1ca217740eb92bf1bf6052c9bf8c37078a0f0c5968be5286e47ac8dc80bb086231d46a38e910b62129c5b151b9811a127405e8d4701c246e40595219806e08ec9245199a432168c8cc5219998616bc62f48a38d461a4c4514081a5ea19443a186a50e9e1a4c30f862329320de49eb92bd07c20b041af822d0102021409880250222035414f92f70c9a48645f69609173d4bde6d68dd1036e35a297ac03d2a1e19443d586a30e9e1a4c310873b286e0d5c8f581f121ea4aecb16889312624c3c2ce922f2dc602f4b3c522f8c46188491752d986763842314d7130c514b3e07388b0a34b0e443a186a50e9e1a4c30f862306f24f5c1f09761234a08b295fc61f0cde39ca95ec7430e9e0de49eb83e124c14aee3f189009aef35dc29b8e34a55f1a4c39d81950f854a760fd8e12a4ff06542624e3f9c2a38fc1408d48a4f33854729833b1b19498612591f8a49713a45915237821e00c287ac61f21e948bea4f9222a433187cb6850f5a1ea19643268d16a1eb187c87a8d0ca4171bdc71f51418e861a943a786930c3e188c8a051ef8e861d3c16382c306ed475e087929490ff37ec43f8ddaa3470a8c104517b83f62cda8a0d51b27ad44e6188876704be07ec9479163067d43be35186930c42)))) (q (q (ReplayFast.packedGroup 6 0x514745934b05da0abc6af82a923261ff445692d5010601fc9e484f31d1a17742c542ed9d16464c9a582ec8c7749fc71a882110624d9c7109397247e1a8c349863b1a7a061c95781951d1e13149118535263e491231dc0ab253a540405c8dc30c760624747529d8c4609d414093cd1c1949fe410883126ce38849cb923f24fe357c94e8d3d011e02c413a8e8326ee383294ec623274638349b38e21104220c440a8e5b067a539413a929d0132370c082812b028a4d6a94ec6a30d2659c4262818f032a370c6f58105253949fe410883126ce38849cb8815009a4e6c706927f1bd605149cc803b012e47ac0808e5b273f0cf40955399a6ce38844108831272e4e6c9cc8e0ca73701341298821247e188c01f94a304124e8c19682751a7a4fb4a80813d1b8643cc6d0527f904220c49b38e211c1a49fc9cccd3d26ef396c14294e4a4ff49fc9bb8e5aa72f3a2c31180eb01be03940748e351abe34f46f593a324fe396c706937784ea53929a5c45526952086410936786ce0d8c6d081c71cf54d6e1fd8deaa69b040c09e8132a697187caa194eca327187c37986f70cde3a42410ce21107620841b291931d2208dc9a5821503ba38341c894a2a69739ec74982ad07fa38d28c9c69b1d261a8c30f91932a864d1e23884d8904320846d0813d020604cc2a3861f0c4215342a88e8d2f9e3a229a2c049046e1fe29a1c4011d254cce00780b0a65f0d0474453238e9e1cec1ac93d0a63f3a343028e92a60f11547aa94eca4ff1a8c349927f278d4a760a2812aa4c30a149d2525fa60e394232ac69b0d26195492f92610e31345630f866f0c6a345459c97cd2539497e349925f02ce092c78153198c9e193431a5305a60a068c0d28d4ca3c31bec8f08798a61f187c3f0866ea60b36440db8d50a5f300f43118621013e0444018522984be48a28ebc74f0c461cec296835706b24e8c8eb5141a2823104bc98bf6a58b5ebc38d51678e9e14b439d9166a57f547c6c552bba5763a52935d26b1bd94af695e846908ce3a7a95ed3b11d5912e631084b8a5773a943198e24a4d737643198dfaa46f48dc75c52518d721d7cacd930ea49f34f46a185371a4d48de71686331d3948ae3138e10a3973ae474986271c2946e687a8dfa9aef35dc71c517b9a1245ec5f8408d8d4a1d3c98c40818102023439d921ea2074dec740ce81289143be23e8f5483ef1d940fb4fe584ae3c0a7aac25510013a0e31183ea9c3b383c69784a71c1918ee69e84a91d1507366ed827f1bc5023604681cd04ae0204379869b0d4a1a4c30f83910cea3c0c74194a308e211f4a7791b926fe18ec8a08e091cc6399c72f804b1eaa059c38e926107f638746f1823127913d56a518e0923721f841ff8de329e633ac5ee81fb164518ee046839117ee528c04086a523724dfc31d41cd811a07347f290ef07223d5473950ef811a073435290ef072239cc9bf9140a1df023404086a50d260e4418294a3053d3f9604681cd01021a943a78e731fca528c70990ef03160ef48dc914122062fda8a0d14124a146e63528693239545061e383c5175d43be0e6808d2946384c73986a50d26351c1528285167a2b8c9bf924e9fcb0e440464f55a9464e845fb4e838c3e095caee4d8f9a72396c2538e629a9f1884a5884310b8243ba679d4b51b192e268cc8cfe95a334b46ed82811bad2afe6c78d4f035636c232bc24b045918566eb8ddf066e378a2bcc47d100102fe12391f8811b020430a8579011a02fc352874f0d261cec1ab937f053e2fdc31dd305188115e63a1874f0caa0fd41bb408d8c2a02fca8787430d4a1d3c30f873b03ae15e41bc835726fe0234547863a811b1a4c352829f0e761d3c1ab8ae315e22cb44b794e307861ae408781911c123914719976523d634e411d808d28c115e630a80bf0d4a1d3c349873b07a20fe41f083db06ae0a7c2bc873b0e9e0d5c32b8a8fa9c60f1c0c88e091c660a0469c46558c3e188c18482fb0459185605f80810e9e1cec1ab865521ee0c1430a92c515c518563a787430102195417d830923f20ddc1fb83d1060a1a949bf80bf0c2a1cec05f874f06ae2fdc32bcbaf078a39da32ac6a526fe1cec05f874f06ae0204349861f053e103420187e107a20f842bc861517ee18ee5f28bf517ba18ec5f646158c2a310488192f88c2b45a41e3892b1c12460c0fd9449186d15e65968b3d15c62b4457886b92c0902fea8781cd01021bcc3a1869b0e9e1a4c3118621007e02fc9e8820b041a0d7ca5c822f04ea0ddc1bd8e510e3238f41fc8d9f1ce637ec32b814b10aa21ac1c38339017648dc6c540bf8102188c935874f0e760d6401f950f039a0204379869b0d4a1a4c95d8e510e321c6c71e8e730fc23d5411f8151021e47ac67980bf157e2b0c67f8d210c2a09d41518655151e025c22a8ead1ad215e45c44615839a1d0c3a791ab167a0ddc14183e11a8e2e9c04b8fe4817f00fca87874f0e760d6434980810d361c647aa810f23d6394471e823f0fc20cb40f887432f5a02fc8d5837707f237ec07385e3116102fe01f86a50d260a8c05f861499e71a949bf86931a1e30dc1e2914116592a4e389840c951f11e43a7873b06b2057432a4657847e039c1774655807e1a9434982a3040a03e4045442b8c4600fc126922b04110d0630f86210aaa114a0e6c3410c9602043a1869b0e9e) (q (ReplayFast.packedGroup 6 0x1a6c352869310fe1c6c56882a112ce459c8798d91027a188484b8920a2cf259c6968d711b62540440487fd0292459a409cdd724fe37640ee8101012e03b46b894131bc6204c9cf51958c4210c426095c11bee35c429a8df2a2cf57046f94e939bbe37ec3c78e929d1b37ec7468ddf048639ec6f784670c461884ae08df3029e1e3c74993a31d0634b413a84312936039424e8ded00962482749c69b0d2621fc38d86349d1b37ec73d8def0c46188412794a329be08241968d712b8237cc0a48e9329ce00d413a84670d4a1a4c69682a301ca4fb49a28e8d1bb13a4e35192fb1c6937ae6fe800f2b82003c72d8e931bd52fa630f8be92a19425e24e84309bd7075c349869b0e2e3ae46f58d3c9d2739ec0074e918d361a4c30f866f1eaa1c72747c6b125e5032e0078e7b001e032c34d86a329361372710c19103263882745c6210a6a10c4751849d098256046a04e89837a0fd469d47138c3e1c4a73dc47329611c4e38991949cb71884aa04e479d56153c6d54e358c4210c2710c6a30d26188484b4e0d9d72482c75346298ebe1ae43144deb9d4e17947574da39bd615242a68da29bd73a5c2a88da89b87054c9c24687809e045c34349a38d461a6c26f463b88de0d02007c00f1bd6268c31d4da1aaea5602007c1d7001d36063a1874d009e014c2b04aff8b3233b257bcaff15ea2bda676c6a30d261cec6764cf1a78233c42cf8cd29abf1a4c39d87c29a7b2ab415e4ced832213343e19244998301349ab4c1588f253fa556c61f19d9163e08791ea82bf1c3c337400f82be1a4c39d87c30d461a4c0af800f099a3a3c3a685932489003e0af8e8f1346370c2c786a30e9a164c0078d810d4a1d3c349873b032237ac72d83bd0f86178c5178c1519820f0c1d283c5178e39ec7498b0f07e6459a4d1c00f1b02215c6af8185036637aa42bc04d25f1166e30f86210b35057e0078d8102be064c6f5415f82be18ea40fd23f2a010f3e863857a82bf003c0c68d80801f003c0af8e47024608fc11d8e3526463832007c00f1d16057c723814710ae368408183cf0256207c07590f71c69207e08180471d16057c7238147006a187c31088131032207c3ff845508b23a2422985470265215e0078e8b02be391c0a38035009e4a1c4d18819253a215c6af80450ff220c47108e0d067654cc0958dc30202004c0fe8687155a34f2343c6230c4200ec3434e21801e3a2c94e928702be215c6af81230e9e1cec1ac815f02464c8c71a80451c8e051c01a862306be52e41068e211d2209d4a56485793462064027815f1c8e051c8f78e0d007e43cc6e1810510ae04aa8f7c9a3103247bc71a800f1d164a74943804f02be391c0a38035067654cc0958dc3000e004c87987f9007620c469e828103f947be0af8e4702464c8c70695331b8647bcae7529d81d603a471a93431bd5268e0078e8b106a268c07580df272e38d46af8e2124ff091c746c2c323f1268e0078e8b250e057c7238147006a1a6c34987ff009601240228e891c42357c4d1808908de11c48fc8e8d1d220b0c3c78e350e361bdc31a49a3806a003c745928702be391c0a387ff00963a241a08e8d0bca0124710800702be391c0a3929d06be383419d927f1346073c0eb8deaa53b0cb4a0b528788aa119422c932f1d19003e0078dc3250e06a46f55287a68638d40078dc3020a057c7238147079e04ac40d886f02be391c0a3919a929f024407180b0879f057c42b8e46801f057c7238857001e37ac0af81230d461d3c34986230c421cec1e78d3d250e38341ad8e5b1b3e0a144a7894b0312527c74784cd15ae169456a5287879e057c09186a50d26188c991931f054608321e7c00f030e37aa007c00f01c2036c69e8d5f0076013487981af1b41003e0af8e47079e003c42bc3391cb50f3e30f822f048608fc7488e350e2611ec339400f82be391c0a38857036a39ec0e7929d1012220442a9287001e0fdc749400f82be048c3a7873b06b6383472381471c6a4d2c0078d3d031e3a3c72d827f0b5a0f3a007c035050202c49f6894d001e4fbc3fc534b8d4a1a4c14f528782be048c31193231c6a4c7c106835f04ea4a1c71082e905520abc96a8d5ea63f057c09192f4a53b057c94e8e4690af057c72388291056215c93f8e0d26960cb498f534b82be391c09193231c6a08fc0a380350c4652e4106835f1d2209d471093fd05d23a2415784d51abd4c7e0af8e47024649fc70693231c6a08fc414929d90d6051c1c3527f905221ac8c9c14704760cec1c3415f82be37ac74983f3036a39ea176c08f0161057e0af82ed0d461d34349873b030e06242668e8f0f86164c92286071d252ab61428e5a90430b1c96a415f955a37ac410923f1b86057c69e919307f638d28c9c0e3253a5402556cdc3028a49fa0afcdc3155a464c71a815f24ff396c0828821102a04ac196833d294638320afc15f05da03e401d88211062052409e8e8d1b4211e48ce92391c42093c7068e5b04fe53928c9c2ed00760414410881504a6464c0958149027a3a346d084792471464e31193a31c1a0cf472d4aad9bd618ee0d48dc285db2084418803526ce3884024939724fe38d4119863b1bd6051417682a9055e357ca8591930c764d9c710927f1c6a08cc024934b006a34f494e8aaca32749fc71a93671c4200d4024882110624e5c119863b1bd6) (ReplayFast.packedGroup 6 0x372c0d1955b1b5220243fe933d07225262260c00f002a12e495e8011059e350c00683811a6a2fa45f7849d01963a7c07486230112063499e87f9247e02e413a82091c220a14a794011801a003c00a84b90196072c6ac94ab0be2004407383fd1c6d00460658d59001a003c00a84b9257a39ec5f4814d0c42381401a87f900da48fc4458431001e005425c8e7b019617c474a849d0982350405980110ad210da702c0cb1ab217c4006800f002a12e495e8e7b17d205341c0862129ce10c47238d351a821274ac487f89ab3003c3109097002a003c25c92bd001a39ec6ac4deb9052073c0654d5997d2032c0a68381001e12e40208621296210c403a84c129d634d43fc806d247e22742778e951a82556c6e380b32b02463c6b1854f21e6369269ac035006e00cc6f58d2697d332ec1b394c2859f003c00a862129cd003600780150c420b3c0068be929ce351a5f4c00f002a0b3c00680cb0972188421884c11a86350469a878f0be2170415e42cf8e861a943a786930c3e188c1178be90482090c11e82371c5e381470c820b04124c8c028927f059e546a5f4c22f0c46394411f8235047638f47158e1300a249fc105932321ee0b3e0c691d6801b0b3c0658be9001e005425c92bd001a032c0708033001e526cabb8e9a801b003c00a84b9001a0b3c06580e100662fa495e949b2aee3922006c2cf019603840198be9001e0054310800d1ab2361c218949b093a3a5c9fe88091c41391e6c2818d1b8d35663c782bd001e18842e08430801b0b3c06580ab17d2003c00a84b9257a526c006878f1a9e0af2006c00d1d2d0b3e0658be9001e005425c92bd29ba3564a6a82cf1c9a0034a4d8e96801b090c06580e10066003c02593fd101200cc3fc88150c461884a588431011212740598921001a09d4095820925b10b3e065800f002a12e4a6e8d5929aa0384019874317d201043a6861f0be2392c3c782431c8e39ec74a93fd101215a474594b11ac601d404490f3059e158495d8ca89cf7526c0074e478196003c00a84b901c2544c723949b1d29391e04880330c424ff440491949ab3032c070803317d2003c00a84b90c4210c4a4d849d031a544c04880b3101235649fe8e970be23a526accd59048653e271ac241047208fc70994df1ca1388e12b91f69c4302ccac080911aca215c6e54deb9a5e537c69a4d59848608f472594df1c1d354e30f86590ca629fa2c7c04f0b1d0ba60e795c505d100560078e7b0029345607380e11a65342e0a6813f1b5132ee02580491c45005600a80cb297632ec15e4d079c8e3a6265dc0cb0396182a5f7ce35001d005606594bb0396182c00a4be9829a2ab60a58e4c951f08bc8fc926892cf03a4a5946299ba2068c6d642cf8e861d3c30f8623045a0b3c1bc43b99d5a547474d40cb801e37ac4b38e8d019618a41ff949b009a03bcae08be902b206446a986930e761f0c020922f0d361a8c30f86231976083420081d707f22fbc92f94b108e6132c38d87e3151e2ab468383b9239d2ab668a8d0a951f075c30f8a8f155a18d4598864d16512ab6a658af51559354e02086a30d4a1a4c31082a3054a0934858808a99771d3c311873b19760d5a5f7cbe903221a94349862308020a8c5f78cbb84120224a584bef8802075c3a195c10e761a4c5f487c303221a6c3a7862106ae2fbc239842d0f9e4fcc3f14bef8d361a4c95e871b17ce3ab47588e511ce63a6c7528e3d1a8e053c11f804b01d60a0c254892097d30134020869b0d461d3c34986230e7638d4a58808908e64beca2b820923d60d74080840107fe1c6ca718be71ca238f46c5823f282d26a69ff94cf0ca6193c650462992ce37ac00784b90b3a3a3434d86930c4606540c994b1011210041ff92f50e36082ca7189a917ce38f46a38e511ce6384c14186291b152f9e30f950d17d24c6432c8be69353188439d930d0861032e74689671bd6032c0078e211352570425c8d651a9635a434d874f0d261cec20083ff1aba0d6438d8d5906722fba4d4ce351352526c65d49a99c4235a44d48e351ace352c35286930c461cec20083ff25ea35743e18d5723fe356410683391aa609fc5708ad70b462b624d4c0410d26187c31186210e76488ca4f817d1aba1f0c02880531aaa358431983ff25ea26a45504e219cf63882746ce5b001d259e6f580cb001e18846a8954112cd18a6352874f0d261cec0f8833b06b60a84570862915b5259e73d8dfb1d1a375c11e8037009a01046f7846712ce57046f991671bb621fc74980eb23de20ccaeb8d91021e47ac04b8ad106ce37649d2920b865a52628f7c0eb10ae36c440488ad241647bc6fb520b8c42539c2188d2d093a0244a9851efab8237cc31085eb212e13d28b3c9671bde013402086230c42459c0728d2d012e00c408783fd21ed459e7468dd724fe37640ee80f112ce57046f988571bf637bc233823d006e013402086230c42459c69680970062043c6c881432839459e6ec80491b6237ec6f784671bae08f401b86210122459c3fc923f232b55b42185167ab8237cc0a783fd1bbd259e6fd8def08ce35c48ca8d2d01ca259c8b381470292377cbde8df2a2cf3a346eb927f1bb207740248dfb047a00dc31087f9247e459c6d890972ab5459e93f8dd901e2027ca0e49679bde465469680e51ae237ec2338e8d1bae08f401b804d0082))) (q (ReplayFast.packedGroup 6 0x10dc0c880dd031636c49828623274600342108191059e46e43a7818b0d4a0ef46f186930e76065c3e1861f24fe143426a926b025a302c5ef83c31a0503761a084370316057c0c8874f0e9a1a8c0cb85991bee00343a18ddb01ba03ac6a88def0a1a04b42998df309c21a4c39d87c31bee1a9414f8dd7039a50843008dfc89c3537c1af837a886f0d040af800d086e061c0c78d710a7237da21bc34102be1d343a781210a1a215c3a6874f024210dc1a0803b01ae1a8c0ca92af0b32138406f80dd15fe180c23c8813059e1a1c41781b71b9d20be00684210c3e33c492288a323d6014c5f792be902706dc6dc44e1832a00342868d4b0a72359a21bc341086e204c4178967032a00342708d870a723aaa57fc1b71b8d138600684e10a6636224b3c15f10af4c146d8482f801a057c0c38df30a6e35c2409c62306824e8c0af806100c61d343a7850d0242061c409443782be10dc412cdf309c235c221bc3410e9a1d3c0c381210a1a10dc06e8d4b09c23592286c03b0c46188466044e18a6e003221bc00d084235da1a0c15f001a10841a080e3086e13846ed8e390a1a064c6bb450d801a14cc71d44e1a1ee0d0406c815f09c249fc1fd8d5089c343dc28682cf086e52fc2cd815f00c20194031800d104a0fec6f98dd924d637b4208854f0876138444d80132a4d209687b815f07f63642286c34101c603940af8def1c6e100475344378682039421b8ea701ca057c6f780e3080238da21bc82f0682038c06c8d5709aa14340b08479086e2092417c50d07f643da412c7430e9a15942c1450d8682038c06c815f1aa2376c26a815f059e49fc9358dfb1bda01346c8847901ae003421087430e9a187c2b28551193e285487a9165049a4c8c0ae8cfa886f0d0407180d901ca057c00684210d461a4c30f8437104a1434301859b0bea36446a88ddb1bda37dc167927f0aa212ac93584cd18911436072815f0a19209628687430e9a180c6a884d50ac914366f786051d4d10de3a1874d0abe0d0407180d902be003421b850d105e215c4128d910bfa14cc6d54857801a187c6f98d651c7217f4167927f1b463aac9d784ab189120be00684210d461a4c26685fd0bf637f2412c0e301b2057c006861f104a35446ed8ded059e49fc2a7926b1892109c64f4825801a181c2fe85331d691436a70843786820364072800d0b3636946b18e9f0376371c42b85371b090d060af8d2d086e34fc1a0850d1a82037c4128d248a1b180c28648258682057c69688250c0a3522412c00d084234a40dd8d2b10ae493a286d4bf0b350d060af8d2d001a1084351874d0682064c0c28aff1a890d066938d2902be34b400685391a8a06241a044379a52143469381030aa20034208806100ca10dc4458825026514360af8d2d0a1a349406e8d33030a3a24695450d9a52215c1a0c1bb1a55057e070834102be06bc694415f81c20d040af94eb059e351c06d8d2524fe34c426a8d3f0c66143402690f3105d1436006861f007e143453e482f868203840d48d2a8a1b189c697434182be03a406b834112ce013404b927f1cc63894417850d1b8e12e40d38e7c8a1b188c9d18e0f001a1084351869324263614a7282750a1a032269ac097097120be07483410c46057c9d18e0f12ce49fc71281dd012e018c06b9413105d13060ee80632a4d0d0626083410d361a8c271468780a2459487b434182be036c26087430e9a166c23686870682157c2fa94070e2a35aa1a0c0db098211b434383411aca003429b81971a951a1e0068d670d0e0d042998d648d0f06bc6a644c189aa057c260818f001a0134909874d0d0e49fc167862327461d0c30f856517d234545f78d6f1ae635d46c186270c66154464f4d15835e36aa5f7c53900192fa60d78dac8983057c16784c10e2706a46e844c18c46057c9d1809709aa035c0d4927f001a1d0c34d86a50e9e187c6db8db51b8a54fc0ee84b90c66226c3e783bf1b7e302c41f808107aa505225cc2c701a90b3e23d871282bf039c68a81af1b321a1c0d48db8814b08bc120823d1a69005630f815e802311643ff400f88ba1ffa006c00f2b82003c72d861f0c460034008822f002a3ab42608241046e082471c8e27274649fc1b195a30459005600780150c42539c05240cb8c4653649d19268814b0044167823717d2003400780150972032c0528e250be22fba052c0cb00220b3c11e800d045e090469a800f002a12e40e58367014a0ff4a554d358d4a1a4c31191a31c05029630f8623045a0d8c065800f014a382c0d68d94814b188c10480a51a9e34f25f7cbef29b2365c0d18db7035606b46aa88211c3d2fbe0338063045e188c1b38d751a6249a4a518209065a09d469a42cf97d200440338063045e003400780150972032c31194dd1b162fbca518209065a09d41678d471a6b4fb4aa8482181e220825f7c0cb24d20d8c1b38e87035a36b25f4c011001a005406594df24d206341b3862929be49a41b3823d1b2a068c6da44c19d5a08f47084011801a003c00a84b9257a032c31080111d3e3ab407484c117d2539c2188d43031a12746e5955b101e227427a86f71d5e0ff471c4be9802239ec74b84c10196003c00a84b91d3e03a4756933d1b0e00d49fe8dea8983003ca4d800d07020b3c69a80111a86032c007801509723a7c07492bd17d22fbc24e94b10982) (q (ReplayFast.packedGroup 6 0xc5601d803f11fa25aa0b6c2d5002e006c4c7816d13121f7464d801b1316260c03c804100fa49cc2e189790b16431c213913282db006c4ba801b13061ac436a86f30ece00f401d803f00f601f418a8947053a0b744c5867902da1dc432c945b07db0cdc21b43158036260c0fd816d8036260c35886f30ece185c3ce803d007e010403d807d131619e43b88659287e18ac7c7909d11b614c4a27401780361a3c4aa816d13f6005c4a38a3b12ea45a4499925b1306006c9bd86591315005e16a85b312aa010401d868f0d661b5418a82e10ec205b41f6859d19ca24cc46f86fd09ca506c00d8077002e174c06a85d91a3628b22d9c3150d1e1c8cb04895502da0fb403c807700f601f42d985d324611c8e4aa816d07da17644ce85b30ba626821f6cc2926fd0c564aa816d13f61f142ec8959062a255c40983ec862b25540b689fb0bb2256448685d312b505b63b0868f0d660c540b682d50e4627e44a847238d1e25543b086d50d9e1acc01d803f00820a74b4082dd099a13242ce84e52b6233920b6c01b02da0b544ba416d80361a3c4bb95911266237c4aa8315128e1b3c35986d5007600fc020967f05ba05b437e43158d1e1acc36a801b062a25dc1e2825f07ae1c8a18ac7610d1e0c5416a89972c1227524fdc03b007e099ca48495594820f644aa85d3147a33d24aac68f13f652744aa893c947b1d8434786b32eaa16c4495920722a652748ed8a9d0ef228742ec97751479255643a87f112a92906347801b12f25d54495915314ce006c4bc97551256454c4c587711481299ea4e898a92fb0f544be49f9a47649ea4e1c03b007e23f24c3c2672a0d25f61308b8a92f70f14391468f8d1e0b5400d897d12f61dc44c589af2e2e27ecbaa892b230627e44ed959f12d228cc543497d8076010449e88750fe25d54b87895585aa006c4bc899913f245a44e1959f12a925ee00d8a412e62480c4c3801b0bb2176c4be897b14c714845334a4180360b5c1eb85d912ee5e144be468f8d1e24ac8a9801b131218d43b882d693f30f549bc468faeaa27e43b0868f12ca290451c85cb278a298a347c01b131200fc18a916913b21a3c4d54a4180825de251dc00322f928de01e803b03ae16dc0d04a33884e16c45134a31a4e649944e14a2f8daa1bea513d34924aa4582397c5c30e5d288e21381fb07824242397c03d00761cba50ac2d5136d284654686591555282e02392b893d300ec0208f0d226e129c8a149e783f65eb24e4c617248527160dd8f1a92ff40bc19e904892cf40249c98fdc91d34194b538f8690fb052c7d34857850a252a417c7730ca645ca00dc07b00f201dc03e801a8e5f075c0d0467d8d8248a233dc61711f6210c94746758eca4ab2324c5c30fbe1efa2a8c9bd1342172c4ce43ed92de173c4ad4351a6f60f0439740d3a18e510202bc3110ed216c435f835080ab1e24001831b0cf9006e02a808b00ae034c24a82b70cea015caa5834f00aa022c06981390cf616dc1f68a27092a1e9c02085930e7a1d443a2801b0a022abc324929b154a19dc54884270c9a44ac2a88ffc80371bc400d84d90c92114a33ac0550116015c069881307da28142ed867513d1204e01d8041184d19ee2ed84950de2034c90885b70e9a165cbd889c507ae19ec4ab8a11084e0b544cd8e8122c11a1e2d889228cf7098c9b291a714461abc2d887611422481c22396cb142919d602b849500aa022c15b80d28903109c8b040d381a60eb62e98cf486a30f0c8b883ac81a70fb453a85d1144e45ac8b785bd0a420fb4560876101a62e1c50240d387da2b042ce81650d7e05f44f182d5137a0c441e187b31256460c1d8825f12de0bc4b3f405780aa022c1f6834f2a960f8402b848101a617641f685cd14ea2b042d3867b241e278c0b7868707da278c0b78ac10ec2471c55286f10cea2abc36988130bf60d441d38ab911d228143b986530916499a409c6d307da278c30c81d70b822814b838483269e233cb5c896e8d0f00f4020901b203e3dd40da85372016409430290288cf745740c1467585f61f8428086738cea1c7a296c6b3240d034e1f6805501160f8402b84810bb217340698a74890317642eb8a2681a70154045954b069e47c40c183e100ae0fb42ec89e302de0fb454891c7008257fc5028675234a109c810405787da29342ed8a0b01a6015c8f889c880af0f5c02b82d5133a25648e38a3710fa5122069c3ed149a471c51b86d90eee291451e875722ba27241eb83e72406267449f831b01a614b21f3c3d706220f0c33d40d391aa034c51842d580060c6cba1405784c61b34a83405587da0134029805509b6461424a848b00ae294450483e713ce17340b78a790a022acc55e965f1529015e028804d0d561a7c16d405580a6014402686f1230a1254ae682d505b60b741e88053009a136c2ec85d3145e140451d8a412c2628ca005c24b08e21904339400780aa002c0048007000a015c19e848127c11856360897e8a1b091c1fa837489c308fc967443786763eba1a0c6bb28a503760af800d068203746c88195032236ac29c8d6e81bb0d040af80d7001a1084351874d0d4a1d3c34986230e7610dc0c8818b032e36c46fb87c30b32378c1de80dd274613846f784c501be12946a8850d025a185460183a51a6a379a30acdfd0d0e0ff430a46878b4e2eca270c15f0682) (ReplayFast.packedGroup 6 0x93c1a394b70cf2550c36f8a3e8c8b117c01c80e902961fe22d9c03301b21fba2a8c15d2e31151607080e91e0d14f61ba936f06f114c63b8877719a1133e14293e489470384aad44918d920a8c14e86a103e24b1221bc6b704b60b84143435780060d5a16ac189022e370ca46809f23e245bc0c1420b8a8a1c9429e416d853a0a8c0f5820a818b005c8c692fa80fb0de4160837a80f7005c02789d680f31d842d392c30a5501de014849128ae2974266401785aa005a020c6910d420a9201fc76307864fe201ec6ab099100ee170961080371d8c6724017818a00fc0b680172ede2b04557803b13c6564400b801b2ede264c01d89e3018a05b4560892b23060f4c9bc403b802e00fcbb78aaf02da2b0435980c50ec6006c4c986d7007a00ec53a804112de27ec50292a909d256c2020c16d002e2b0400d89932c122a4201ec0170036264c16e82e12cfe25ba01dc16d002e5dbc560801b1326031403c80770076010403d807d007a281427c89fb099e25bc2ce83c704b64d24b039224807b5dbc0b68017158200f401d81d7146e06644268a4c862b1accbb240c5818a005c1f189bc818b005c4de80c50fb62684aac85d1133503160628017125226f2062c0170f0626f201fc017062a5d6c01d803f11fa05b400b8041158225bc1e38a9103f64244b8780c4862b5d6c4de416d862a4d8c0b643ed8f061f2218ac7d502d90ad63b3935e82db005c548816d15721d643ee8aaf0cb21ac400d89930dae01ec03e8679007a0b544de82b512de59fc16e83fd0df62424449862b07da439419e8faa856b006c03b803f00f609d417081fb061a42120b6c01702da49cc502416d802e05b44de8ab9152200fc020849d056a2abc4e1896f03f6031484f42b5893a1cbc03b807b00fa1bcc32c86790a2a27a20b6c01715721cbc548807700f601f4b6b97990cf214545578a050cb227a2062c017084e281200bc017062a05b436e80c5056a1b34b3f95070c6a2a1c16e82670d62276c1ea8437153a1934a189202886f005c15a80c505aa26bc366950704ce276c188816d07aa2a1c3b38617062a18d435886a104b259fc16e86dd0f3a10dc8ed8941127e5a3448987850a32287221bc017056a03143669507062a1a8403e876f0ef24b942288a1c856b03144b4816d062a0ad406282e10c690ad616a80c5056a26ba19ad087086e3bca15ac0c512d205b418a80c5150e01dc00d807b061a00f401f81fb210e3e2c840833920fe0fcc29840c5802e031415a86cd130d0ad615a80c500f60c540b6801b00ee00fc18683db0a6203140b686dd05aa1dc403d831500fa19e415a807700360c342518551134a1d744ae803d008216cc7cc8e31066a430a2d9c03d00760a1419e8ec88aa300ec01f87590d621964842945b1de2432419b8856894701dc18a801b00f60c3416a816d007e2a044d5896507b607ec29842b5818a01ec18a807d0cf20b540b6803b007e010416e967f056a2a044d5896507b607ec1ec887305063b9215ac2dd2cfe031403d831500fa19e416a816d05c225744a583db07b219643ac8771007e0104b0a8873066e4262062c07b062a01f433c877105aa05b401e803f09460ad416e82e12cfe25744a8894b0eb219641ea80c5277e0cdc19c8f8e89471dc400b831502da00f401d8a8113b226ac30b875907aa0c44b98893d10ea24ec0b29641033e16f451c42b580f60c5403e80170cf20b540b686dd09461b34a8382590d4215444ea83d5293a250449f884f11aa5c6c15a8a55042220bc53e87870c89154603d831500fa19e43b8816d0dba00f43ac86b10cb2584c37d945b07aa24244cb889307da18aa251c31502da006c03b807b061a128c4ae92e712a1128e03d831500fa19e40b684a313aa26941ea8a70894700fc32c9613210a0f540fd8996886f0a148654017802e0c54555816d003601dc03d843705ba0c3455a8a8d002e584c1ea959f13bd10de00b8315155605b425182e1086d128e00b816d156a1dc425185b31209128e2518017062a2aac0b686dd14221bea251c017062a2aac35b8437acfe25aa18ac4a3002e154421b831500f200ec03e8ab50cf60a0478087e10b16431c77f467b802e128c0b6855105aa26dc55a8771018a277c01f83db07b2423a2a8c017094610dc18a816d04fe0a0c50a8017007600fc1e089df07b60f6477244a3886e0c5401d87dd094615441408f008aa30c5421b87dd094600fc84a44a3807600fc9504437862a00fc0208437094615441e087dd0cf61c8c4ea833d146119ee18a8437094605b401d803f0fba19ea391c03d007600fc7c882851d991a3e19b83391f2119ee1ed83d92c71154625196d70d8a1f14611971b0aa1128e00b8a15002e128c0eb85d314dd128e00b8315086e0f044ef803d007606640be85d9148910de00b843709462a322d9d15305ad031618880c48947005c21b82d5136e05b418a825b0dba1e7435e81fb251e19ec422889309464582298c3d92105128e23f803b007e010484a90811dc61c5438584a3099227fa21bc2d5062a01e401e803f008201f43ee921f1cea42547d891090eaa0cd40fd84270a6e266488a91e50b150cd63ce89a5150e0cec19a87710a6e14c49dc4315807600fc47e89690ee2005c4ae861702da0c54b6b894b0d8a1e743ee8c9b0b3a5f0416b893f12b2146c98996bb218d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5941db8c9b166e5e14b2f8b1897172e2c5f787df07b645fa5f7c3b72f0a2f8e1d98cf4975b302415e4b8b975a2e2a5efc5cd19f12eb61ed917f0fbe2e5e2e68cf497171af464d9785076e336c66f865926f6224c4849785076e326c66d91f10e4a2e0a58ec6bd20792bfe98c969328652b06043932c93930c444e44abb8eca1da45f14ab98db21b549a94ab588ee106620c842e955f041497b4aab82065442552c03301c61ffa250c6b511be128447b43ab87860eaa551c5bd26352a7e02881e914892a6e12191c4952f0c6c1ab4a87806a051407387ee94f74fec8e3864b194626b46264a5b87c257ba199c617067a0cccb32862e949b119451cc14f2a5528d6941950b27e527d62418abb0b5251e229fc53f0f2a269e091838106b1261637186c50fba1c5a4a2c2452d7d22f636287dd0e39229e17083508137026c06447078f0e1ba4b6491fd08a24df4114824b114e1d2450884972606138c23d80f30e0e2462453d37d23fa092c11484510f0e1ba4b648a870ab658c409b815713d22a94271472585c25972316c79f2f55121e063968125f50a2635b8288875300cc01c85a509061ad495b8486868703dc18641138226595a086c8b7021909b61a18a3504da2a7c01980390b7a326c54d8a9714f650f447188a507522a8cbd397bf14b627d42d584e9095d0ea61368a9f068628d42de8c9b152e00e453d8a9b287a236c8a9894514fa0ea4605434384da2a7c1a1859f0b4a296caff89f486871c944d38a7b0ece185c4538c0b06221e7c01b8039006a146cb5a88b9116a22f492d882d10ca18b41a1878d1535258601b80390ece18ba453d59f0072258445389a70a361da4b5a88b924b6458453d48a792c209b454f8ef713ea1b0c1368a9f006600e477b89f5090612c445088b7090e1d6c54d472584da2a7c77b89f5006600dc4cc8a7a890f146cb5a431d868a458c146426d84da2a5c18e8a35090e258439a872513e91cd63b085a70a365ad445c91e7006600e435f938a8e4b0c1437184fb018e2214ae895f72e1d121e3b0831d146a169c28d96b5116e24c49aa431d863a16743d3826d152e25142d885ad13ea296c36393f30e6a2934a85431d807200dc9288a7a84db0c744fa9755126222dc49991e7063a27d41368a35006600e401a87610b62150c257851709d2484452d431d8d661bcc18e8c0b15561c9424389608e4b00cc01b83c515690c7618e959f12c10c7618e89330ec21e646728a390b4e28d218ec76124b61acc01c80370c5e29ea144c033006e4f52136c6f31556302c3598033006e00e42d484830962227c45391e7119221244998abb0e4a1d8c2c889a702ca0c74b0f83bd12c20964136828905c22612555ca970d662aac55787c7126e4eaa555c6b3006600e455589f50b52120c25891e712665d52557ca970d6600cc01b9383130a2abc4b08ab584be0a34423893327592abe54b86b3006600e455789f50b52120c3da91e909612abe01c800d28021e942ec8aa2955700dc01c83c512c24f1453d8a5b0b464942243ca7b0d7200e401b875f0c5e224c4988a350b76468454b93c5090e296a51cc945078a28e4605458fa9ca0cf441a88191275005e00b858e954b005c67d408d802e023254ec017245d2a4600b8c34951b005c65f4a87802e4b4a390c0170e412a0600b91ba94fb005c8c04a75802e5a7a4e7c017139d126600b849894df005c94c4a67802e58aa52ec0172ca91fd600b87f494ab005c8c64a4d802e5882522c0172c51290600b960a8a23005c2884a3d802e48e2190c017064128ee00b91649473005c8a84a37802e527a053c017014d28c600b9434945b005c9e74a1d802e47b250ac0172711284600b9296940b005c94949ff802e4a524fdc017230d27e600b914e9237005c48d49f1802e2eb24f4c0172411278e00b91f293bf005c8f5490f802e243a4edc0172339276600b91968063005c018408b802e022a4ebc4a71da92756141827f1d79270e141827f1dd11bbe780828121291b9e37786e7045923b600b847911d926f690281c303623f9a4dbc089097610ca4d7c76525090046025801093571e7c4f8403f862200fa4d2c7571929078601b81e084f71a0c13d49a18ec648524aec6a912b90d4612f8350863308c418c499d8eca3f624cdc6bb2f6d266635d8b96932f1d5c9e1416b878205aa4c9c6bb2ce524ee09e893a931f0414a88498b88ae559225cc0f10971001e1428006931308c4abe44ed8f0613b2425c31b1095261e2918c84864f0c9cb73498380065c0a4bcc003265525de00195ae92eb000ca1b435d80060d721acc00306b11db6001876c92df000ca5b496b80064b5a4b4c7e12bf925963b99458891b1b1c24643318ec20cc24aec69925b9256e3ae969692b31d9c93849578eb22c720b5c76702d525563b195f092a31a5cba746f58f3e1bd24a7c759287d252e3b893be928f31dc0064255802e11f412a923c9277040c09549298c824a6a489c00306bd004607480108947129c2514905920a417c0e48f42920b06d40d98f5a87571fc443a8311285e1a0c1d5487386fe0ddc08d963290af013402984da909b3b7c83684a720c920be0a6814b0f29204e76884a91ff11de627c92b509b6491ca02472f86d61d4a1adc00306b51c8e0068d3b094e39f236fc283129d19ee00b95548cf308e4156957c868f) (ReplayFast.packedGroup 6 0x60a090c12113bd37d60dc90069a6b06a469a4df1a0861bdc83b4ded83663c626f5c0e908ce492269ac1af1f99259e4b38d351e5a070c7e24de783523f1a174c0e705d137961208239047e37348454dcb9b9637361af8d4e9b9708ec12190849b4f40ec37b904e8b67369c2d94dc9906208026e2c051048e022a4bfc97f06720cec81849bd937a3d6c82f81ab1fed36fe07280d91ec92c1e1218b0690fb32fc43e4db981ca03a47704d8381d2360a6dacf0705da3d926d4c8830162023c7ae4b2b809a2caa1a7c34f0191369e40893d89a7f34d469f81b1035a3c626ccc20507360d526cac24d04a60d526c9cd931b2a039406f8eba9b2b3b7406c8f3a9b27038407480db1d8536168068f43036e3f9a6c1c0db1ec935962398d649aef3ccc0e28fd68b1311f42c44d758d661d5c8f04d6581f235923afd1c30ebe4ed2235c05308d6022a6b8d005035a449a56dc28115b535be01280c89acb0d3cac34d638c461d3c104835a801f012c0074d5781e6349a583c4692a09001691f800501612be607c85148c8b205432247a58d8e5eca34acd630d2a35542f385e91d4215540d78da68e932c1c57c46958e9237c42f08df91aae35543d387a50d521a9c34e86950f46174c2e689f91aca338426f85551b26071c0dd8de91b6620840c78de505460f1458c4d6b8a9e285a3a4c7491ac71e9c2ee87a50c791d263a48d6307e20fe41fa85e10ba61e943a586a90d2a1ea43d18eb71cf2064c0ca83591add1d26353869d09be03bc26c84450e921d0461c8d630e96174c2f28d651ad6157c0b09647011535be15191409acb1e9c3d287a91ac935ae2aa8e8505aa37341d28e689acb17346104d639ac639fc1fc8ea89ac71a9c34e84df038e07046d382d51b91356634986a30991355e2f28df49aab1a7435384d88e5f5264001872e8697000c1a587529aa30a54b384d4f9a9e35441208233215935466a790a5046e42f26a7c235048608fc8534d4da15e08cc85f4d4b86720cf48444d4382964862537c157152125661918a6e8ac31e142b045958cb2440a1a8c31107820d442ca89589a7f3f2c80481ab1e5d34d669a81bd034e06e478d4d3592ce06940d18f208e5f154c39749d5835227164ea81bf1389275679681c51f891bbe4ea8f4d1d7e0a147a24335866a4a843774d29a5fe302a693c4730a292c7e07b8b1e9a4b194c481497b84be25ea67dc7d523152f4e3608bd2998311a4121878f2b1d32fe0a4814d029e3df264fc02501a9327601a94e8992b222c4074c8583d20b140288477235658044f1954682330464a3d458382c2160a629c08519392f1e0fd928f24de4e3a5dfd06109563b723ddc6930f752cfe59f85cb0b9e2c0a59fcb190b922c32596c5f120452cae078808a8c7b27e431e4b29809e01441ba4b2780a2092c0454b258aa60dea219d55f2e9210ca58dc0f1081113f628184fd01152c4634b8691009a014c2714b07960e172c2e78bbc960f2f1c2ea8bbe95f32f745e885c9178923863b2876917c90ad615a88e122c12bb61428adb8c4e05f2564c08301120c324eac9d51e8e0a0476049f98ba617442e68c9092bf17a42f3913e90b700e401b80331dcd21665318c0a8e571764629420b884e238c45d820a859b0b3426986ac8a5f0f6456443bf87b22cfa1d0c3d3168d05f642c8b2d02fa174c58d417d82fa24f43f883be82fb2164596817d07a2176c58385d907422c421dfc8590e562cb21d1d08f21be0cec7d643a1aeea2c920bec859165a257c1d183a115da0c8c0be85d9162105f62db817d13f20efa1d0c3a116562ca43b0885b074614bc56d831b072224543f0835706b24d748d58123126233a445b8789229a2c1a297c859165a1dc43b083c30f6224ac8a9918307ae14ba42dc3a11656216c2d38b1090b716741d08b2b0b622be442c8b2d2f06176c58343a3963621642e98b2c8743216459683a115f20e8c58d85cb25462c421d1c3a12bfe2be21d0c859165a1e7459487710eb632142e18c951622120c28d85a5193e326c3ef971b164e45fc75991190d5e1b5457683a10746216a64fc5a50fbe44a264acc850b6b1f7c2da4c8596522164596895f1636431c2d58c85162229f42de916f15da158c1eb9122990b21642e58b2c863f0c7c1044b25a4062c9242cd36310b21f6c58d485987c632149b187d90faa2cac5948c95164e15b46568859164932569b187d50b5a2caa642d559160d2fbe11f924897170624823472b8bb2174c2ed8b1116362c1c486929115f25d5459544f78d2213da1dbc3b707b6235c1c88b8b2b490ede39583b717ca1cac1db978517a22fbc3ef8c298b9a2f725f7c3b70e565c7439583b726fe1a64bc28bd12b3e2b8c35e88d702ca473424e966b084e264c5f788cf17e2479cb9a8f0927152fbebc283b70e562f44b2f8bf4971706344bc494f966e492c58047b78d324dfa395d59f2f0a0edc5c58bef1852333466f81fb076e5e14666876714a216742e185c51986317c2b88c350e565dec9bf91cd07b6235c1918a6f0d321aac138827302ea06243db8031080e261c1c09735129e336a63bc51b0906109c9c78c3511c6179445284ac986b109c955938e98532e2c2e18b9697df2e2c1db8bef0b862c8a5f7c3b72f0a173458c4b8b876e2e2c59688d72f0a0edc58c8b3b17de2c04613d5ff172d300e3cf964e97df)) (q (ReplayFast.packedGroup 6 0x1d4410e4f8788ee2c9a7bfc31b06b13df617d95ce9ef71a64350871a9ef31794837412b829204aa7b3c1bb03823f72750c7051d41026e31e8a9d01353beeb56863c92d719644b54c2ba0a63fbc0d1901497b70e4477d8a9697572eac61583c724a52eae5ed8bab078a2b62615cb21078230aa7b1c29508051fde3b183110fed3d1eb36911c8137026c67a4f3faeca302a75fd6011d7d370612193fc95ff2bfc201474b9b823d9a3a0c7410e960de2750c70d060a3d1a6f4c4ff0a0a46b26e0cf630be23cfa66bc7e308112bd657a8ea115ed2d9e03b81828137026c4fc4b0788e6133257fc3910261026e04d850e95f308ac1ba4ac19bd23702294c0032895107e39b95948137107c04d85288b2f1b4c57f4529a5461f8c380441f892a165c04d841f0a512a7e2d6976a948b053c583459981f23a12294c1770a522b0409c849506360e4454b8593153e1d141bd452f8ae215a45b945299582335c0988af90341107e04d84950e02164c3f1873d26350fae239846d083d026e28784fb0a1e14bc0ce80f90f4e125437185990a52291404d83eb0e1a2d9c2064a458dc61254364891a8a5f143c2978177148a2d9e27f8505140a056c8d6839b02612916a4783e10a0a13fc24a8a930f4e4b542938701148a3c742c98b6703da1d14ac24a938e1e2a4a7a2c399072e022a297cf4d04ca29121dfcf4507ae0efc1e3852e9e8b0f5c7a24f7588b254aa7a2c3d916b1339e1e183c515a9178630b87a1062259948b0450f8bc2143a4e4c7a11391335e041808702622812384ccd719cd1c067a28f748a1f143c2f385e92279143e83885e520d91426287850901150fae380870883d707ac1f54f7784ca00c27bad0790bce451a66bccd720ea17ac8374f4d8f4e48022f0c5df0bc6178483547098e123d1e07c809a9e8b177c2f1907496cf1c045b34f418d2e1a7c38e4d3d9a7a2402649c6c5192537a61eb8de89e6b0cec1408ad49a83003425584a51a813cce2cf85ab18b53ca60068421018e3a025b3c7090d5916862d08b5f0b462d9a197c32f278e3c7637184e29e3311f423c871e9d37003423184571d3525561e989549e1b16f454e4ded9b56373c0d18df6860f08a401842fda27650ac85b42f785ee0bf4045430186020c1c0454c5798ae109c6624c1797f62ba460b8a33175137a61ec8b549b8330ec1e98ba0924716b449146298c5237ea2f9c48b059217ca677ccef0bc2178c83749d5837e3cda0e1c1c703923caa0dbc1b7038606e40de8f2a83873cc40e18fd0836f3d6c7fb81b72039271644a843a893727544e281af1bd9126624d84989b6737046d981c11bd13c261708af09d9b1a9c7738eb49d8f3b347634eff9f723ddc0dc8f709deb1d5c2894ef1804a595a774ca7506f13b9e54e92449dc71d5c8f14077817a01da439c75110e52d8e22c8b62935f16a44d7487d828a21f24eac16513a91d7e35c875e8e4b1adc392450d872e143276fc23127b5261e11895d4865f1b8c19746e7848a1b9a249c493130d0d4e35d83529b431b5cb4645418eb615023acc759276d034e3ad80d296c703946d043e78ec60f9a540c6d316c51e163c28a809bab433c0e090109b9b37fc0d48dd4834b3dac83c81a520511eee3dd8f349b8306a40da8dc08f7706bc0d98f26843b08741bd47b5a076051c7bd46a78e761eea34ec69d0d4e138a3a3c7b50ec21d1a6e5cdcd1b953b3e76782811fa53b76245966309b131c623386688c575a4c3154c6d98da31c25dfd1db23be28ba426cbbf109939f677a84a9095643b2348c6910d320b4a5dfce7d177d369e6d3904a9d7f093475f4edb806a49da75fc31f041d31e663c900d03763f9a63cc1a91d7d31c663c8c709dab062c6c24ed1805a10ba766c1b3035e3caa764c1d70ac53a267448f409d8f3f9c0e28f42859b0b3448c4ec1847608d483e4d779d8235da761c48300f13b060d78f1c9d7f06bc7e84acb98162b74565960516653af618684089cfb12a42528eda9c7339f471c4ebb81b6038476245a18b5e16845c04b61971a2ddc2d48b609cff39fc9b14ea99d52437273ece7d1f2e0cdc7c54abfa60a2afa759c6cf05453aa6854863321a935bebc693171ade04c2750c5a1162d3a4e86d8fa10a72434a6c2ce931b093a5623c85149d273a4c79881ab1fa13a4e0d281a31e553a3635584d89d17125424585c69d1306cc0d78f289d0b0264064403d8d3200f2262c6930d461312740c6930d46133218fc359063e0d52090c74f0e9a0482190c32106b139fe3ed85629cfb38e419e833920fd39ee23a95469a7f022469f4de5810601fc2c34d3f810a161a69acd3f1a6a37926f3c5271c051b9e0f486e69bcb06bc6f34dcb9b96379483f823d217937c66f8906c9cd3122cb114e5b8d261a941524e4d8d261a941514e4b8d2e4cc2539c69114e531b632c865318d9392630b86191a09391e358875928c651aa26ec9e909b938e684090b906763e6214dcea51c1e2bb46a0429385360a4a71bcb3907862bba4bfc97f1ef23df419b8f7e9c5f1acca378df89c435f34b378d029bf31d8c3cc4027804e37e270fc6591661372e6f28dca90ff1bcc30f866f10fd382e01a803700663b1a702d03f038e3f5a701c0292ce934fe0d481af1f9d34d637b8d3495a346e4568817c9a67003414e8d331c6638f45768e0292cf34fc4b34df98056) (q (ReplayFast.packedGroup 6 0x209c91f84a309ea5d846a78dd9009234c470b86df1b6d13d60a686930d361c6c35282a31c4a3a7c30f8623293208346e5862909ea37646888be713860f0c4a946558d262a2435282a30bba003421094df1a662b4471a865512ee526232ac6930d361c6c7128d3509eb3a7c55686291bb2251c5414081819616dc2e1874f011a06644cf808109ea0d6499194e31d2e18443f083f717ce06d474344f587fa33ca040c80d1d3e17743a1869b0c3e53343378f550de63df4b1e82fb0caa11c46c994db1f5e3a0c5b184f5104a0fbc3e58723077e0202679c00d084233ca4cfc80d1d3e1774006803908421a943a786930c4638941518a891a860d64706820d1b961f6ca718ad1249202042ec899e9a871a4c54486a5054600342108e5f1d2e350c1f981b51afd350e3528693054632ec544c69b0d26187c337930f0e3920964068e9f0c3e3a4433784710de619540228825001a10840af84f51c3a350ca634645801a01247158e191c022a2471340cb8b8200343a7861f0c46065c0c78645019653349d1835d0fc20ff4a718be71d5a14dc6c540cb8b82065c0c786450bba4c3c0658d0ba78e268a065ce25032e20340c78e9f001a00e4352869304ea02ec14f94f70196342ca8582a9104a492417480491c2d342e712880d1d3e003401c882529b649224efce5f06b119162ee861f0c46363c9d189df278e342c20382c129b61912685c5dd278e188c9d18abf101a3a7c1b394db001a00e46fe8d0b1c1d277e31193a301ee3a7c34d861f017658f417889df0cde2a3c05f880d193e536c6fe8e33801a00e4707c15f2491363e70684091b1e4f1c1b28abe9b1f02ec1b281209ac3356400684210c3e363c72d8e73105731b463744f59c6635840e7882b113213d47074e33801a00e40369249113a13d46f74e0d8d361a4c30f871d0cde3834a5e86348cfb0f1433e4e099d5614dc6c44d7d9b4637ca572c4a7074a2b9269cc74f06b2367c6ac800d084238cc6be8e091a72363c79a8e449cc714cc7574d879b0e003272dc00d1c12189c7394b1f963e090c11b8e18963f394411a8e2a894700347318d39094636f205ec0bd031e0482576ce5b001a39dc75c8d4915da385216dc69b0d4a4f1c16d8b1ea0cb39dc6c6833d1c29413e2e9808093871d3c1ab8d3329322b6c4e186f70c513f6e00697391769394e13f82831a5d32ee72f8cba9baf537c65d4dd3801a00e40af8145249135e60a2814b1af119160068dfd1d4e38546c68dd31ca608ec322953299771a9434982a1001a10847ed4045808a49fc65d41cd9bae46e40e6817c9d2f396c827800c95b7003469c8e0915b639ca733c5e71ccd371e0af8ddb01c634b26c3c5330a72361a441c00d2a02220c6e34e5f8c464f32712c15f1bde03ac6ed4df3801a27ac2138a129abb3a5c0064b63801a10846c78e631a7235745b18e5e9bb3003401c87f9249248fc6f78db12ad634b26b0cdd704623762685ce15046238b2556cd0b1c4905360a68aad1be5011602580451ac13a7e006845f08c23a7a406d33d1019418675185e91bed413e6eb8de31a5a2bb46fd414d829e05346ef4e259be6050c6c84d978092011c6cb4e0f9c4a08c4707504d80ea01bc28a504b8ac6026a824d1b1152e0dd43c3972ca08b18cc50b4a59857a29643278a609fb7472c71f817c9f9b1a6c3498fcd0e31200603a80731001366e6cd8ddf028236426cdc13f0296366a054c0a9002d3f367f2871c9f9305040a58fe69a9b3f346a64f719ee206ac78b4df586ea524c1164c2ba24e448c3c790e8834f30ac0d38df51fb52cb65969026834f06b40d38fc89d2f115c2308e96a083187c3d3849527291e563b893a70f29003e11b800e9dd31e247745037920249e45f3502d9d763f1c7704f0b962a0b845bf4f099e122d6a42ac83d10a90ae636e82b89e0f3c1c78546418c82195a29ec7890a7940ae8159037046240b250ec55d00a628727e0cfc1228a14dc89a503d8f1e5b7a7d1cfa320d611848304fa388ca117c8314cbfa0821e3c822487d90fa32fc7d1503188f20a9a7d1d04d028e052c7c247078c3e1c1a7c6cae315b2172c56b4d4b9a963e3419b8fa2a05f0944103502981d64b225c8c6530cb22e420b6c6cf02d940960fd86bd0519408e121952a86a30d44881462b8d6218aa78ec04d00a63c72810c7570ec62f0a183c7870d1602742268306a03f22dc8a6501b8b2a19641a8c3d106a10a2e35b82e104b60a2a723c6591c8d14762b5936a87ab09841ea851c9a23388468844338fc2059a20bc417086540163ab879091b31fc467246e791b252221adc6e706b53ff65408c0a9ff319649bd4fef8eca0d027ecc6531ae916ce02285b28e431b8c42b869f18ca1c8234fc6970d3e1c5a7e2cf672012071c7e24fd196523ba27e7c035264e263a7e6c235047e42a27e3cebb01b23d0a6acc00d08423562765c03500663b2a7dfc24f040d3ebe3a78e8306b93eb62d589798ad215c4626432192f2380c190495f92be3eb2596cb2d20193c1e77085f11e0d3de613194a692bf257c7bc4fad92be41d27cccf99204d3eae071823f100d3e9e23993008e1b024404a8ec48e0b134c38687052b6d3e6686c911521f23c2c7cc8fbe900f0a0c40386de9f33263c9c686de93b7276cac24f97812e542c11280309f1f1b143e04f8b89b2576c26d421d8e8a) (ReplayFast.packedGroup 6 0x2a416780bf011a094c6f440bf84d634f205ec005032e02fa054c715053d0236a5e826b05790206002819301020f3400280450d261cec05485c5032e063404687bd019630543ee862319ea02f410480892f41032e6e3800d08421a6c34986230e3653b425184f5041246ac117933729ae053452f8dd8817b00342108ad11a66399c1d2951881530f24040c005032602a400280450e861d3435286930c46063415180bf182a020405e94df041a46ac09689ff09aa156cafa93d6817b1a9434982a3039a34cc56d8e5302fa02f467a4081815202fc00a8080817f1d3c39d874d0e8600140c684b3008a35642e340bd801a54642f3922a8153065c002c6930e76001405480bd08021ef205ec0a9000a02f405f83fb08020cba05fc0bd0152001402287430e9a1d3c39d82cf1ab2062416040a9800a01143a7861f017e0f340ca80a9019634cc1ae8adb1ca605f42e282a129c62b7c56e8ad9181a2b52150c6930e760ffc3de40a9817e1a4c39d80a90f7902fe00280450e861d34352874f0d261cec05e82a3017e032c699835d15b6394c150808d03122eac25983ff29c6173456b42a18d361a4c38c8628817f1a9434980bd0546001402287430e9e187c311866f0db60d7405f801507fe34e4046871c817f1d3c3528693017a0a8c31186db06ba187c3378005008a1d0c3a6873b1f9a062425982a0817b0654002c0450d261cec00280bd079a1ef47418faf0bfa538c2e28fdb0faa413a05ec0bd008a001416d87430d3606641ac846d26463a5c6bc93291d2e003421087e31efa0bec38a80bf151e4c1ca6d904f1c6511b600280bd07fa0d6616d832f05b6003401c8dfd1b1a3ae46a4815f028a118c57693d11d060cb413a93ed268a06bc71683671b5d0cbe9918aec85b71a6c35182cf268e3d52135cdfd0bce3aba05ec005008a1d0c3a6874f0d261cec0c784b304d602f438a84bd0f7a171a05ec005008a063c135873b243e0114002818f05b609ac3a7873b0e9a1d0c25986a30b8e33d405e94d70c760cba135c623274609ac3a7835d06b2538c5f387131bf50d6631193a307fa18a216dc0450e9e1cec3a68743031e12cc1e686a5000a188c9d188f50b8d0a7e99487e284d743bc1678007a9ae33d2002c00d00721a94349826b053e0a8c6e380cb039a34cc56d8e5302fa001c23180a505b6189c3798d2f1ae60bbc0a28853000a5302003ce53001a384c6c58d47274208e40038145084a327214fc0450e861d34352874f0e760a7c06583cd031e47fc160c4b30b8d0a7e135873b08da1d3c16080450e861a6c3a68693031e12cc32a94e30d4a1a4c14f874f06b20034210946517ce38f47398e130c8a09fc4a6446d808a1d0c3a686a50e9e1cec0c784b308da1b7c065446d8e9e1cec3a68743031e12cc13582c1008a1a6c349846d0cab1c6c25e87dd0b8d11b63528693053e0b0434d86a30caa53d425e846d278e138a32ac2c10d4a1a4c14f8743008a1a6c1f987cf0fc61714685426b8582011430f873b0cde0054046826b243e1d3c31186a50d260a8c36d835d0c3e19bc3a186551a721c765d59759209d1b7e1e691ff0b8d09ae30f866f0e76487c16080150e9e1cec3a68743031e12cc02285c719ea02f413594d68cab187caa1847129c10b06022869b0d26195416087190c52032c72680f9097a3a5467942c18c3e0b0433742a18d4a1a4c150869b0e861f2493c8e3f1f19195634d86930e3a34f475385e91bf917f6349873b0bf919167398dfb1ca2384c6c58dd102be35e411d8fce8c533ae400684210e9e187c8e5835d20ca2f822fec3fd0f79166e07f8479147513d6349869b0e361d3c6998d6106ae394ca4c82db0c51128e349869b0e360034a6f8d331ac2394c1f982db1d0e3a946a38ae51ba10f2639d861f243e19ba1d2ce5305b7187c0be93191c3e2cba160cfe5152507363528693053e003421081cc82430ffc1fc837881971d3c31189df041902a634d861f002a22f433740818c3e19bc7e6869b0d262a4c38e4045810217ec0658121059e17d42fe85dd0d461a9430f8623032e063416d814d080e0b0458f8dfd008a166c26a80a9297d01166ae80451c650b6e16794df15d9048604085fb0bfa032c0908fcd081904862fd85fd0c3e19bc0cb8dd70819032e04085f50bf633ca040c0cb1ab21a6c04085f7001a1a4c30f812121de1c5c75c8ea71a92251c253882a8243032c34d80810bee17e435286930c3e503433782a319761032065c197010217dc349869b0e9e188c06593a321de0d7438b9037010217dc34d86930196188c9d1874f06ba43bc38b8e7701ee003421093070bf2177412983ef02c62a4402285c1031e04849a793c7157e0d9c16d41219c2a1a6c3498717151e363419e8dd317ce37ea065c0810bee17e4204840d0b82063c06593c706ca126a065c0bb024218eca70408183ae170474f85dd001a187c0658081031a128c32a86df074a37bc6968e971b6237ec2538e83012231b413a9240874b053432a8e9f0bba1d3c0af81cf0c22209c1fb923f10ba13d41d28e8306ae526455f927f163e19146ec43a584ea367c441832d1a5634ec1d283c88dbf537c1fe8aec8cab187ca66861089eb06a46de44a3810202340c680cb0b82170c2ee8a890caa128c6968de31b6221fc6ed8fab1bbd128e0a686a50d260a8c7128e9f039e)))) (q (q (ReplayFast.packedGroup 6 0x18fa2cdc0050d5915e600287528abf1b0435f8b00873b0e6c1ce851089fb0e6c1ce84fc89eb098495844f191aa1acc3b086d32912265c65696b30ca608cc02485750df203ac51c44ef8a620b5c55c8b7d16fe2dec8ec96b3132e0f441c082110f124972262caeb132d12ce1919159239a3a321eac8af2b190d661ac83d48947336c2eb8cb089330014970955288db2de48c9442b836a480a208c3d707b22d5a1eaccb70bae33821e6c2fb1f3d0f2624186b30f3633944fa9339126503463b986530dce03421dec77306a50ee62ec8d20874b1b4c66a85d719550d662ec967a86a71b4c52943339fc206cc0d78f24865f4fec6054301974a0f4c61f42f78cb25eb216dc13706522972167c42724a102fe05f8fc5035e3f2a160c7710f250a8e0da8fc485430a840e081b503923cb2150c2a113aa4022150c1a903663cba14fc3911efd0a6e5948ee884d70f0c3fb41cd8dba0f520afc04d1f2d05363b385e081bb17742c040cb8bba2bd2062c751093101162cf8044817f06a47b340bd81563f1a054c74510e502962fa8c14811b1d941a940818b8635ba03ec767066501163b28c768087170406240178b422d8200ac6c112f500363b28c34800f08ec5574005817e00140038d5f0019001e003804302c2005463e400d800a2a7400b8015001a108426292448087005c6c38005153a005c00a8007001a10846764017802a005c00381610d361a8c632858a802f001c002800d0842005c74081910119005e0028a9d1d56005400380171d6202340c281911b9e011403e86f3080200146a28e6d1c760294021407d99ea251c86385cd1991005e0028eab000e003430f866f0de602340c281911b9e3514048807d1d46129c072955d101e227400b407d800a39b430f866f0de60b3c7818e3b045e010e0718806802f003423084f0802b075c003c005001a108430f862300fa001c039805100a6200400a8df724d637ec5308a7f21ea08241e68aa10b5e3ca44fb4015800e01c4039807500fa001430f8623002e296400a85ed00863ca4104858b1002014c028800d0c3e38449d7862714fd010e00a80070c3e01f400b8a590b56020200ac00700fa02a400a8547192d005e0038801009e36b402681ab1ad1005640080531d36013c06e80510086001400680391b5638a474c8eb1027e08dc2088633138a1fba003c07d000a00342108007002e131423c94ff000a005c00684211e52001c2628479002a01f431180bd266e162c10481631ac6538c3d28be6817b003499b85790a72362a00bc01500fa005c05e8cf4802f0054003807d000a1cec2b19325266e15e46fd80171d4a3a548b78c932489005e2f78cf4802b00146fb815f000e01f42b19325266e151c67a8015011611e48304015801a00142bc8eb108c600e409d815d02c6055c6c48e4f1b56040c1218a0a800f01f4002800d08421a4c39d800719ea005474080170b5a167c6c3921324461f0c30f8cdd19e2193c6654017801a108400280151d023aac29b8d892426228c00b8dec802b01f40038cf5002a02f605e85ab000a003430f859f01962a7413540cb9e1a3cca05ec0051dcd0056002807d19ea37dc2f38eaa800f001c002800d017a3ac2003c005001a108430f866f0f4a001403e8007002a3b32003c00700fb01f405fc69b00a61a8c02684e281533604400805300a2013c002861f1d6238a474c8d072089020630f89fd13ee193c4f9407d80fa00143ef86a680fb032c0548081017e053430086930d361c642cd847913e21d0c3a7861f0c46055c03e414d800a00342108693243a1804351874d000a164c0e640cb8152187c33786930102180487790fc817f02040548601008902a604085dd000a003401c84210d361a4c30f8621098a02a405f94ed29c25f3c237863b029a15fc06e89a3053637ec6f78d910196129427780470e3610ac17b88ad01e22a3c3fe8a3b1b350a6e002800d084213144d180dd00721a6c3498be901961bcc38d830108560bdc93f80f12d2a2a3c6cb8a3b1a82366c91681af1b4909ae62b864f18a907360658900817f02048778a88815300140408df729c218ec68a408181021f840548005001a1084349921d0d461d3400285930c3e19bc05f414d800a1d348b640bf817e032e30f8d11128e16c42d38c54817f003405ec5331d5902a60028df7015202f426a81b31acd02f6002861f0cde3ac475587430e9a156c74c8549135102a6002860a811b0014704800c8103003473180459d6a00160028075011a0a9c0028081017e17143ee8044810300146c0808d1002014c02880730d4a1d3c349861f0c4602a405f8193032a06241de8401054608241ae8d3315b6394c5d5896328064eba022c04f00a620046c08df30772020402240a9811a00142ff80bc811b001404680a8817f001405ecd811002014c028804f0c3e3abc6d792371ad63a72054c80100a6014402787430e9a187c61c8c971b4628845078a13142e193ca8c926a811b0014029804f0e861d342e08c3918ce35f2040cd53128e2a2a022cd811002014c027861f14322a1454c9319077100163a1874d0e9e1a4c30f873b008a00140408197031a064c259808d079a1ef474194cd1d2e02a42fe8c1506ae1f54a4c855f0c7902a61e686930e761ef43ee800d1ac233d42f4829a811b1d0c00281930102011434d80bd182a) (q (ReplayFast.packedGroup 6 0x1c8c62887212eca1fcc5ae473b8e46314439087d726c51ce63918c5117b21c82397c7570ee25caa391c72318961b5435987390e5e2fe41eb801512fa2bcc5ae941f189231343bb8ef48e731ce43978bf88e731c8c62586b307ae0f0c5d8831b188e313439ac77112d65272391c7232dde1c82398c7e12d1d1cbe39089eb14821c8e2ec8c428e433114bb785d318a11c761c88739053d1c1635889648dbf0e44824469f87fa0fec4de46158d821eba04ec787013915fe2bf9319173619645ce457f972a2e445c9454189f21a642e09677243a030ca4d895c8a4b09a47bb44ef8a020e94277861109e315f42bf89f089df25a41d244b38eae51da1e6c47d0d3e31921d2d363079a07946f28d3f074a0f6cacf91f11d790e961e681e5096616dc2e0859d09de54f46f284511c0654f43b0856707c24d3c203840915f6558c16e93fb0f5a24c4763809f058629d448b876f074913be1e681e5096617d42e08de509e21494277849a8a4b542c06a8ef1033113c61f0934f054202fc9e395f5033113be6f293e72c92327c26d43a58ec20ef41d285d90bb61b5460b861516050e9645b87610f3639241d2977b23c614ec68e8c6d084e4c4c68644b3872225d414f9649031a31e21e6c5010799059e17d816707c208ac34843cd8c2217d41e68de5096654f422844b38bea17042598c7902ae59242c3802509de3c62259c15d096513be182967103310f361e682fb2ac61c7a262c40710421032259c58708fa1c82251c71f2ac61032228c6df18f10ef625185d90bb6322a151c73f06ed02fe15180be877327a4617803085b7140496f421382de0f4c39841e583ca1f6c9b181e58b6e17042e181e5077213142fd8ce119b21b5462e928b19ba1d6c1ac84b3128224fc8ab88df11aa0b6c60f878904262e041f08451235e334a109c78911aa1dc435a86d5148e290c2288cd30ca60ef4b5e94892d66084c48196fd0f22116c0758517168228e216dccdd0eb6336462e86b50f124dfc1ed827104e6511c5088a1d19a60b6c2ad44b399c21dc48ed84b307ae307a262c5c30b6e07941dc8cd90b82317435a8ce119ba131460f83d7293a250446f83590c221394a3496fc898b170c2db8ce10eb6170462e86b50966250449f88df11aa4dfcacf83db23e2473446b8259162e102420394471702573c1708cd307b226f41b48da0896733843b882d723e22e021dcc1e50b6e17042ce83b9096617ec2628c590d7e5d543b0892b22a618d43b882d70bb62df464591f118360f5c2289207199d131625983b903ca17ec2db859d0ec2339449888d51266455c36a85db09de13c41e883d7183a301c3c484511816194c2628751120513be2ce876119ca24ac8a985db126223548f8937f11ae09c41398175006213c41ec8b6b0f1213bc508965089e3339449591530bb652742968c8d08a23342259c1e50b6e12cc3b085c118b21afc1dc859d09e2306c1eb86352eaa481c3b885db1256333c645915305ae4e42278c1e50b6e12cc2e08c59077218d4baa87711256454c16b91f116f912ce1dc81e50b6e1674259876119ca24cc46f86b30daa176c30884e50df2192c27883d1038206d40e38905201a5f1c7f344f199ca24ac8a9949d0a5a4b02259c3b90ec21674672893311be1acc36a861109ca1bf416e83db08110ee62db81e519b6170462f8cdf268233320f2c5d90e0a17ec2db85c10b8612cc0f28d1f1906310435a816f2e0e0ee446788cd0eb6235438e835909e2114468c44f191be511a0f2c4b30e0a17ec2db85c3251617042ce876103ca280c63f8c0519021acc672816f0e3224cc498892b11be2324278852b0bae31ec23f930318a107962ce8761074e1cd4241851b02de175c4f28c3b187e304c0f28c0b08a31ba4981946d08a228fc29289e883cb4a9c49888d5116e24cc46f892b0d7e194c4cb8cad26e65acc54095ab291215040f282350aea13ac15592ca89671c142fd85c10b8616743918d1f19061ad428d848323e24dfc1ed88d7174e0964138827302ca05d436b803118061864259844d1a311c8e38285fb0b8216743b0871318fe32043598ce5126624c446f88d526fe0f6c46b84b304e209cca2381750062113463d471383020e9a382c5d90e0a16dc2e1928b0b821c4c68f8c831882146c0b79707119a234c3e38d210eb61c749ba8bf706224db49b98ba71a32507c8a0973f16791c761e883e10e622e9a389c7050b8216743898a07140631fc60286b302de1c645dd891507220a7cad483e1190206340cb82dd16d2409c76b900d0dae404c2ba857701c2408c771471982de1d8418883c30f6601e4495868d2ed11c4e48e8c3f18760e9c2eb81650352070496f8c1318f2417c272836f150247f46054705a3e2567c1ed8409080e094c18680ff25bd05fe325865302fd1b9e39b8cfa8dbf4b5476346dd860a1032002c0050e090d2e002834a8db7001475046ad800a3d32294c0050a511a9e0028ebe8be700142f946a5800a554a166c00505990a4e00282928d4700143974119800a046234dc0051909044e00281128d270014b004347800a0d1a32ac00527d1015600280548c8b0014adb463f800a2a3231dc0052b6918a600292208c470014adf42c9800a0b22310c0052a710d2600283488c3f0014a45441b800a106a25bc005096d17f6002939c8bc3001448c45a1800a) (ReplayFast.packedGroup 6 0x2f341b88bf489bb098c31440ad815a133c9b18bf4899f174c15e44c58bb22fd4227d363015b02b45e688f3015a2f343ed83e58b9a0af2056c0ad057a483405682bd06e316dc2ed8370815b02b42e98bf4815b113c5f984c517721afc2d785dd0f4e02b44d997551266479c46f85d117861e043ec83e50c6a2d0c27486d72dfe1254376916b0e9e0b842cd81770926149456f44c58b765e0c2e88bc2889f16f43ea87df17ea0af42e78371a2de2f0a1a7c1e50c150d2e1b886a32be909be0a580e717dd089e82881a92025078611f82430df5072e42b84dc8267471c38340bd8f12489c115914b0dd6089c137844f0f0a29d409b938681731afc7614011956a0d2a007cf57001e3d0c0088187017a3d4c02783f1036d00460088ce31d8a003c7a1801103263dac05c8f5d09560614798870d017a3d4c0288f4b065a0d342678f488173003c7a18011030a3cc43868ec5017a3d4c0288f4b004601d405c832d069a3d242168285093a4f9205ccce300233b140288f4b009e3cac78b81331e920044940804f1e5601447a58f1702663d240078f43017a3d4c010802300e601d4196893b1032202c104842d04ea127405c80e307f6033a099c2850b1d00467ae800f1e8601d429c85371ed60a9c7b4400f801e00449408f488023003c0278f2b027e014c7af80511e9601c40398037046204cc7ae81cb19c63c5c2c784c504ea20646b280111ec9072e0288f4b001e013c7958ec5050a163c402413380a23d2c1188037009e3cac09f80531ebe0ed422b81331d8a3aec14289210ff2163c255923f1e2e3daca81818d1e6104ce0998f17001e338a099c0511e9608c401b804f1e5604fc0298f5f00e201bc03980750b1e131413a8819069e00440e58f64801f01447a5804f1e5601c4037807300ea04cc78b800f1d76039c6c180cf0fae3d242c782751aca07841a741cb897a072a3ebc071003a01cc14a8d511aca078625e8f5d039714e47b5400f865a013c79581331e2e24ec40c880b102a00d409f80531ebe01447a58023076a003c7b681cb1e9207843fc954100a23d2c11980cf004201cc10493a304ea3b14af187d683c3014c7af802308ae20320e5c32d009e3cac0998f171276206441a8035027e014c7af80511e9601c403983b50462498400887ff1d8a3d9422b95c71eb904ce196804f1e5604fc05e8f5300a63d7c0288f4b004601d41a68f490266072c762828524c20784419845710123d74ab480b88397013c0e58ed48267072c75d818b009e361205ec04f1e56204442980bd10023c5a05ec04f1e5602f40c8818b1e86068c79840bd9d8a00cc0298f5f004604cc05e881b08ba115c4068f6c9037214c028804f1e9608d47958141076a54aa099c8531022013c7958141030a3cc40858133104621bc8cd881a90a7214c78b83391ead214e1968ce2903706e406783f51eb520460278f2b00a63d7c2a78f690a8e319a406d5411eb920166718f16900334049a644c5867a24ea19ac34d292d033e2629047019e3fb419a81bb20210cd6262904703a2203440090d9066a0614b8c8e929003131482381851f420cd429a90da866b13145c542b382ba57d408794992366154c29440cf819e435c07e88531f42054c4008117030e0b540c48ef31e9e436c06c880521963bcc027808b1e8a08bc85f8405028e0acc19c836f10ce21a4a0b90a910724fb40098535066a086486c825127d63aa2400c853019e435c40090bf1022201623c88049023033c86b80fd009e3d12402c4732f75200680880cf21ae200440d886f100a11e423d90d92bb24372402c153009e033c86b80fd01164044400881b10de214c7d0880521b2001caec908704a24372402c153101a162a400c8531f42263c86540cf9002214c7d081cb11ce42fc86580cf2022263c40d886f056520066ea80cf830e3bcc4298fa105aa06247a790db2196560c404886b019e42fc159c1470565033e16a8f4f030e3bcc0c490db2b062014408808f01ca0d9c067919085670e0419c840510020e1a067d0a90566033a439c29d14e63de2429ce41021e054c406885328f646cc351819321b2436c2efc5df19e9217606c803324da560a429c405021e054c1b28367236633a4a4c482b977a176c5e8482588f62c9a406c1d7208e131626281af1fd9201eaa0802f296d13160d981a9036a3d3c80890cf03960d94262480186de35323fbc5a50b62332a3f9c25713b11f5e6df8db51b7e36a2195c32b02ea4b321adc5d706b51f3e294831b16491f2e1e183c5158d1ef64af8cf48f2711e4300858a850f1b0430a8851050d1e46001895926fd1e0e02792888edf24c445b893323ce496c28d85b10d7e1d84213938f135a2674ade938b0a7608f423389ee8ea7075c15e474f893a1084aaf84ad08fe138c6ab84d88e9b5e54128819105391d0eafa829e8e771b4c7ec47398b8633d4390c5d1016d0c1e2ed80b685af1a2c0298306816f1c841ad8c4f0fbe0b5c8f880b685af0fb4628835b189e1c845fc8c4d2f1a170c5d8931715e60f5c1f68c5106b6313c3908a712d76312a05bcb5d0e72312c39d8bb107da31446268771188e02dc16b473b86b6313cbc687208e730d6c62796bb0e410fb61ad8c4f0e42170c988435b8e46314439c87210fb613b43c183e307da33a418d83912bea0d6a39cc73b18961acc39c8bf91762))) (q (ReplayFast.packedGroup 6 0x486acf812082d31734675899318d504860b4855b0a5e165c03986cd088217140908ccd2de615fc62f412180e6156c297859702d21b3422085c526361cfc39b93172e360482180cbe52de62eea090d16f092a04820b4c169055214bc2ad85970d9a18a42ee8cdf154616f4be087370e7e0c041a98c81091e45bc090c6472b3a04821a9c5dd0b5645bc2b1858106a505a62ad852f0b2e1b340b48cdf09ba2e92314c6cd088105a636684410ab614bc2cb80730d9a19c40b484e509d218a45b49321170518a6131933f0c52317a338cc3716b65bcc99f8c0482d301cc297855b0b2e171447086850d161ac432c96f31d1e25943158671084207c40b445c58b8a16f466696f318bd1a162ad852f0b2e01cc34596f30d0a17142de8c5e8d1733349fb8b988d0b01cc29786d30d0a156c3d086592de619c499f857f168e0c445b689d116e919c65b4941f18f5165e36685cd088115fe3668077018e4c6c39f8737262e15cc1ff83f908025c9c1bb45738ce20672297d33b00e615fc29785730d6a33d427489652de616f42cb857f172d165e3ea92ff198915ce2e285728a5f1714056852f0ae75cbc39c452f8ed216f42ce857f19ea01cc274852f183a120c3ea8c330ae634a2297c76900e616f42bf8cf50b2e15fc67a807309d2167437986cd0d1614bc37388dc8d171f5403993810e6e4cd41e896f68b2f13a435a86f30faa3324213859725fe33422bfc5c30fa64c5a297c483172a0d04028864b0afe4df429745738c9a0d022aec5730ff9156e36685d3088101ce366807308835c6c67a42a58e7a1cdc220855a818346a44a282a480e701cc3ee830529e2326c06086a104ca33f4345896f128618dc2ae88fc81830c14be480c1032a103431b86e30d171dec23d963c8abb0654206444d8726081454b41f78f1214a2039c5dd0b9a01cc2e2930d24e61cdc39e873f089a07dc98a817722de191ca3d8120889b5efc039cbd50c6a177486385cd0d9a01cc6638c6f1a1215742de97c10b5630c41eb916f0ac60d4e32383f9224501ce2e6807318fe3164ba0830680e7173403981f78ba6336a039c6350d9a16f40fb8c0d0c96457c82086e9092a1a2c1328073089a0d4a166c0f305991c361c88ce906ea1e24afa470587ae005236fc3c504be0a1a24cc7e10bf509c68f880030f524dfc46b83db0cf6260c13884990dbd1b863ae877116091a76350869901e617822ffc1570b4517ee2fd85ff0bee003a1a7c26104d5003e007834e817b003c05e467b801e1e42277c00f09dd149600785248773003c1dc439d801e0e7227ec00f09f913c600784f083cb003c0f243a5801e0e92323c00f20950c8600783208c7f003c65c409b801e026a284c00f0a1118de0078f44818b003c06245eb801e590a2e4c00f1c45010e00780428b47003c476459f801e54ea12ac00f04a915a6007867a8acb003c31f455d801e29f22a4c00f12a1145600789ce8a23003c4ac44c5801e299a1f6c00f14a90f7e007851086e3003c51d4353801e28da053c00f014d0bf60078a30842b003c8fb4207801e28b20f1c00f1429022e0078a1080eb003c4fd4073801e246a038c00f13e101be00789e280a7003c487404f801e46b2018c00f00610136007808a804317b42f58f3a803f1d5c35987ad1262235449988df22ae18643698653132e32b43b994892d66007c0f086f9029e11fcaf088f710720aac0f18214803f1b4c329835328e61be200ec1af1e6d003e00785d9001e176c01081d7003e01340278a0d0b6e2c443dd971b0039008e3588938804333d42e9800e803f013c42b804d0042075c00f8ec68043014c0278c890ab9007e3008782803b215c27c801d0b4e16c400789ed0aca1c8a00ec59d144a28048b785a51491003e42b804d009e003c00e85fb0c0e008400f87ba8043007427c8856803f215c007801d0c02181c011804d009e01d4199842d0a661baa00ec01d10ae014c026869d1622573401084fb233e007c5544021803a29e4007885700e2413478e849514a2172451587930f05007e00e8abd14f2215c2728ab30e0a2a5200ec00f0fb61f64262400f8042003c0eb8053003e0074026804f0c6e1b841ef81830935003e386802110ae180c3c18a2b00a6013c00785490a9a3ffa007c04d001e008442b804f0c06071480140518d760dc2010c0210efe215c8ee84c509f6014467a8a1714260fb46068a2080a3174467a402194f20084562807300a21454515405194f201bc5288021158a168c039805100e2081caf39146840f29e42b88abc80a3014c028864705fa2aa2039ca7900de29440108ac510ae13940398aa9040e2acc35989651579081e0378021246a215a039ca7900a247f42e48a2a804301bc5288a7910ae13940298051004601d42cf80210b8a2824826842d09061b149b88a9511c2109c9758341216a44b4515863323fa2aa2010c02100e64c5cb668973040e270454a81fb214514562b485ad192e451a037c49514f2215c03780751e3a14545b685d114551d3e0c9829e8e1b01340278ec68e0f0f0c056456580a6013c29087890ac91bee24a859303125bd2376c19d2a9e0682375cf39036606bc79146a38ee2519ca4e45cfa0be06a480e45afa79633d22cdc0c71cd1163e3268fee898b0134029885719324132227c9130af10dc628d848325d102b622780ad098a) (q (ReplayFast.packedGroup 6 0x2cec3258659166e1f7c362926282d3192c0b48b230302163459f41698d7607ec0228cf480f3077c03c83b702d208340fd86bb1466011467f420d967a26bc591416980b6192c0b485d7161a06069be913882d301e40eb81df017307ec2d284811326238c0b288a51176023203cc1df160207ec1db8c83078e02e40c083b71906169c9a481d71266211c1e381fb0d7a01e4346835b251e47c416e8b6912d210dc63f40b98b4e0edc2c685c721260834a0c816502d101f63d980b9126624c492d91e7116e4e3c25895bd0b2e07e4048846701ca493202dc07d00b61ac40ef876704ee236c495937b160201ccb918c8284ef01f40ef8277180a110464185a713ce567c5804277a306146c3b386170f3e0c444168c810ee61dd463d8c51238e4db45b4423d8b4e1c6203ec5d70b4a077c3b384830682139402d86f30a3619d42b3807d047a431a03ec79f0a36266c2d286750ece120c1a080e509d211944d688db119259ac47188bb133a165c21381270122239442483a90c2e15ec46288bf1182225491f80b103f601f421b827b105a0c4c13b843d08261f945148aa7238e265213bc9ad11b61ac413b427b935a15ec46288db0d621df413bc6d32b5609dcb33407d8d6209f403e95ab0ef9016e13d805b18fe105c0ef8c830b4e279c3368b00882f5aec63f427b80b6083e2e68c6a80b7146c0ef8767090616944cd89ad0cea0d0447184650bca22ec2cb805b04f6230c2eb83ce80b7077c4d688e31176266c2d2851b0ece165c44989310cea120c1a085e509ca11942b380e50066016c107934904ba2b0c92b425d8fbe1822107c9ad1336236c464966b0b4a146c3b3867509060d042f2846501ca083a02dc1df135a266c46d88c92cd6169428d867509061d9c1a085e508ca039402d820faa02203c44e84f280b71e7c30b851b0906109c35d899b03be1d9c2d28341135a236c471867508ca179445d88c92cd602444ce812703f208bc072803304ea083c27988a900b623ec36884172d86147202dc22f04ea083c02d825d0fca5b0c20784310a3b075c819427b81ca226427941df9776120c2d288e10a3614742ee81df133626b433a834101ca236c471856708ca139446488bb2cd626742cb96b71032226427986f3047b075c00741df977614742ee851b11c21aec2d284270906077c45c88cf133a14ec2cb966b08d25adc40e88b3047a12b4450889304f65a742eb857a84f72eec28e8bf103be24ccbaa96bb17ed08f65dd851d03be233cb3588b9133a23842cb96b71032226440a84270a36169429d84690bba26ec4df823d0ff21974279423d89ca2eec28e81df1266192c2758bf10dc6156a0efc64b0d761694213848324b6479c9c784ad271608f407284670a5e024c13d93e303bd14be21386bb23ce4e2c24185a5095a0394272925b271e177447089bb137e185c31686f50da22fc427992570a5e22ac5fb923f0b2e22d445b88c9126214ac3d982852a01165e28d85a5084e26740a4853a8ab714bc3358bf68a5f1f7c362871683bf077c13d81fc8a3b14745dd851b0b4a163433a87490c964df468e451da18e02b226ec5a50c1a183c2b384e500a112ce28d825f062205ac1d8887910f6496c46891610a721642010c0211ec217bc79e44a386ea4b841bb44418882174c1db44418f6e11021ddc5d910550d762ec85d319790d4e139817907750c86297976f16b5069626e851d16b20d4c5a58b57034a2d242d89755126222dc8a68123053d06960d28b5516ae0d4c5a5856b0a32137428e8b590f361dd419085a7169a128c5a887591c8e255c18781f108420d741ab878b025e0e6c1f644a38a3a2d640d28b550642169c5a685c106a62d2c2ed8b5b0fb65e7a190c6b316ae0d4c5a5856b0eea12cc32c8b50834b13740eb851d16b20d4c3f0855b169217048da850b0d8e165c6f28d3f2cc2128ca2b8b4d009a0dc406a85a7025e0c840d2455b96ae0d4c5a5856b0ab5165e26e87e10b6e075c1a991b51bca34fcb30857f9306013228ec4dd00062d5c1a98b4b0eea1f7cb6b85bf16aa2d4428e8b488ab74bc45a844dd89ba1f6c5ad852f86a6176c5a544dd86a62d2c26e85d71699137626e835303ae190c26285b70c1a580c015965702ae066cba887ba89bb0d4c29784dd16b114be2d88c19169113762e180732d76075c30696250dda34fc1a1840c86a713745ac852f16b61e041a98b4f0fa630943e443538a5e2d6c1a98b5509ba2d645ab97bf16925bcc5a8435386a614be29784dd16b24a442ec8b4c8a5f174c5a744dd96ae13745aa852f169e16b40698133181514be26e8b550a5e1b545ab87570bb22d34486852116925d54499893122ae23543c48d2510b114beb998b5a89bb13745a781d70fc22d442a38b572a422d24223864b0c9e2d4a26ec5d306a74ef45ad42fd8d6a13a44b242d9826618f2060c5b9285a03048b781218b720b648ba86470e6e1cfc1ff8dc306f103062dc942d22de0fe4323407382423bdc03986cd26e20df426e8597032e19c43d187390f1207dc04582fd05e20fdc6748133018101ce03981210d9a0d4cba686b50ab611044bb852f03e25bcc2bf467184ca3f7a314c6f5117226722cbc29f024115fe0228cde85fb00a401280bb05f914be366812106fa170c1a9974d17c513760908d9902421b341be8205032e0bfc14e43538fd6) (ReplayFast.packedGroup 6 0x2ce30e861900ce386c10c88411116186c05981278a8e155421f8e5c8167187430c80671c36086441d804900ba35ec01a81570c36370c6dd81050fce024469b81951cd614e4afc8e5880cf01746bd80b31bc2019c09384750b06181473a41279cb2158c2fc85391cd5019e0598de106ce390c02e8d7b006a016430e861b0c32151c2aa8e5d0096019c72c84570876225c44d886f0a7239ac0c48195070e36ec69b812701221f9a033c15708ea019c738824b2bce4b8c153859f2df618142464067806a055c03381291136035c437804d2326091470341298aaa3974025805900ce1174ab840b386de06d472a40af9a4608d411d8e1b1c0e0db41b9844e812b38c41fe8e7480cf186c30c85470aaa397422e843a80c308cc11b8e3104aa39c202ecd230565016630e861900ce01646f08145029604fc6bd8e431b3a0d9ca4c8e1b27ba187430b809480b30184033861d0c32016473281490286053c6bd8d9d1c860614087836706d236ec70d8219107648fc02e4095865a0d34057405d9a46064c0c88e6b1a6e02440599549093a12a472c8e611f4e0d2202cc05d00b2019c30e861b0c3202546ce813d1af6053470d821910760614094414d812a36740a08e43027a35ec1b18e55030a06e46dd41299b76042c3f38091021b064469b40af8402381a04ac05d00b2019c30e861b0c3202bc6ad810d0202045c0878dbb1af602540a387e71c8620ec1b382191c35043603480670276348c30e861b0c3251ec9f591b30a8e154c72e85290876226c41f8219025102be03480670276348c30d861901de0434a3d93eb2366151c2a98e5d0a5210ec44d883f015e04a670d83671c8652640a38d7a821b01a4033813b0c3a186c30c802d026e327c08782a91af6051c721836706d2386c10b8841111610e472e846f0fe6276a057c61d0c320862049cfb51ee606f4789407d8d6225aa03cc00d00761b1c5cb850b0b82122cb3b921d29365c24219950a80b7142c8bb403b81261db403e807900b60034057803b18822d6c61f85a70dae19644d28ee32f5a2bc416e81d28077567c0868d2116762e942d383c72692214401d410d8cb24dfc288810d163a2cf45eb8b0c821b2e9c5eb8b74815f024c03e807900b600342c68c3b1a3e567c2d38b3713ce4c64689937f0a820b62049c07d00f2016c04984411875024e03986b1076e2d6c61f8af11e123b6203ec07d0882003403e86cb00f2016c0398af103f630ec3d1971b187e431c723877307c2302c9fd87872b762be48e3969b05f2168409c407d80f2016c00691f11882169c61d933f15e2279c325864d065d01e66148bf500f22fc44dd89bf001a1e7c2eb8bc52bfe1bc49ac8bf717da169c00f407980b62ebc5a3959f15c62fc41db8bf70b4e2694056405b801a016c03c8bf1184e2b8c12f86b1073e23842c6914117ee169c3d9892b23064e0c5a386f102de0cc42e68bdd036a071c2e081d71a36402cbe38fe280f3016c28d88e10c2e1e7c1888079166e45ec55886bd0782097c0498d1f0b4e1ecc4f38a27134201f44998931084a090c416884710c21e3490d8edb068901e602d800d00f257fc00686b1073e23848a0810d0622127412f9769015d01e602d839f11c2024c8a085cd19fe2c8c53b85a700f1043611e8b3c815f097c0fd86b10622236c421885f24ea25849bd921b068a2b0c32d865d02520532049cc270019016e006807300b64f142e68cfe80b701cc2d393c50b9a016a03cc6b10f6624c44308933108e496c18881fb04be279c4d08ff924360d1432d865d1db5016e5ee8cf919fe1ac438c400d801a01e4195826700e6024c2d284830a36016c32581df06464b340b281792cd6233c0b492a50d920b5c5328d1e811b4c6468b4079801a01cc04980791882043404981df0a361694006807300f231040b4966b02ca109c3b385430a76023445091e7112624cc057938e811b169421386bb090612b404685e503ae30b20b4c4270ece233c46688d124b622dc49a938f0a8602be19e91fa812701e4602959f001901e6006805b03be1d9c2c680af0c4a01e4495809300e6320cb7183c30f65024e03c892b116a227c02d80af0c4e077c0fc8625006e0c4400682750ece120c0b4851b0b4a4e2c4ce85970a7612b4072833d08d205ac3fc923f2a0202c404995ea82d701cc5614109821204142c840af80f200340ef88db271e02ba0b4c5a9078647ea057c07d00e6320a03ec311078649d203cc1df001a01e4464970680f316340398c830d725b8c38c400d80b6077c3b386170f3e01e428d800d140e280c5808c050d7a07ec18883c104be02bc0b4928f24360a34120814d00fa02cc0948809068a05ac41e886310be05c492d9183105a18bca2484230fd2079c156817282d30f0418881fb0a361d9c422886113920cfc3c68c80829b097c1e0831103f61af428d87670ffa20240a68169051a211443089c9067e1e3476d41738c62086a0b4c07d0165053612f83c1062207ec35e876702d60c740b980b2815f197c640407d8782024424484b2801b01e428d805b03be1d9c24186bb084e16940b485dd00fa07ec5198481133200344718033015e159c45288bb095a165c0a684e504b905368a08c4115860c440a682b50a96330203ec0790b4a109c35d848300b6077c3b3896d12e206048a0807d167906060ef805b02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x378407e8159030a3e1c6dd8e1b02160244b588ede809f00e472c8095006a35ec0198d3701e6399407c84bb0c3209b4239805d1b3a46244db8fa7289a397402785611ce2153c721878f143503ce07c847302ba26dc026409580ba367404a80e7835e378204ac0951b7601740dd8d9c812b062401c8e59012a399423a805d1b3a07146ad80ef291a1bc4217958b082a542204ac0671bc2025402e8d9d037239541fc8e74814b01746ce8185037636ea04acdbb031239ac0c285351af5023e02e854d1b3900e601c8e650a6e35ec2998e6b0326019c6f040398072398423c806180ce37840b080f28073186c30b806108be10a42538d37007235ec29c8e6b011e06546f0408f8c36185c030845f0852129c69b80391af614e4735805d1b3a063c035c1a31b7500e6030861b0c2e057401c8e7108c610a405a80948073057403080390c36185c23e806b0852023c73080a71c62029472180e701e63782073c05d1b3a011c02c80e717de16ac0d18e6b01cb06346dd40a5811e398430d861700c201ac214815d0ad2029407c8e6b095634da05ac7931ce9023e30b861b00c201ac0478428812b3984047c4a7094a34dc0cb8e6a80d7057430e861700d6117c22b8e611cba029c71880671bc2039407e883b18c220c470381ff05020432033c05d035e3672030c0611bc2019c22f84571cc2397402e8d9d03560252033c0611bc2221c01c805d1b3a011c02c81a3035606b46dd8d5b1caa208471880e700da08fc1198e4306c6386a030c88d00720184732853701be35ea030c891107e03944448809110e223401c805d1b3a011c02c861d0c360414730806701ae03ec07780f500da38c46ad8d3700c208fc11c80b5011e386c7218e0704ea1f9419a81031af5019e0828e6102c2224441f80e5111a225401c861b0c32019c443889100ba367402380590c3211bc548822f00da03ac7188dc5049a386c2608e06820b058423c80f38c06162a072c61908c2117c23184571cca39847388e5d02c203f44128c611c363b7c70340df80ba3674023861d0c3606440c28d371b76024408587e4812b13546ad407b8f1e11a41ea80ae80c7025c25c405d80c6386c072815506ca395406f8e5900ba08bc11b82331ce238c410a80fb01e204646f0405d820a35ec01a80df1cb203940aa80631c36012402e8e6500b2187430d86190432210441f888b012a093c0798e3100f6398423287fb01ae11ac033407b88e603fc03d40f381ca0254127861d0c32018c70d8219107204146bd803501be39641b28e550092017473280592bc239842398a3d00f6378407981198362356a04ac61d0c32018c70d8219107620c406f8e5901ca055402e8e650c2e381c4c38275012a11942348e611ce2029c12b8e311aca0a0469b40958c3a18640318e1b043220ec41886171c0e261c07281051082231c41f8d7b006a037c72c8155009201643fd80d70b9239c433382e70129041607280631c36187430c8617021e5264a07832d1c0e08c49ef40df81ca018c70d81051af6043c06f8231281e381a082c05d0a6e3992072c05d1cca03946bd81050a6e3962082ce4300c6386c11a861d0c32086441d883101ca35ec0828e071efe01747328841118e02bc4038e70820b187430b833b0401039602e8e651c86187430c80631c3608d410c8841118e02bc7388d2301be3964a4c801188ee2a5c00882512acd037e30e861900c6386c10c8839009201747328059007211843f785331cd6064c0cb8de101c234da057c6190c2e1e3c12184690cd1019e21c8e5c80c70d9c721805d1cca016430c861700c639c43c7824308d219a446388710719018e1b38e4306e60db4691861d0c2e018c09e837306da348c39e80df023202bc718806304960d9c72180e51cc203ac03340e588f628f46f080e700cf019c55a8e5881bf02bc718806304960d9c721805d1cca016430d86190a8e155c72e804b08b610ec44d889510de466c19694991af600d454395e11bc2398423d8a3c815f041409b8135014e398409385570a46397405780df01ca356c0af8d36824f041403183671c860dcc1b68d230c3a185c0fb81270af1041603183671c860dcc1b68d230c3a185c082813d8af214a4093c9132932381c6bd833b08da0802082c37306da348c39e811b020a02bc08cce5d08e224a2082c3731a46041473080e902323782082c24b08f628f46f080e101b634dc6ad82c32a1502be02e8e6508b6012c03183671c860164691861d0c2e019c72c869b152e381ca4c80371af61fe419d8dc880cf0174732845b0096016430d86190072548c036886d111610ec2b585370716482c6bd406386ce390c1b68d2300c601ac057823b047e046c7038e3103d21a6c1628e59020a019c8d541058e7a01747328d230c3618642a3841b026a3974053843b1cc2225429985e5115214dc73584f319ea35ec0c980b38de60792033c6930a92107202ec15700ba019c70d83671c8602bc12185532ac239c2033c05d1a4608d4118823700ce390c7038e710f12154c2aa847d068d019e11a82371c86558c738405d824e02cc30e861900ce386c10c88391076012402e8d7b006a186ca9e8dbb020a1f9c0488d372a7a37846bd803502ae0164b24802d0336551472c81291cc203a422f87ee825311e49f841278c3a18640338e1b04322104445861b024d) (q (ReplayFast.packedGroup 6 0x74402680a5016a024c0c487bf030e11540368375009e52340209497015e4502020c40107ea0fec027801b0a1a01b407d81d1009a029405a809303120494a46818706ea075c1af841f0f7e01b4020968100f649140bd817701ca14f42b18cf5153e3eb407a912481cb0dd43c3822906f23f443a883eb0886072a049c06d06ea1d0402780fb036e0b0ca85888f01aa1ba40cf84970b3a1a9c049810501dd02d605281d107ea0fec00d850d06ea1d0420f8401030a04c408a80b5288902961fa801b07f60dd4200829f236225dc0c28787016a2512049c10d03123bfc19c833d211901b619491f11be9017e224894480370fec02f897707ea3dfc386801b2355017e074801b82a601d417881d701260fec1fa8401003625d44bb831b1efe29ac8d9947b052a0a3c14b83770326046402a8945248a3adc103401b860a0bc403680e50802013c04980a507f60fd416e801b00be167405294990235017e02f80f30b5a2fda079c0f321d60ce4a4c8fb881e7042c079405f8b5a310200dc27500be049c0798ac102160c8462086d70d66006c49988df2dfe1bf460284e52642308401d8c36824f03d402fd0eb225240740c981951f723c144c783392ee22064405805e82370bc41fd83f50802067c14a80f501dd03960eb81530802013c04980a507f60fd40c28189053e0394178807502360496894810d0209046e08b8dc302362734013411b8312061c08c89cd24890466367806f160e4bea086cfc3067243ea085c3d307862e9a082c0f501e70e845d740e98802013c04980a52282100402781d70ba62eaa072c401009e024c05281d7030a0a7c06fcbab0ba64502057ce0b076a0efc7dc90eb012a426cb1c8f5b028e08ec56380cd2a5502960a980fb07f60fd419488d723e2583c1918dc325c20ddc1238dc52ec61124116409388020fec06f80af0f46054c02781d707ea01cc67a80e50312110407482fb0d8a01c405291c901f6095437f85e101de03cc863809321f24284003902681eb0f5c1ec832081e7104407140e988020fd41fd80df03ae33d407480e481df3ee4875909b000e4072074c5bd181216f42e985cd0b8a336a072d27300e602bc8bf87bf0f823e3c357804f01225d8c11585d301c6039407383c1186e30ecb798c0481cf0c045f840e5966a253c4b28b3681c702b461f83c11675037e0a98401021e064cb668130815f365405740b5858606da057d689063d029627f8984812b352c1d140918e6e0a8a03dc0c7053a121c092847300e901ae4bb83911ec5019e26b82cc80b307b4320404b80963fcc033804f80d6445402c8fb10a6a013c88c406b80d6075c03d408faa16066203dc04b1fe6019c0b080591f62013c88c85392e324422027c04b1fe60624027406d83ae33d202cc04b00d601647f9406b80963fcc033c1af20ad012e025806720ae01ac2f485e30bce444488c911502ae04a2035c06b222a012c0339057035254f480c406b80ce159c67a808f0c21012e0339057009644542f3806a8097012c0ab806720ae01ac2f48c7d222101ae67a804b8a8e019c82b85dd00d6444430880e90aaa442c025845900f63ec401a8145012a55cc036849d1116024204ac06720ae01ac308857d02ae08bcb9081b5165644140678365047e439a048d57f2aae4424207968280f701ac033807b0c2101ae033806b011f183428081e480d7019c73c85f5056601ac08b972109a65d444d891f12f8901ae0cd806783ae01ac03391152222179467a4067811e064c03580fd00ce025431b406780d6445404781931f6205240ca8ecb1e02019c80c90e7000e42540488a3d012b11ccb8f4091a1ce4454122824d04a242cc067911b2ea60124071846923a5023e0eb806b222a177c88c406780ce01ae0eb806b0aaa023c0c390190122136ca8583e103824412048c15318f9023e0479119012240c48884091812a4064780809100d615548858547014a44244c58c952ab902960a99718812b023c0c49118811f3c0403d859d033e01ec7d8815305aa3d5c0e4910506ca0dbc1fa90e72166033c6a68147055e16cc22a858a80f739e4159406ba8f6370c80c811b00d603bc64f92b30df618f2035c1bf1ead018603095f480cf06140c491151f6214d488c406183ee526202ec2910532188202cc185009f06ec80c403987365e3c1ab402fa47e23c200cc0191af600bc73280390a6a39aa01cc0671bc200bc732808f00ba367400c8d7b0206013c023861d0c3618640ca8d370072397421f88970fce02440c48dba807301746ce809509aa07146ad402f8072396404a847300c1006600c815d016a025200cc05d1b3a39940178d37003239ac0c98de103460392017c05d1b3a06440c5806b1bc100662ce80950072396405580a51c0e00bc1278018805f029470380391cb2348c72180e700b239c4aa0802f0022244202cc08f009e016403d80af0bda23bc06f8de081cf013c01c8e5900ba3674023861d0c3600b408081112a8236ec73880910fda02ba00cc15b281e044400c819c814b00e472c809508e6029411c823b1c62390c07f863e814b039c2f680a51bc1039e047809500ba367402c80f31ce211a403d8e4301ea230c1e78e750c0e039a07ac04f0072396404a847300ba367402380590ffe2a9406b863f1c6103ce02780950072396402e8d9d008e187430d861900ce) (ReplayFast.packedGroup 6 0x4fec56e41ff813a302a0d2c32f034907eeaaf842d1f4e020c7c541d383a623a483185351f0507e6371963a828747c49bf88d7239a0ca4355827302ea050c018844b09c507b61f0934e83d7124c01841e787220c6c3c383e12c7d04763a88325023a14520efc6cf018e06740cf81d10036075403d94111c961334239804d040a54920e9c8e90a6614e47c241cb9f82072c89885391f79072e29a85331f7506f623d80fd009905ae226812b9f521b3c06383ed0ce217aa073d50b057e0bcc073412187fa183a083c869071d025e14a824d2a6a0d0c0f5861e80bb025c129810702120174b384109897e12d406382c90619041e27d86da81e74b540ce40e78c464f1a071c55303ed003e083800e815f06246f340518de6003a022ccf50ba6014407986f3015e2f541db804501c630dcb79803b19ea16d461040e382422f541db80af01e60144022825f01ce042467a87df01c633345f2831107825c92084d6f30765039e0908bd5015e03cc3798051093a01142de81090bba039c27485ab0ae20f0488791132a6e012a090c07317aa02bc02280f300a205f406096f3021316d467a40f3815e2f5402883b7008a1d6c0798c3b17e201cc59b83c104be0c440b58d0922f616f424088db11ca460c424886507624094984834481e72f5405783b70fba1b14039971b184633d406083b301c701e45e881bd184103060be8079163102be5ea8051008a000cb6b80c10c92342467c829f07222a5c2d590c7015d0306b6a8cf50b9a0144b6a8cf509d201cc35a96d700062f5402296f312ca171468287c307222a5c3c384f6815f048c0f880f280a30edc02880af2f7e212c3ea8073176e072c5ff40af80a202bc63a40b98b9a317a057c051184e1b2cb8d80c1199901461db805117aa301405796c7187502be1db80af18421bcc77b803a815f0edc2dc8c23187602bc8b78c12815f57fc0228775076e5e2c5d785b9185a15b4723895703f610842cd8af081230f845c14051808a01cc0288bd5015e02e4b638ef7261a05ac03c865917a22c648638595078207ec4538e4707a2256c3b983812db6024205cc05117aa317c10780af97aa5aec05740518b7a4c446118051015f01cc02295ff03ae1f7cbc68b0118fe406c5dd40518b7a0144060916f016d01462de80730a8e0144b66837d0d2e191c1fc959d17b50146022877518461e84863851900a231fc5dd83110eb101462de85470c8e49cc1fc8120808b01143ea80b900a202bc6404051808a1f5405c80e300a234342de87dd0c6a1f7c15e849d09d2158c32380dd0b56109c0ea913d1a4e44ba071d74100a102e602287df099d02be02280510fbe1f540604051808a1f7c3ea8bac808b49cc03981df008a02e415e812b03a602b408480510c6a1b1490f86e30e6e5cd4057804b078205f43e885cb001902be62d8b1514463322028c07303a602b402281df00a206f458a405183a602b402281bd03a602bc0ef927301720af4799844100e62bf40be848309d201442c7804b0b96500c59886e923ea038a0e9c1d301720af40ef85d31096337a0e9c0b907c904ae03981df008a02e415e804b03a602b41e0812a83a71d3c0ef80b9057a0114039804b14da04ae2e68b14817302e403980450b86074a084d1c92902103205cc0450b86569c18881df00e602e40be8cc904be29b4b9240b98c921d542e181d703be01cc05c84dd162902e621380450b86569c18881d704be29b45e39483056901160ef844100e649cc60e8aef180230cc02282bd0b86075c05c95a6808b1104619876524e630040398aef0d86109c0ef8c1d0b4a120c3d5804503f6012c05683cb04f20a14a3f8881271618d440b889f09d218a44648051021204aa0efc5bd2f821efc34b901683a749cc57e8a6d0095072e0be81bd8782012a01cc3df0fc200e20ddc249048a0d5a0dcc15d013506c61c98395009906060d58f4882e705941e884d082e30c9441b416b99b601e468441698392071c793415b838a3d620a6c2d1248e0b4a0a4cf9d1f260abc78a4145831a026a0a1c09f2ea230bc018413f925a0ef209ecf11036606bc787413582b65a1a094c6c70991049e5c491990ca2320a092c15d0612168c1858a9109b504660f28612822b1f8c02540e98c7a03a41de81152d76323a08ac0e9077a046431e850103ae046a074cc910c7a049c09281d706b204541d2811b0c1a140c094813d180e0f0c07484fd12ea5e9409a413da6a20cac09ad64908a104a631e8127024a0d640eb81150236140c27c83a519221b540868a05078e1c14afa80e9180e0f742284127824a0d6408a804a824b324431e84412bfe301c64680b707ae49f4643411b874a183a08cc7e10c7904563b08c910c7a1f841de8c8d0daa1dc408a91d9128224fc49e925b11aa1fc467293d3190d04561ec83d716d647c4603410d821a17642ed8b02821b2c642eb8b0c804300843a5410b8786012a082c6e30bc103ee1e8805e81e7082c9c740ef818e0462008c0111efd03a63e283ba80a3169402840e58f121f3a06fc3ef0d3d011635d8044816b1aa434e40af8eb62aea02fc05f080902960a7903c812733bc5d5405f8036101a027cd0f00f23382020c2fb00bd006e2009363016a029400d850d07ea0fec036841f0802013c0eb809303121efc02082f101bd010620083fb00360fd420f850d01f6))) (q (ReplayFast.packedGroup 6 0x22140f8925108425de410642b185421acca13893323ce0ac4651803d807a02dc0fcc4270f2e12bc0f8970a807b031c8ff8885007a07c40fc42b1854213a405b86cf018e2214b8681f1194607e6210925082e70a8431a86b3284e24cc46f81ad0ec20b741788b730dae478c37e96ff0c96139405b86cf018e4c84651970d191a4c64a4d81732e0232a20fbc2a10c6a1d8435982bd03ee0b7417882ff16e61b5c15884e509fa1bf44ba890703f22362158c753057a046c15041f98b3a16c409580b683ef0b2c15e413796160c140fb81f9026e0af41ce95a8826f07dc09b8b0a83f32c2c0fb87e1026e0af20fbcb0b03ee1f8415e81ad060a1b241508ca3092207e4063864b016e1c6c3cb81f12b9107e62488447018e02da0fbcb0b060a07e209bcca309ca06b415081371266479c0fb84fb016d07de2138797095e07c48e841ad8b5a0a820b9c5cb196904de24282a08123410c7f581ad219901be0378c05060e02440378c050bb250e45fd409180de30142e98bfc80df01bcbe88bfc80df5d7439040438072006c66f864b149609145278bd103a2075c661804318420f0c08a804b2796431c2d686f30e1e0ffcaf38933221a255466690c521c2496c075875f1536279c212838505d5010e021824517a20ffc02583c7026d010e0ea8bd10036235c1ed959f06464bf41948727030e061458c8b83205e38e404a82b10ddd00e61388c2107222a5c0f88f7f048a1d84048804316321b04bbb86df078a097c499893105ba211c45b921b051a02ac0378173198616b4737803882e7075cbea8173033900e6122876107223dfc0918039065a292c52785ad0a3e438c8838c91047e07dc28b874708c228e2037c2452eee24c445b82dd078a1b043b081231496293c2ce81930932100c66181bd07a20f84491849d170a2e0caad873305be20243a3854308c21572021c39112ea260c54b81f1007209142268a6b199a1e5c62f806f0d9e031c02184c90a120b12048c39112ea308454b81f1048a012c19f83c5163233343cb8c5f03be1b3c5b34039807209141c88a9703e210841a0403984e23084122876107222a5c0f889750072336c2ce96e30b5a330c0eb816b16321b7c16e82e10122100a01cc4210636091414f8983068a0d1c0eb84ef059600e403884750c250d1e66f82451986431c2a885ad067e451a1a2c391152e07c412287e1198616b41a0d25119990cfe122804b067e0d0458c83c511ae30821a0c33f0682167446b804b048a30841e18bd1068a336c3b0834705ba0bc45c186d723c6333432c8cde868f0e4420643458096091461083c317a20e4436e433f8096063419f43418326012c19fc29f067b09145e883c3078e308409bd59f163100b60168025026e3f4219dd00113ae3fea18fc31f18d616c413e401d838a007219ac63f060a2812198c47d02c60132197c1b503a501160228358822b011408a404f808a013a195c0451d150c9602287f681970114065431f808a2a7a18ec04519ad0c5e0228baa862701145654301808a2bda00bc045002d049e022812685f3011471042f5808a38da179c04522810b660228c7285ab011492242d3808a5082168c04525190b3602289b4859301144dc42c5808a1f8a161c045148d0afe0228a42856b011468742b3808a2e02153c04516890a8e0228b38854301146594299808a30f214bc04519ed0a460228c10851f01144f04283808a2772140c04519b909fe0228c1e84fb011467f427b808a2e8a13bc0451a4109b60228c6884d301145c64267808a2e9a12ec045196d09560228c4084a7011468c4251808a32ba127c0451905092e0228d1e8493011459e4245808a3382121c04519b109060228bf6847301145e74231808a2b82101c04517d506f602285c68373011462e41a9808a2b3a0aac045162d04a60228b2082430114599410f808a332a084c0451a0503b6022876c81cf039c076911f0a6a3eca076c5370a663eda073cf472245024e2e781b50382403202ec04502b236cc15080bf11ae039c9ba840900be03c4094950b248e01740dc81a90242024a073c2a1017e039c0cc810f02a257d40998129080603c407697810e1a091c44740ed85861c3409840e7aeda36cc15080bf2a16491c07681b9278e05540cd810f02a257d457f80e705ea2cac08484452a110556022848b093212f426185f309b2335c201871b02aa1fca0dcc26305e205341b3840283534d3c20493c7057e12da0acc159036a07048034159a0a606a480a412982aa0e44029d1bf0331004614f80110dca1a8402983052bea08c453940538322006c8ad4011840608143a1829f07221c74824801102b20fe4b1e81bd0ef500461828391053e5d6c11c915b1c961aa41208f7b002204a402981b90b12026a029c04504d2080c0c680530b8d0906102850509fe15fa11cc71d053e1d0c118c18b2a16126a117c3652bea3dfa0dcc159037108b619296c0845704d40d0421b808a086c18b8cfe843701142e98980842f085c10d8eef04fe3b9210dc2850506420a10bd08f21820a0477e4215808e455203cc07917c908362e68c8c810307443a681bc80e7096c42384a10515011602280730fbe075c2e1860e80e71f7c2e196cd00e657fc0eb860d0dda166407c819b02ba0202105ce7d1df243c2103c5db0bb203a20d2c64b0ca60692100c64b0ca6) (q (ReplayFast.packedGroup 6 0x115403a815d20ea042c22d800b20d1004e014882104ea06441fb804b0036052c009811112ee062cb2b8ebb031a1c040e78827105248fc43580a1066e08ec1c340a19e920bb47754013811e00a4410827503220fdc025801b0296028419b823b070e21a441881fd0026505c0b040a183023fa2047c3f7005220841da82750322012c1f7801b12ee0dbca4c8ec1008e052c0478f491f22036c01a83392a5622c422a856f00ea055c850408f866e0e1c4348815106206da023d03520723e244bf846d274900a64bb830506060bc413a819107ee012c00d81cd1b0a542c06a8029004a0284a48843110b6023c0989657033a021c09d81e5281207a47f3903520ea41bc7d180470476431c6dc91bc83d315140f4833704760e1c45888691e0e207c59641e99fd2068c80741cda9320dbc003814b0d1e3b041c38869102a20c40db8f91131e403a0dbc1fd274a004ca888f94800f3e248068007206906461f783f70036414411381b310423d4a0b0cf711f1105661438f4282933b3c7eb412b8a4a3aca094c6f30589049e37981cc80ff027c08b832907724e1403f91f125a9042e8289075148a41ea065c6e309fe0f344af4017802e032c09383d9042d03f61ae8bdf19b5033e0f9814906723d4485582af217502ae055833a81775e1431e40838ba6274a013c1d702c2009c07e8479266e0132013c563004e075431b40278f120e5c05d83ff019e0fc4041846f19ea27344ae937f004e154c1b0869501da15e2013d37d0f12009c1bf875129a5009eb29888f004e06da05dc0cf07fe006c38f83f1253e0e448f8811503aa18dc67a80bb0ba60bca05dc475003621cc1318191030e02ec0a68327044a07aa065c0cb054204a2067c25703aa0cc2055c81309561294769408d85362be4229403b84ee00ec59d83c50046012a01dc02304ee0bc4067803b1a1a4cfc1d78c810c6a5d542d8844712661bdc8f381f88077042c13b402384ee00ec61f87e1039a075c3b0808d01563204baa893324b6237c0958b3b05e20f84a0f8403072202b41e18022825700ec61f8277078a097c0558c812eaa24cc423808d0fc218d435981d707c20564056826b02ca04ac0b78cde82571f840e696ac8157023413b87e10c6a1acc0e6803b187e4cfc59d825f015602b4135816502565ab466f412b811a4cfc59d803b187e09dc05580ad0fc218d4359825f02de09aa055c03b187e09dc046933f16760f143b086151266211c12f87e10c6a1acc0eb81cd03d205940ce80ab02560a320f4c277078a097c26883d102b1023613b87e10c6a1acc0eb81cd007630fc5d2802f167602346408f6f018e06740b28111069e05ac056408d8fc218d401d8ba50dae30fc13082770d665d5449981e90c5a023466f41e98c2e3432046c08d015a1f8431a802f167629ac262408d84ee1f8431a803b174a0c5461f40239a1a18d468b866f011a008a01dc7e1039a5ec466f81e907ba00ec68641e98fc218d4017959f167503cea8580f2828b06140a241df8b82077a0ddc31b03ae25dc674807703d206ec10442bd8dd2080a0adc15b1fe90ac682c8f8120b5039e19780e6854744840da906c85430c0406585a9161d0a2e330865d0c6901de36780c700ee15ca143cf690be23d9210ac82f1bd508364bb839112ea17040b591ab063650e43a1837b0e8a4962008c01112ed07de8a689a72cb107d601781f51e16173415e85d92fa22cea0fac02f05462b34bc28aef062a02b402a803d0e8613b42ed8b3a839b12641624173846a0852017d76f005e05ca0d6c3c707820a62017c2e1005e09dc0d680ad2c1234320d6c27704e225dc61f876103e21b7a017c02f0bb600f2017c6b7005e06b414c81cd015a015403941cd8782174c2ec81cd057a0a0423f82b6835b5e14039c5d9050100be1ec8bd300e602b41e3802e80e7015433d85d9183900be3ce825b0dae0b8435b91690ec658244998513050e211c42788df0e521ddc0fa828b05721c9437e8073005d05cebb78ba502e60c84bc285d916fd05cebb78ba502e609ea0acc39122f225da017d581005e31c2095c1f112ed00f6150812b181e5dbc65a803d02b218d40b9c6d50e090566bb78cb502b21f842674159854200f4bb78cb50256303c5e98b7305f60a8401e976f196a04ac607870502e60a8465191c31266496c0958c0f2ede32d401e8bd316e61b64654923314f500f6585976f196a05cc0958c0f054207dc0b2803d041a18d4359897d16e606b41f082c503ae0562011d4330046129488b420d8256303cbb78cb5054205cc65186b912fa296c5b941f7961600f40b9812b181e0a840569021062207dc13583b10d661afc3e38635016e24dc3d885a70b5e5bb464641f78256303cbb78cb5054202b4188902102e61a0c1eb92ec82e704ac60782a107860f140b941ad8256303c150803d0217042c0564173807a02b209bc3c5009504ae09583e9196904ae2e982bd17b232d4a2a8206807b2c2c15081370c6a05cc15e81f70bf606b401e82ff07fa25d409580b719462a5c0f88796835b0a842d385b1191a141c05b403d857a0a843b08a1f143633944998ca324b6479c0d69411007a02dc4d684270ede1bdc64690d10a4e10c20d6c2a10ec2339449991e71946139427e81f912ea05ac05b41738c6a0a8435981ad284e24cc8f381730562139465181f9016e) (ReplayFast.packedGroup 6 0xe44a1c827103e225d401b85fb008e00e460d8053162605ac663979d059e3162029c00b17a61c145be86d903ce333a023ccf503ae0e4401b85fb04e2002c2ec8c3b02de0e9c63f81bb00ee0f442688b36807f00d401f80470bb22fc2023c00b006a01042ec800d187501060b7823d07860c44341868107621ee4295403f806a33d401f943919b500fe0068041008e0f5c01f404799ea50e460d404199ea50e45e5403f99ea50e467a803f18b201049e28b1280830c445c2800a807f0c4400583c303ae1d842d886bf00ae19f401f81652cb62c4c5be81ed07c217ec8804037881a000402f4035ae6633d2019cc7906ca089a015d68b0c15004e4ba816a8017004c121800b0bb217341259733052d004e005801328720a5a009c00b0ba65d74125400baede092c2ed8250801300243f08cf50e061c5400586c705f6004c34a863a802700cc009802b031a000400d8966806700ac00095f5293205444bb870d008201c2015c2fb0016006c01595cf250500aeb888198804b045c08f874106ea107ca22401380121f8467a871507fa5d6c00586c705f60c2c000801b0c8e515c06a97830a1e04940cd8789005a060c006d37f01da1442004c00b0036003467a8009002613ec38440138002003400582fb06120c2c27d805f0656485c1cc89d90b925c24a85970e8013002c0049216801b0034005830b0002006c02f80130a161704309966106e1004ebad800b0036191c2dd863c8017002c0098cf50f4e0bec185800100361b8c01287150e1604142ac402580be032c31b401380361cc2005d75b0002006c00580130fc2017cb128021874a0112009c1bd0c8d002e005830900361f84278800f00260f7a005c30505f60c2c00d8cf5037a002c3fa87150e161a5428781050249002e000805f19ea0c2c00d81bd066a13fc00d83050fea1c2409293c70015004e00081d8801b13c416d400b9efa0672004c30906160004198871100bd001e0478074800b32440068ca48007169c17b4001801220841fb801b1b9a006c1fb8001049a001c004882100c612e4163836b0016028c0788013000608bc20d802100ce0014ae94021a61604643de40138036001c06c80088017009407885ff02ae29bcb248d5501c6014a004c001000e09341fb801b0012002c00985ff0696008408b93eb09b500860038001049a17fc010802b09b50086000801b052a0662009c19100360fdc0099075029e0004003836f207208d402583b500120fbc0df900d00423e2401a83390a6a0e1cbdc907910d2063c8168ee10216572c51c4021a0ea053c1da95f502a2062c2a3818d205a3b8483c870100662174052906f014e41ea009c1b30011002e0d98dfe80130f8400d83f700023d0c6b6800b006e0644003836f1e9608d40a583b5049a012c004834b0bfe00ac78b8f651ebe00d419c8f748013006c7a18d6d006e08d40a583b5049a3da40508f1702a200847628033008e03fcae1830d009a004c7b686f308aa3d7c3198008808f3da47a183b51eca056423292488043006c6b68097032e00843098cf4806f40b404b8d82805715549f5874300565792005c19107ee006c7a1814b076a001c000824d009609d41818295205a3b141b78f4b046a002c7af8a6f1ed2004c78b8339193a4fb42ba8106802735b4afa855700c1002e0c883f70002001c1b78f4b046a0a54762801b205a0c1413a8f430296012c0058f1706720ed464e845d08ae3db4a978f5c80170fdc00082951d8a00cc00d902d04ea06447a1814b1ada0ed4003834b02a20dbc7b48f4b08b608d400592491eda029c0ac400b80663704a948809266500263c794ae800f0fdc1f0801b1d8e03c4228400183220fdc025801b001240d419b83ef006e0d547c4800b0026019403480011dc203dc22a823b07b6001ca0b818f1d0a040408190792ece3f9c29c809920ce0c5c20c9258806f006c00483f70322004c032806900023b8401b818b00c652646c2403787de2a5a000d0350476012c19b800129f5004e1f78a97002500a637983428027064400d83f7001240d411d804b066e00dc00583e307de0f841ed82f300260a147708063076a3d0c014952b019a0a9c3e583208053051c7e494991f11004e025903504760cdc1e88231129a00a481c8013274a0c6432588310eee480c434893f070e0e2446a814f200900a61f0823b00960cdc01b836f1f9254ac06b8450802741ec81a823b00960cdc81c8047274a0c64418863310d241a41c383891f924b1c2aa95f48013064401483f70096002c1f1801b07c20f6c4bb82f30136035c03280e101b611440a5823b066e0e1c433883907a20b741b7800904f2004c0ee898904320ae48e0842a8137064411d83f700960cdc2e988b0813303dc1ed81170132063c7428183091e026ca9e85530b25026e2ee83e3003645bc04d4001906248fc19b8285000202c2014c3f700520fdc4bb801b03663d2406cc82100c65e02050c14b006a0ce4a95856f1161023e0d680ac80eb0bd405640299fd206ac0d18f491042403a004c14b006e0cdc1c38869106207f49d280092a56036c07080139e96018c776400b84ea06441fb804b003600a4410808f00263f9c81a8141006e0cdc11d838710d2205441893a52072002c5558160801720841fb801b1e860ed400580d903163b82005c30503220fdc1f7801b2a56)))) (q (q (ReplayFast.packedGroup 6 0xca419192fd04e2567c005801707d618dc026858b0946088ca4b8657042e02541698c2b0159005e225895c801b47c41ed959f001a00a2005c3d1002e002c00e805f07a20ca49bf827311ae045c018841500b1017e1e891f1002e567c46b80290652045c9bf827303d500a608987cd005101669bf800b2b9900a600484028017473446b83d123e25d4403f937f0d3247348f887a90c76005c00583d107d2042c46b975101324b5406b83292b3e09c4012950b07a205840da81c700b238140a48fd31faa40ac17788550cf100967df95e50805005e138959f004a235c0c391f1291a0c8c1ff801b00160f441f4978503a205d40c481290946525c0a08143002e51ec0ad4025a3e20f4407d802706520d4c0ea8f9b019e0c8c46b83690c6e05d46e181e3054a00c2005c1d7001647c41e8805d004a003cba8801d2b3e0034089402587a201748f88029018a100c1e891f100ba031400580250652594c0da81c701063f541568e0480530f4402e953d0aa603b42fe400b87a2002a012c3d100160f44194802523e20fa401483ff07fa567c02e817900be00743e6811706ce47343c2405f87a201740549751036a071c04186e9026601fc7eb82e1021900a68f883d100521c9c0ed8b1a8053075c482402583ae0f4401283232dc900961e8805f0136567c8f884030202040c0a382231b8a235c014802501fe09c40b3860a82271f349c281030805039e168815c819f070c7ad81c51fed02ae42681af015502a624a96dd029a16dc2629211056e1d1406781d7015257d43e6953d02e2014403a8fa701cd02a60eb80cf242216dc29396dd02ee125415b801d0e8a1d4405483792b2e057c11540cfa4221d143a885b70a4e5b740bd8177092a0adc262814d0f4e17740eb800103020fcc1f0807503f6060c08995f52a7a04e41b781a100a2542c272859904ea09940f782d9024a0a4c16b8dcb0da23e9406786fd120e1fc40e582f92eaa31b2067c87d03a6072c27082e905f231b42d880ce8227125490885b70a4e5b7415b807503f61d143a884c5043a0dec116822902260684a8586eb027a14e43dd4113a4221d1439e85b7029a5b743d3818b02260a740288b6f2ea203546bb83331e3e3a243c781f4830708bc11683568303075c24a82b70b6e589401b40c5ab9e0072032c065031203120b5c5a5050105a6004809682c31a8435580b509b100760b0801d1e4206cc7ee4167acae06820adc16902b5058600e81b503923c6a0aec27d0b9a09120acc24905c2099a0abc4e32ea213620a8c733061e1cb429f411984c604620a6c09b02a1023e1318691029a4da2005c08f0015020e37980828197032c0054151adb2002a004c0090015052e379828a8023004400541158de6045202dc05b0015051e37985fa828328d4005413f82ce002a09dc67300150496379969a823f1dec005411d9e82002a08cc6ad00150446284800a82171bcc18e41079e32002a082c7a50015040e3798c5282031bcc56440fd843e002a07bd79b001503c6af7800a81c746d400540e187be002a06dd63d0015036637995fa81ab1bcc33b40d38dc6002a058c6c70015029e285800a814b141400540a389f6002a050c5010015026e3f0800a81331c6c00540978e3e002a047c0090fc25862041c00b0106023c2ec80970566174c290921104d1025e04b9073012e1d5c2ec91b702662dec329809907a2050a04cc52d11fe16742d884350ef22d7a04bc5d9012e17648db8b7e812f174cba28b76811f0fa4041800b011e46dc5c185dd04ce2e943ab86b3132a26442d38ce5126624c446f88d5012e12749ac8b9f0da632b44cb865329125acc2ba8577046a5f0c37c409780160fa41338083011e46dc5c1871316d1023e5d28267171e17345c1916f14c616740698b9e81070fa40418b750ba22e3c0389455170501c62ec80708107018ca2a808280eb122c27c8779098e542c26f86e9125e598a038c5d716e901a60178acc80cf17040b5401d838e0072016c7890059019608e80c480c71f14103405b8012016a030c2570661014e2d483c880270e44009404783ae0e4401b4035878a1d1a005c0532ede00d4023800b0bba018459b83c50229018600580352ede01841c88a9703e2014c2d685dd1a1249443cb842118fe5de407e406180a65dbc0058035008e2fc41e185dd0229014e2e98034808f00d42ee976f125a03f201fc1d7006d00d60238035077a011c01a813f008e00fc2ed8053006a33d40058b7100c601842d880b719ea00d40298b71008e00fc1eb800b267e08345848a691781018e00583c3078a2f0458481d707c20e4472b4061808e00fc01a805316e20f5c67a800b0ec21ec449591532406329c26293fb2c5e192c0f897ad1941015e1c0803680a7011c01f85db00a6011c01f83d9006a33d400585b7098a5ab40b28061016e015c3438bc114d62c22030c00b278a2f4c5844053808e00d409f4047afa233d201fc03f006a0ef201fd785006a32c467a803f0016083414f8c7f024616c4baa8931203e18d201fcc3b006a32c428c800b0ec22fc41e1831100a600fc5d093790f8e011c49b867f0f5d00fe61d8bf100a633d42db803f18fe0c44005933f170a2cda029c053006a33d41e88ac1015208942624053a42233d2023c7750c6900fe00596af00ad00d63c4803519ea002c0eb803f12ee) (q (ReplayFast.packedGroup 6 0x1d6c01985d901520aca019c6b706361cd4a4e893f11aa250446f81d707c2079ca2381088037003400b81d70166159c09285b700360f5c2ec82810daa1d6c02b87948037176413f40178066048c67a85d3008a006c05781890326005c8b58115003a04040448f98815f011467a85d3024602bc4e6801d022e0404b7c40af99ea17442e985cd024603a408180e700864df405a86530b5a4522022ccf50ba6173409180450e02159c00e813322de02d401b810301ce194c65680d90bc641ea022ccf50246005c2dd800f09d216742e98115006e02248b5974514c6063402280bb07860a7c05740bb9ffa0322057c0ad1502022a044ccf50ba2174c08b80bb01be0e441e180d48067048c67a85cd0ba6022408a8037015e063c01940af806e33d4380802719de45bc07c847903620462044ccf50ba61734091800d032a061c08a96ad0252040c07380bf00864df41e283c3016a020c05c865300264522042d7551256454c46483212e0e01ee5bf80b701ea5272035c0a904fd0136063859d009a021404480132b3e0bfc0358131034204ac057819e80d71b3c0638e4b1da21332026c0c70b3a013400d819d034200249e28013026a04ea026c0c702da004e2ce804d00260134acf81d70226003c2d88977072207c419280370eca026c02286d500d61394315865902d501ae02681d7001e567c089859d072200dc04d85b1008a1b5419286bb0eca25dc0f8829f025a0c6c2ee832d00f601ac1e883e10e6a0a0414c821304f501ee00786bb0eca0674be28e031b2610c4426820b1162052ca2181e0809b044c2ce82d5018e1b3c3388139025e04b403d80ef0bd60d34102804d0222075409dc123006d04e636780c71b3206840e881d500360134a088e4b160d044e054829f0b3a45bc2b181132d5900d6bb7803482535dbc77d40e7aede039a00bd76f002d049ebb78158822b5dbc08a4071aede01c2092d76f024d048ebb7812880475dbc0114005aede001201dd76f007502eebb780ba82335dbc19e4043aede010a01cd76f007101e6bb78078822f5dbc10d40c1aede0302089d76f028903a6bb780e8809f5dbc027410daede3c2206ed76f01b9042ebb789f8820f5dbc1794103aede3022080d76f0b0103febb78af081f75dbc15a40f3aede2e7a070d76f1321037ebb78c1281af5dbc5ba40d5aede2f12067d76f17490326bb78c3e818b5dbc5a340bfaede308205cd76f17a102debb78b82816b5dbc66a40abaede09da04fd76f04cd0266bb7825c812f5dbc12a4095aede094a049d76f04910246bb78244811b5dbc120408baede2fb2043d76f175d020ebb78b1880ff5dbc5864075aede30da037d76f1731017ebb78ccc80bb5dbc5f2402b8f4e1cf43a285210d49009ebb786468043021c04280d4803b00842b186010bee3b246f28027003a01d400785b101e600ac3dd401d87c20072013c56300421f6c01a40219d92008401b401d8ac637940108ec9004e0074054800d017e380c04f92d5006e0174237808c80bb1bc42fb860109b24ad473d800f0156395c06440279d9254f402e40218042009c04d8562804f00840b195632bbe05a2010c0271cfe017c2b181270b6e0082019c3810066024a036c0a91839017e0b1898d2bbe017c2c384751db9017e0b19563004e39fc2b195df00be0ff41f9800f00ba54f403685b1006901b66f882a31ae21bdc048405f82c6577c2b180270c1d01569e2800e808b5dbc01480450bba086a022c0290bba5dbc07380292ede003c531825305fa09da014d76f04fa003c01480a9048a0954b8388cf24b604cc129827714ae0ad201ac0a9008900a6054976f04ba175c122400f801e00a4bb7824e8053003401497d1006a003c5dd8c8103ae0e444bb803703e2026c63a800f05ee02a4b71403580de003c054804118bd00a6006806f001e5dbc6358029006a01545dd83c30229015602a8720806b003c05c8c6a8053003c18f800f0052317c037800f190200d45dd895516d2017c08c8b0080bf1d5c1e187b11256460c188931d038219f201ac00f18d6015414f80b7002225e40918b010abe146401a4029801e083a00cc0a1012d003e006806d0bb202a403783d700be01b40eb800f072200dc04d86b30636316c39a8c54801f01b4054800f0bb22eca007c06d0152003c037805f07860c44025801901361accac8897d12622d7c5b287711355003e02f806f00fe0f0c014806d001e02a42ec83d718b614c45d9949d063601f462a407f80da003c054806f00be17641eb872f18b500a602f806d001e1acc36a83e100de079ca0f876119ce1e6449988df017a0c1a007c3e103ae026c00480290d120e5c070800f027e041c09d406d80de0f5c2e985db016e01bc02f813318c6480c49e83ab176a0154395405f80be174c136405f815217640dc40598162132a018c037020e4b42012c0090131005e2e985cd067d003646b87a9001a4dfc8e686990d56005c32280df00b1005e00683db002e0ca4138959f03ae00940ba835300624dfc19192fd2f0a002c1f4801d02c2542c22582170219005e0ba83e900be074400b80ba80bf0fa4006817507b60d4c194937f239a0c8c97e801d016a0ee405d405987b60dd4123806c8053002404d840a801b045c00681531b86005e0c2818700360f6c0eb978506a607549bf8189065200c404586ab07b6) (ReplayFast.packedGroup 6 0x24fc49e88df11aa1fc4672801303ae0f84a0f944701522f2200ad33f00661acc499893111be235400e400b801600041f080348017000c0058771000e000436a801b0d66005c00a8941127e237c46a801f0e0a0f5c1f380471292253410086f9145e0b0480280eb1499007e003801b002e000c000800b002a24fc46a894111be1acc00ec00d0552075c0d283e1145e161416040158ee2003436a86b30f36075ca4e83d70bb200bc05489cb15d22ea403191c70de205fc8b48c0b126624c400f88df11aa1674a2f400b8006006c36a800b0e0a003400180170bb201b2005c007001a000c00d801715de0f5c011893d0fe21e6467285d9015200a2003c7610035000600d87610036000c00583d9004624f43f88ce50082002c00e8001006a006c359800b003a0b7400183d90046250446f893d0fe21e6400b800d000e5224672859d145e192c36a884f0092011400a802d11f101261ec97650dc22b9a005c0030036002c011893d0fe21e64672800d0006002c00d86b3064201343e5806900920c6c39a404d80360c841e180030016008c4a086d500260134056800f2c3a0122005c00b07ae0c82024c0030daa006c190870502fa0134029800e808f1b540f08665129500be05489c6803b006c00183d9004624f43f88ce5003a00bc020c04d00650076001801b07b2008c49e87f10f32339400e8771127e23544a088df109e211c36a86b3002e075c2ee916905120b8447c86390e4a0aec37e8237019a192c3318215207e3774473903b2a5632fc0b987b506963f5a017c01b00060f64011893d0fe233942ce86b3002e0034017976515cd00be00d800307b2008c49e87f10f32339400e894111be0104017404595a60c4c8ea82110139010632c817c805f0f643598a2f2dfa252c35182e505c6053c232802f06361cd40be402f929a2524a95401d805e000c00d800d003a17640144033aeaa003a014cb15183a004c383402380061b5400b91d9293a176c2ec803d015204cc298400380361acc00b800d0052000c06480cf00465d9402380ac800700a4006801b002e1d5c019839112ee25d40f880030026019c17b800f00de01d410980448007000c0208045815200e2020c97703e205bc01a83d109a2169c17b817c800725dc0f8800d0082003c1068039000601d2020c00d06421b5c086831b0eae16c4baa91e31262194c45b88d5181607dc09980de8067006c00680290d6600cc32c80448067005c00d8029006602a43ab800d020e1e64495918322a601246ba86d70642031402080b680930034083802900360434024804127060312024c08305c201ea022c06f00ba5d9403a4033802e0154014800d00361acc00b80490066011402880a9026601c405b40538036005c054808480a31d5c35986d700a5011600680a902660112024c2750052003400d86b30f36005c30c86d30ca6015c024832100a2249448f88df0fe2522437c942505562ada028c6530ee6075c80285670b622a0427280508093012432986d30eae017c07080c5078637e4717873b126213ac2738233259223541c296b280bf1b4c3ab86b300a75d941308053015202e2029c16f00a5015e32986d30c3200a4006801b0d661e6c00b96bd132e23ac2d489090df2127c0548803017e098405b403381e63cfc0454029801a006c359801703ae0f8401487570066507c99f82f103da023c0078403028e08441c0839106ce4b6c0458c0b0786069c0b292ef015202d42d481c71fe1011605f85d701bd00ce00b800d00520f8400d8035020e1d843cc893324b600cc04380ff1ff201d2019c017001a00a400d83e1006a1d8408387991266496c05480c1006600ee03c80b880673fe4020805e805300ec064401b802e177400d80ab006600340148097267e1e84049825f07c200d404681070eba0c44054809126c2146c43b93730bae02548e38098806b0a7c4bb91ab0e1900ce00d80ab002e00d404f85dd001a00a409985c1278a1de404a8093024e10d435b80d08043004c056401b803601cc00ec0a9002d006e00b80a90036196400e803302f9006e01083d7293a24f443a893f11aa250446f801d0ee2006c36a801703ae011402b80a90eb6252c351814f00d608e415f82c3070615d403b816503be003c35a945e80ef4ac427a8683145e40a4b7e406b802e00841eb8057293a24f4465970700a9015e0228021003a005c0eb82310eba0c4402b80a902a9015e1eb949d127a21d449f88d51282237c36a936d121606a412c868307c2489ca238120808b00841eb949d003a1dc4022831b00fa05f2022c017015200ce01083d7001a006c00b81d700ee003c2ec927d021d008600b800d004100b610881fe803b003400b801d07ae00862ec806a803b1adc3b8800d00361b5400b949d128224fc49e88df11aa21d43ad801d00662efcb7e82c10d461c94493823f05ce11942b3802d07025124010402d85920b3451c402183ae1774141828f06420a4413783e120ba0ac405e802d004204c2019c01d001a005c329864b0066069453882a727f6080a019c6530c9652744a0884f0d6e096c17088f9042207fc5388203057a1e1c6d0401d8eb6527449f88d51282237c42788470d6e1dc436a801703ae1774019828905c21c9447c86fd0576192c332821109ca08541c8829f0e1a00046d38ddd197e039400e4033802e))) (q (ReplayFast.packedGroup 4 0x550c01f400b8002026c001c003001633d4085801103a20fe41ff86fb00ca00acacc401180020eb4003876119ea000c2e885ad001a037c01e810b01ba009c00985bb07a20f8400780d7254e255449880d5116e23540088151170a01fa009c00119ea000c1d680dd0ac60024201808921fe06d482a40038002000c8b5817b0a42125406987a700260f840ab844b01da1592009c0010f12000c29089cd0f4e002420194d301da1952001ccf50ba633d400385ad172e001c01c80b9001a02fc4aa80b707c2000400380bf01720f0c3b5892b2306255405b8cf501e2000a005c00b19ea004c00b8001001a002406985cd0ba2174c00a804b0786006c08f80db008602044e680d48037020c4e6807e802f004c006800b19ea04dc00ac5cd0ba2174c05f89cd01bd004e0008cf50196000401b8013014a18da009c7bd00020024018400b99ea174c003c0fb0026025400380a90156002c67a8c0d001d004e00380a914c6045a005c007170e000400385bb0162034c0518105156a0092003c0e70002002404d82cb009d000e08385cd010602e405f800303824c72001c0bf2892020a000c017000600342ec800100da000400580070006006c1eb8023127a1fc41d5802119c90006001801b0002002c2ec80070daa1acc00b8771002a0f5c1f380231282) (q (ReplayFast.packedGroup 3 0x3400783810c961d8405682210581003600880030012002c000805b0b82029c071811d001a018200ac00300260014054803a8027002400582cb0005001e004800b00060b2c0008003000e02840094007800a000c00385b70bb208e2009c0030022002c307401183ae000a004c001001100160008003000a002404d8018801b00040618058800b000c000800501520284069864b013603f40eb800d0022004c087815506a209fa009c0030002001405080110baa001a008c0010006075c04d85470235001600080090002000c05080d3001603dc08e800301520cb400880630009004600180010142034c09984d908e2) (ReplayFast.packedGroup 0 0x4400580370002000c0058009003200140098015000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39129 : (runProg 6 (evenMask 217) (s39129,get4 s39129 0) p39129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h47 h64 h78 h91 h94 h96 h103 h106 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7279,(R u1 Z4 1)⟩,⟨Z888,Z4508,Z888,Z888⟩,⟨(R u96 Z1652 96),(R Z5529 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2497,Z6350,Z2497,Z2497⟩⟩,⟨⟨(R u68 Z169 68),Z3601,(R Z7502 u94 94),(R u68 Z169 68)⟩,⟨Z1088,(R Z4678 u114 114),Z1088,Z1088⟩,⟨(R u53 Z1877 53),(R Z5706 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2724 53),Z6581,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3809,(R Z7737 u94 94),Z387⟩,⟨Z1221,Z5137,Z1221,Z1221⟩,⟨(R u103 Z2064 103),(R (R Z5854 u114 114) u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2893,(R (R Z6847 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z645,Z4228,Z645,Z645⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z6138,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7073,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z7375,(R u65 Z26 65)⟩,⟨(R u91 Z948 91),(R Z4612 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3674,(R Z7560 u64 64),(R u65 Z213 65)⟩,⟨Z1125,Z4704,Z1125,Z1125⟩,⟨Z1928,(R Z5803 u114 114),Z1928,Z1928⟩,⟨(R u117 Z2745 117),Z6656,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,Z3860,Z7783,Z436⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z5872 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z6908,Z2911,Z2911⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4286,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1448,Z5309,Z1448,Z1448⟩,⟨Z2350,Z6202,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,Z7429,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4640 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1793,Z5586,Z1793,Z1793⟩,⟨Z2649,(R Z6492 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z268 78),Z3726,(R Z7643 u94 94),(R u78 Z268 78)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z1968,Z5821,Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z6721 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3884,(R Z7839 u64 64),(R u4 Z554 4)⟩,⟨Z1311,Z5201,Z1311,Z1311⟩,⟨(R u42 Z2160 42),Z6006,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2935 121),Z6944,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4312,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1505,Z5386,Z1505,Z1505⟩,⟨(R u78 Z2389 78),Z6260,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3208 u94 94),Z7168,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,Z7462,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4656,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5687 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R Z6545 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z345 4),Z3780,(R Z7692 u94 94),(R u4 Z345 4)⟩,⟨Z1186,Z5086,Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u111 111),Z5837,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u117 Z2834 117),(R Z6792 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4169,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1370 91),Z5251,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7022,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4415,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5404 u114 114),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u47 Z2456 47),(R Z6309 u94 94),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R u96 Z3310 96),Z7197,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z7298,(R u1 Z10 1)⟩,⟨(R Z913 u114 114),Z4512,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5552,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2501 u111 111),(R Z6362 u94 94),(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3620,Z7513,(R u68 Z173 68)⟩,⟨Z1099,(R (R Z4683 u114 114) u124 124),Z1099,Z1099⟩,⟨(R u53 Z1891 53),Z5791,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3828,(R (R Z7747 u64 64) u94 94),(R u1 Z396 1)⟩,⟨(R u96 Z1226 96),Z5161,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2068,(R Z5859 u114 114),Z2068,Z2068⟩,⟨Z2899,Z6876,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z682 78),Z4238,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5294,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R Z2293 u124 124),Z6154,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7081 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7394 u64 64),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z4619,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1735,(R Z5569 u124 124),Z1735,Z1735⟩,⟨Z2581,Z6434,Z2581,Z2581⟩⟩,⟨⟨Z225,Z3689,(R Z7577 u64 64),Z225⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨Z1939,(R Z5808 u124 124),Z1939,Z1939⟩,⟨(R u117 Z2750 117),(R Z6672 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3868,(R Z7793 u64 64),(R u42 Z456 42)⟩,⟨(R u121 Z1279 121),(R (R Z5180 u114 114) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z6915,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4296,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1459,Z5332,Z1459,Z1459⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7124,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,(R Z7434 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4644,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5675,Z1799,Z1799⟩,⟨Z2665,Z6506,Z2665,Z2665⟩⟩,⟨⟨Z277,Z3733,(R Z7650 u94 94),Z277⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1973,(R (R Z5825 u114 114) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2783 117),Z6736,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4125,(R Z7851 u64 64),(R u4 Z561 4)⟩,⟨Z1317,Z5223,Z1317,Z1317⟩,⟨(R u47 Z2194 47),(R Z6026 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2940 121),(R Z6958 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4390,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5392,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u47 Z2402 47),Z6272,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3258 u111 111),(R Z7178 u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3582,(R Z7473 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4662 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z5691,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,(R Z6552 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z352 4),Z3786,Z7701,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5107,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2044,(R Z5841 u114 114),Z2044,Z2044⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6800,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4178 u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1377 91),Z5257,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2243 42),Z6094,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7030 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1592 91),(R Z5409 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2463 47),Z6316,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3321,(R Z7214 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3382,(R Z7342 u64 64),(R u1 Z14 1)⟩,⟨Z917,(R Z4598 u114 114),Z917,Z917⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u111 111),Z6382,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3639,(R Z7523 u94 94),(R u1 Z180 1)⟩,⟨Z1105,(R Z4690 u114 114),Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z5795,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6622,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R (R Z7758 u64 64) u94 94),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5166 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5864,Z2073,Z2073⟩,⟨Z2903,Z6886,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z689 78),Z4249,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5298 u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2320,Z6174,Z2320,Z2320⟩,⟨(R Z3073 u64 64),(R Z7094 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7401 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4626 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5573 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2622,(R Z6453 u94 94),Z2622,Z2622⟩⟩,⟨⟨(R Z249 u14 14),Z3694,(R Z7593 u94 94),(R Z249 u14 14)⟩,⟨Z1137,Z4719,Z1137,Z1137⟩,⟨Z1949,Z5813,Z1949,Z1949⟩,⟨(R u53 Z2754 53),Z6694,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3876,Z7810,(R Z490 u106 106)⟩,⟨Z1291,(R Z5184 u124 124),Z1291,Z1291⟩,⟨(R u42 Z2145 42),Z5978,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2927 57),(R Z6931 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4303 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1472,Z5354,Z1472,Z1472⟩,⟨(R u42 Z2365 42),Z6234,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3181 u64 64),(R (R Z7136 u64 64) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R Z7443 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1808 103),Z5679,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z6526,Z2669,Z2669⟩⟩,⟨⟨(R u103 Z317 103),Z3739,Z7663,(R u103 Z317 103)⟩,⟨Z1176,Z5072,Z1176,Z1176⟩,⟨(R u103 Z2004 103),(R Z5829 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2806,Z6756,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),Z4134,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1330,(R Z5229 u114 114),Z1330,Z1330⟩,⟨(R u47 Z2207 47),Z6042,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2944 121),Z6988,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4395,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1553,Z5396,Z1553,Z1553⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6286,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3292,(R Z7187 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3587,Z7479,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z4668,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5695 u114 114) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6561 u94 94),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3794,Z7708,(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),Z5114,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2053 u39 39),Z5845,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6827,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨(R u91 Z1386 91),Z5281,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u42 Z2254 42),Z6110,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3000 57),(R Z7052 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z864,(R Z4490 u114 114),Z864,Z864⟩,⟨(R u96 Z1638 96),Z5414,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,Z6328,Z2472,Z2472⟩,⟨Z3331,(R Z7253 u94 94),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z7361 u64 64) u94 94),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),Z4608,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6406,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3647,Z7537,(R u65 Z206 65)⟩,⟨Z1118,Z4696,Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R Z5799 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6638,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R (R Z7765 u64 64) u94 94),(R u65 Z427 65)⟩,⟨(R Z1256 u27 27),Z5171,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5868,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2907,Z6901,Z2907,Z2907⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4266,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5302 u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨(R Z3078 u64 64),(R Z7108 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,(R Z7422 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4634,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1788 u39 39),Z5580,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2636,Z6474,Z2636,Z2636⟩⟩,⟨⟨(R Z254 u14 14),Z3712,(R Z7633 u94 94),(R Z254 u14 14)⟩,⟨Z1153,(R Z4726 u124 124),Z1153,Z1153⟩,⟨Z1961,(R Z5817 u114 114),Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R Z6710 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3880,(R Z7826 u64 64),(R Z541 u79 79)⟩,⟨Z1300,(R Z5190 u124 124),Z1300,Z1300⟩,⟨(R u42 Z2154 42),(R Z5990 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2931 121),Z6938,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4307,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1496 u94 94),(R Z5360 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3198,(R Z7144 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3550,Z7456,(R u4 Z145 4)⟩,⟨Z1023,(R Z4652 u114 114),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5683,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R Z6537 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3763,(R Z7681 u64 64),(R u4 Z335 4)⟩,⟨Z1180,Z5081,Z1180,Z1180⟩,⟨(R (R u103 Z2024 103) u111 111),Z5833,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u53 Z2817 53),(R Z6783 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4158,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1337 u94 94),Z5233,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z7005,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4406,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u15 Z1573 15),(R Z5400 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6298,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R u96 Z3299 96),Z7191,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,(R Z7485 u64 64),(R u68 Z165 68)⟩,⟨Z1081,Z4672,Z1081,Z1081⟩,⟨(R u68 Z1862 68),(R Z5699 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z6568 u64 64) u94 94),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3800,(R Z7726 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),(R Z5132 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2058 103),Z5849,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2880 u64 64),Z6835,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4206,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1390 91),(R Z5286 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2261,Z6126,Z2261,Z2261⟩,⟨(R u57 Z3011 57),Z7068,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z879,Z4498,Z879,Z879⟩,⟨(R u96 Z1642 96),Z5523,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2493,Z6336,Z2493,Z2493⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R Z7286 u64 64),(R u1 Z7 1)⟩,⟨Z895,Z4509,Z895,Z895⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5530,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2498,Z6354,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z170 68),Z3602,Z7503,(R u68 Z170 68)⟩,⟨Z1090,(R Z4679 u114 114),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z5707,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6582,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R Z7739 u94 94),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),Z5157,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2065 103),(R Z5855 u114 114),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2894,Z6852,Z2894,Z2894⟩⟩,⟨⟨(R Z651 u79 79),(R Z4230 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1409,Z5291,Z1409,Z1409⟩,⟨(R Z2290 u106 106),Z6142,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7074,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3428,(R Z7387 u64 64),(R u65 Z27 65)⟩,⟨(R u91 Z952 91),Z4614,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u42 Z1720 42),(R Z5566 u114 114),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R Z7563 u64 64),(R u65 Z214 65)⟩,⟨(R Z1126 u94 94),Z4705,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,(R (R Z5804 u114 114) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6658,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z3861,Z7787,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5177,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),(R Z5914 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6909,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4287,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1449,(R Z5310 u124 124),Z1449,Z1449⟩,⟨Z2351,Z6206,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7119,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7430,Z88⟩,⟨(R u4 Z990 4),Z4641,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1794,Z5672,Z1794,Z1794⟩,⟨Z2660,(R Z6493 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z269 78),Z3729,(R Z7644 u94 94),(R u78 Z269 78)⟩,⟨Z1161,Z4731,Z1161,Z1161⟩,⟨Z1970,Z5822,Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z6725,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R Z7842 u64 64),(R u4 Z555 4)⟩,⟨Z1312,(R Z5205 u124 124),Z1312,Z1312⟩,⟨(R u42 Z2161 42),Z6010,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2936 121),(R Z6945 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4374,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,(R Z5387 u124 124),Z1507,Z1507⟩,⟨(R u78 Z2390 78),Z6262,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3209 u94 94),(R Z7169 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,Z7463,(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),Z4658,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z5688,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2683,(R Z6546 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z346 4),Z3782,(R Z7693 u94 94),(R u4 Z346 4)⟩,⟨Z1189,Z5087,Z1189,Z1189⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5838 u114 114),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6796 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4172,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1372 91),(R Z5252 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2240 u111 111),Z6078,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2953 57),Z7023,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4418,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5405 u114 114) u124 124),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u47 Z2458 47),(R Z6310 u94 94),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨(R Z3311 u124 124),Z7198,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z7303,(R u1 Z11 1)⟩,⟨(R Z914 u114 114),Z4590,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1657 96),Z5554,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2502 u111 111),Z6366,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3629,Z7520,(R u68 Z174 68)⟩,⟨Z1100,(R (R Z4684 u114 114) u124 124),Z1100,Z1100⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5792,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R (R Z7753 u64 64) u94 94),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),(R Z5162 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2070,(R (R Z5860 u114 114) u124 124),Z2070,Z2070⟩,⟨Z2900,(R Z6877 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z683 78),(R Z4242 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1418 u27 27),(R Z5295 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6162,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3060,Z7083,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7398,(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z4620,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1739,Z5570,Z1739,Z1739⟩,⟨Z2582,Z6442,Z2582,Z2582⟩⟩,⟨⟨Z228,Z3690,Z7584,Z228⟩,⟨Z1130,Z4714,Z1130,Z1130⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z6674,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3873,Z7801,(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5181 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5966,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),(R Z6916 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4298,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1469,Z5333,Z1469,Z1469⟩,⟨(R u42 Z2359 42),Z6218,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3158,Z7126,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3536,Z7438,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4645,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1802 103),Z5676,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3735,(R (R Z7651 u64 64) u94 94),Z281⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1974,(R Z5826 u114 114),Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z6738 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4126,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1322,Z5226,Z1322,Z1322⟩,⟨(R u47 Z2195 47),Z6030,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2941 121),(R Z6970 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,Z4391,Z758,Z758⟩,⟨(R (R Z1523 u14 14) u32 32),Z5393,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u47 Z2404 47),Z6274,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3259,Z7179,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,Z7474,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4663 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z5692,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,(R Z6553 u94 94),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R Z7704 u64 64),(R u4 Z353 4)⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨Z2046,(R Z5842 u114 114),Z2046,Z2046⟩,⟨(R u117 Z2845 117),(R Z6805 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z613 15),Z4182,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1379 91),Z5277,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u42 Z2245 42),(R Z6098 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2979 121),(R Z7033 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4480,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,Z5410,Z1594,Z1594⟩,⟨Z2465,Z6318,Z2465,Z2465⟩,⟨Z3323,Z7234,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R Z7352 u64 64),(R u1 Z15 1)⟩,⟨Z924,(R Z4600 u114 114),Z924,Z924⟩,⟨Z1680,Z5558,Z1680,Z1680⟩,⟨Z2506,Z6394,Z2506,Z2506⟩⟩,⟨⟨(R u1 Z181 1),Z3641,(R Z7527 u94 94),(R u1 Z181 1)⟩,⟨Z1108,(R Z4691 u114 114),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5796 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2738 117),(R Z6626 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R Z7759 u94 94),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z5168,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,Z5865,Z2076,Z2076⟩,⟨Z2904,Z6896,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z691 78),Z4250,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1422 91),(R Z5299 u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2342 u111 111),Z6176,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3074 u64 64),Z7103,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,Z7403,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4628 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5574 u114 114) u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2623,(R Z6454 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R Z250 u14 14),Z3696,(R (R Z7596 u64 64) u94 94),(R Z250 u14 14)⟩,⟨Z1146,Z4720,Z1146,Z1146⟩,⟨Z1950,(R Z5814 u124 124),Z1950,Z1950⟩,⟨(R u53 Z2755 53),(R Z6697 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3877,(R Z7811 u64 64),(R Z517 u27 27)⟩,⟨Z1294,Z5185,Z1294,Z1294⟩,⟨(R u42 Z2147 42),Z5982,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2928 57),Z6934,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4304 u124 124),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1473,Z5355,Z1473,Z1473⟩,⟨Z2376,Z6236,Z2376,Z2376⟩,⟨Z3183,Z7137,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,(R Z7444 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4649 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨Z2671,(R Z6530 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u103 Z323 103),Z3741,(R Z7666 u64 64),(R u103 Z323 103)⟩,⟨Z1177,Z5074,Z1177,Z1177⟩,⟨(R u103 Z2007 103),Z5830,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2807 53),Z6758,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4135,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,Z5230,Z1334,Z1334⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z6991 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4396,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u15 Z1567 15),(R Z5397 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6290 u64 64),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3293,Z7188,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,Z7481,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4669,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R Z5696 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2715 u114 114),(R Z6562 u94 94),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z367 68),Z3795,Z7719,(R u68 Z367 68)⟩,⟨Z1212,Z5129,Z1212,Z1212⟩,⟨(R Z2055 u39 39),Z5846,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2859,(R Z6828 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z619,Z4188,Z619,Z619⟩,⟨(R u91 Z1387 91),(R Z5282 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2255 42),Z6114,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3001 57),Z7063,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z871,(R Z4492 u114 114),Z871,Z871⟩,⟨(R u96 Z1639 96),(R Z5415 u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2480 u64 64),Z6330,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3337,(R (R Z7256 u64 64) u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7366,(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z4609 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6409 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3649,(R Z7538 u64 64),(R u65 Z207 65)⟩,⟨Z1121,(R Z4697 u124 124),Z1121,Z1121⟩,⟨(R u117 Z1917 117),Z5800,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z6646,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3856,(R (R Z7768 u64 64) u94 94),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5172 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5869 u124 124),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,Z6902,Z2908,Z2908⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4278,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1431 96),Z5303,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2347 u111 111),Z6190,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7113,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,Z7423,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4636,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨Z2637,Z6478,Z2637,Z2637⟩⟩,⟨⟨(R u78 Z262 78),Z3713,Z7639,(R u78 Z262 78)⟩,⟨Z1154,(R Z4727 u124 124),Z1154,Z1154⟩,⟨Z1963,Z5818,Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z3881,(R Z7829 u64 64),Z546⟩,⟨Z1302,(R Z5191 u124 124),Z1302,Z1302⟩,⟨(R u42 Z2157 42),Z5994,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2932 121),Z6940,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4309,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1497 u94 94),Z5362,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2383 78),(R Z6253 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3205,Z7150,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3555,Z7457,(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z4653,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z5684 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,(R Z6538 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z339 4),Z3775,(R Z7684 u64 64),(R u4 Z339 4)⟩,⟨Z1181,(R Z5082 u114 114),Z1181,Z1181⟩,⟨(R (R u103 Z2025 103) u111 111),Z5834,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u53 Z2819 53),Z6785,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4162,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,Z5234,Z1338,Z1338⟩,⟨(R Z2236 u111 111),(R Z6061 u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7008 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4410 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5401,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6302,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R u96 Z3300 96),(R Z7192 u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,(R Z7488 u64 64),(R u68 Z166 68)⟩,⟨Z1082,(R Z4673 u114 114),Z1082,Z1082⟩,⟨(R u68 Z1863 68),Z5701,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6570,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R Z7729 u64 64),(R u68 Z377 68)⟩,⟨(R u96 Z1217 96),Z5134,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2059 103),(R Z5850 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4218,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1391 91),Z5287,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2267,(R Z6129 u94 94),Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z7070,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z882,(R Z4502 u124 124),Z882,Z882⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2494,Z6342,Z2494,Z2494⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7288,(R u1 Z8 1)⟩,⟨Z901,Z4510,Z901,Z901⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5531,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2499,Z6358,Z2499,Z2499⟩⟩,⟨⟨(R u68 Z171 68),Z3603,Z7510,(R u68 Z171 68)⟩,⟨Z1093,(R Z4680 u114 114),Z1093,Z1093⟩,⟨(R u53 Z1881 53),Z5789,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2726 53),Z6584,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3826,(R (R Z7740 u64 64) u94 94),(R u1 Z392 1)⟩,⟨(R u96 Z1223 96),Z5158,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2066 103),(R Z5856 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2895,(R Z6855 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z679 78),Z4233,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1410,(R Z5292 u114 114),Z1410,Z1410⟩,⟨(R (R Z2291 u106 106) u124 124),Z6146,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),Z7077,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,Z7388,(R u65 Z28 65)⟩,⟨(R u91 Z954 91),Z4616,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u42 Z1726 42),Z5567,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2573,Z6426,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z218 65),Z3677,Z7567,(R u65 Z218 65)⟩,⟨(R Z1127 u94 94),Z4706,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1935,(R Z5806 u114 114),Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z6666,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u42 Z444 42),Z3862,(R Z7790 u64 64),(R u42 Z444 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5178 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6912,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4290 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1450,(R Z5311 u124 124),Z1450,Z1450⟩,⟨(R u42 Z2353 42),Z6210,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7120,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,Z7432,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z4642,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1796 103),Z5673,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2661,(R Z6494 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z270,Z3730,(R Z7647 u94 94),Z270⟩,⟨Z1162,Z4732,Z1162,Z1162⟩,⟨Z1971,(R Z5823 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2781 117),(R Z6730 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3954,Z7844,(R u4 Z557 4)⟩,⟨Z1313,Z5206,Z1313,Z1313⟩,⟨(R u42 Z2162 42),Z6014,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2937 121),Z6947,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4386,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u78 Z2394 78),Z6266,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,Z7173,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,Z7464,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z4659,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z5689,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2684,(R Z6549 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z347 4),Z3783,(R Z7695 u94 94),(R u4 Z347 4)⟩,⟨Z1192,Z5103,Z1192,Z1192⟩,⟨Z2030,(R Z5839 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6797,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,Z4174,Z599,Z599⟩,⟨(R u91 Z1373 91),(R Z5255 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2241 u111 111),Z6082,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7026 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4419,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1588 96),(R Z5407 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2459 47),(R Z6312 u94 94),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3317,Z7200,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z7306 u64 64),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),Z4592,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5555,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R Z2503 u111 111),Z6370,(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨Z175,Z3632,(R Z7521 u64 64),Z175⟩,⟨Z1101,(R Z4686 u114 114),Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R Z5793 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3830,(R Z7754 u94 94),(R u1 Z404 1)⟩,⟨Z1231,Z5164,Z1231,Z1231⟩,⟨Z2071,(R (R Z5861 u114 114) u124 124),Z2071,Z2071⟩,⟨Z2901,(R Z6883 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z685 78),(R Z4243 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5296,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2295,(R Z6166 u64 64),Z2295,Z2295⟩,⟨Z3061,Z7086,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3477,Z7399,(R u65 Z32 65)⟩,⟨Z966,Z4622,Z966,Z966⟩,⟨(R Z1760 u106 106),Z5571,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2584,(R Z6446 u64 64),Z2584,Z2584⟩⟩,⟨⟨Z238,Z3691,Z7586,Z238⟩,⟨Z1134,Z4717,Z1134,Z1134⟩,⟨Z1945,(R Z5811 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2752 117),Z6682,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3874,(R Z7802 u64 64),(R u78 Z472 78)⟩,⟨Z1288,(R Z5182 u114 114),Z1288,Z1288⟩,⟨(R u42 Z2138 42),Z5970,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2922 57),Z6917,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4301 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1470,(R Z5337 u124 124),Z1470,Z1470⟩,⟨(R u42 Z2360 42),Z6226,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3179 u64 64),(R Z7128 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3538,Z7439,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4646,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),(R Z5677 u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z289 15),Z3737,Z7656,(R u15 Z289 15)⟩,⟨Z1169,(R Z5070 u124 124),Z1169,Z1169⟩,⟨Z1975,(R Z5827 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z6747 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4127,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,Z5227,Z1328,Z1328⟩,⟨(R u47 Z2196 47),Z6034,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2942 121),(R Z6972 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4393,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5394 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6276,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R Z3261 u111 111),Z7182,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,Z7475,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4664 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R Z5693 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R Z6554 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3789,Z7706,(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5109 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6817 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z614 15),Z4185,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1381 91),Z5278,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,(R Z6100 u64 64),Z2248,Z2248⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7036 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4484,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1597 91),Z5411,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2467,Z6322,Z2467,Z2467⟩,⟨Z3325,(R Z7237 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7353 u94 94),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),Z4602,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),Z5559,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6398 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z186 1),Z3642,(R (R Z7530 u64 64) u94 94),(R u1 Z186 1)⟩,⟨Z1114,(R Z4692 u114 114),Z1114,Z1114⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5797,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2739 117),Z6630,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R (R Z7762 u64 64) u94 94),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z5169 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2082,(R Z5866 u124 124),Z2082,Z2082⟩,⟨Z2905,Z6897,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z693 78),Z4251,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1423 91),(R (R Z5300 u114 114) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2344 u111 111),Z6178,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3075 u64 64),(R Z7106 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,(R Z7410 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4629,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5575 u114 114),Z1765,Z1765⟩,⟨Z2634,Z6462,Z2634,Z2634⟩⟩,⟨⟨Z251,Z3707,(R Z7611 u64 64),Z251⟩,⟨Z1151,(R Z4722 u124 124),Z1151,Z1151⟩,⟨Z1954,(R Z5815 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z6698 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3878,Z7813,(R u91 Z529 91)⟩,⟨Z1296,Z5186,Z1296,Z1296⟩,⟨(R u42 Z2149 42),Z5986,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2929 57),Z6935,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4305,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1487,Z5356,Z1487,Z1487⟩,⟨Z2377,Z6238,Z2377,Z2377⟩,⟨(R Z3184 u64 64),Z7140,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3547,(R Z7448 u94 94),(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R Z4650 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,(R Z5681 u114 114),Z1818,Z1818⟩,⟨Z2674,(R Z6533 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z328 u79 79),Z3756,(R Z7672 u64 64),(R Z328 u79 79)⟩,⟨Z1178,Z5076,Z1178,Z1178⟩,⟨(R u103 Z2010 103),Z5831,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2808 53),Z6760,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1335 u94 94),Z5231,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨Z2946,(R Z6997 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4398 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1568,Z5398,Z1568,Z1568⟩,⟨(R u47 Z2413 47),(R Z6292 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u96 Z3294 96),Z7189,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,(R Z7482 u64 64),(R u68 Z163 68)⟩,⟨Z1076,Z4670,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5697 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z6565 u64 64) u94 94),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3797,Z7723,(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),Z5130,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2056,(R Z5847 u124 124),Z2056,Z2056⟩,⟨Z2865,Z6831,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z631 78),Z4190,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1388 91),Z5284,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2256 42),Z6118,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3002 57),Z7064,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z875,Z4493,Z875,Z875⟩,⟨(R u96 Z1640 96),(R Z5416 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2491,Z6332,Z2491,Z2491⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7369 u64 64),(R u65 Z24 65)⟩,⟨(R u91 Z945 91),(R Z4610 u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1703 65),(R Z5563 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6410 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3651,Z7544,(R u65 Z208 65)⟩,⟨(R Z1123 u94 94),(R Z4698 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1924,Z5801,Z1924,Z1924⟩,⟨(R u117 Z2743 117),(R Z6650 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3858,Z7771,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5174,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5870 u124 124),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2909,Z6905,Z2909,Z2909⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4282,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1432 96),(R Z5304 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2348,(R Z6193 u94 94),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7114,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,(R Z7424 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4638 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1790 u39 39),(R Z5584 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3715,Z7641,(R u78 Z263 78)⟩,⟨Z1155,(R Z4728 u124 124),Z1155,Z1155⟩,⟨Z1965,Z5819,Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6717,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3882,Z7833,(R u4 Z548 4)⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨(R u42 Z2158 42),Z5998,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u121 Z2933 121),Z6941,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4310,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1498 u94 94),Z5382,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2384 78),(R Z6254 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3206 u94 94),Z7165,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3559,Z7459,(R u4 Z149 4)⟩,⟨(R u53 Z1030 53),Z4654,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6541 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z340 4),Z3776,(R Z7687 u64 64),(R u4 Z340 4)⟩,⟨Z1182,Z5083,Z1182,Z1182⟩,⟨(R u103 Z2026 103),(R Z5835 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2821 53),Z6787,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4166 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1339 u94 94),Z5249,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2237 u111 111),(R Z6062 u94 94),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),Z5402,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨(R u96 Z3305 96),Z7193,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,(R Z7500 u64 64),(R u68 Z167 68)⟩,⟨Z1084,(R Z4674 u114 114),Z1084,Z1084⟩,⟨(R u68 Z1864 68),(R Z5702 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6578,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3805,(R Z7733 u94 94),(R u68 Z378 68)⟩,⟨Z1218,(R Z5135 u124 124),Z1218,Z1218⟩,⟨(R u103 Z2061 103),(R Z5851 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2883 u64 64),(R Z6839 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4222,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1392 91),Z5288,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2273,(R Z6130 u94 94),Z2273,Z2273⟩,⟨(R Z3024 u27 27),Z7071,(R Z3024 u27 27),(R Z3024 u27 27)⟩⟩,⟨⟨Z885,(R Z4504 u124 124),Z885,Z885⟩,⟨(R u96 Z1650 96),Z5525,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2495,(R Z6346 u64 64),Z2495,Z2495⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z7297 u94 94),(R u1 Z9 1)⟩,⟨Z911,Z4511,Z911,Z911⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5551,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2500,(R Z6361 u94 94),Z2500,Z2500⟩⟩,⟨⟨(R u68 Z172 68),Z3613,(R Z7511 u64 64),(R u68 Z172 68)⟩,⟨Z1098,(R (R Z4682 u114 114) u124 124),Z1098,Z1098⟩,⟨(R u53 Z1888 53),(R Z5790 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z6594,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3827,(R Z7744 u94 94),(R u1 Z395 1)⟩,⟨Z1224,(R Z5159 u114 114),Z1224,Z1224⟩,⟨Z2067,(R Z5858 u114 114),Z2067,Z2067⟩,⟨Z2897,(R Z6873 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z680 78),Z4234,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5293,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6150,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7078,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R Z7391 u64 64),(R u65 Z29 65)⟩,⟨Z956,Z4618,Z956,Z956⟩,⟨(R u42 Z1729 42),Z5568,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2576,Z6430,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z219 65),Z3679,Z7576,(R u65 Z219 65)⟩,⟨(R Z1128 u94 94),Z4707,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R Z6670 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u42 Z450 42),Z3866,Z7792,(R u42 Z450 42)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5179 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),Z6913,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4293,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1453,Z5312,Z1453,Z1453⟩,⟨(R u42 Z2354 42),Z6212,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7123,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R Z7433 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z4643,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1797 103),(R Z5674 u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,Z6502,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z274 78),Z3732,(R Z7648 u94 94),(R u78 Z274 78)⟩,⟨Z1163,Z5057,Z1163,Z1163⟩,⟨Z1972,(R Z5824 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z6734,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4122,(R Z7845 u64 64),(R u4 Z560 4)⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨(R u121 Z2938 121),(R Z6949 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4389,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1518,Z5390,Z1518,Z1518⟩,⟨(R Z2395 u106 106),Z6270,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3233 u64 64),Z7176,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3581,(R Z7467 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z4661 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z5690 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2689,(R Z6550 u94 94),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R (R Z7696 u64 64) u94 94),(R u4 Z351 4)⟩,⟨Z1198,Z5106,Z1198,Z1198⟩,⟨Z2042,(R (R Z5840 u114 114) u124 124),Z2042,Z2042⟩,⟨(R u117 Z2843 117),Z6798,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z611 15),Z4175,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1375 91),Z5256,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7027,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z833,Z4420,Z833,Z833⟩,⟨(R u91 Z1590 91),Z5408,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2461 47),Z6314,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3319,(R Z7201 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,(R Z7319 u64 64),(R u1 Z13 1)⟩,⟨(R Z916 u114 114),Z4596,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1659,(R Z5556 u124 124),Z1659,Z1659⟩,⟨(R Z2504 u111 111),Z6378,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3635,(R Z7522 u94 94),(R u1 Z176 1)⟩,⟨Z1103,(R Z4689 u114 114),Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z5794,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6614,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R Z7755 u94 94),(R u65 Z415 65)⟩,⟨Z1235,Z5165,Z1235,Z1235⟩,⟨Z2072,(R Z5862 u114 114),Z2072,Z2072⟩,⟨Z2902,Z6884,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z687 78),Z4246,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1420 u32 32),Z5297,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2299 47),Z6170,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3072,Z7093,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z7400,(R u65 Z33 65)⟩,⟨Z970,Z4624,Z970,Z970⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5572 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩⟩,⟨⟨Z244,Z3692,(R Z7587 u64 64),Z244⟩,⟨Z1135,Z4718,Z1135,Z1135⟩,⟨Z1946,Z5812,Z1946,Z1946⟩,⟨Z2753,(R Z6686 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3875,Z7808,(R u78 Z478 78)⟩,⟨Z1290,Z5183,Z1290,Z1290⟩,⟨(R u42 Z2140 42),Z5974,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2926 57),Z6923,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4302 u124 124),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1471,Z5339,Z1471,Z1471⟩,⟨Z2362,(R Z6230 u64 64),Z2362,Z2362⟩,⟨(R Z3180 u64 64),(R Z7135 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,Z7442,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4647,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5678,Z1805,Z1805⟩,⟨Z2668,Z6518,Z2668,Z2668⟩⟩,⟨⟨(R Z304 u39 39),Z3738,(R Z7659 u64 64),(R Z304 u39 39)⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z1976,Z5828,Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z6749,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4128,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z6981 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4394,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5395,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u47 Z2407 47),Z6278,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3263 u111 111),Z7186,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,(R Z7478 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),Z4666,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R Z5694 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6556 u94 94),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3793,Z7707,(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R Z5112 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2052 u39 39),(R Z5844 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2847 117),Z6820,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4186,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1384 91),(R Z5279 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 Z2253 42),Z6102,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩,⟨⟨Z859,Z4486,Z859,Z859⟩,⟨(R u96 Z1637 96),(R Z5412 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2469,Z6326,Z2469,Z2469⟩,⟨Z3327,(R Z7248 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z7357 u94 94),(R u65 Z20 65)⟩,⟨Z940,Z4604,Z940,Z940⟩,⟨(R u65 Z1692 65),(R Z5560 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3644,Z7535,(R u65 Z202 65)⟩,⟨Z1115,Z4693,Z1115,Z1115⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5798,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2740 117),Z6634,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R Z7764 u94 94),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5170,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,(R Z5867 u124 124),Z2083,Z2083⟩,⟨Z2906,(R Z6900 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z696 78),Z4258,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5301 u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2345 u111 111),Z6182,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3076,Z7107,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7411,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4630,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1787 u39 39),(R Z5576 u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩⟩,⟨⟨(R Z253 u14 14),Z3710,(R Z7629 u64 64),(R Z253 u14 14)⟩,⟨Z1152,(R Z4725 u124 124),Z1152,Z1152⟩,⟨Z1959,Z5816,Z1959,Z1959⟩,⟨(R u53 Z2757 53),(R Z6700 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3879,(R Z7817 u64 64),(R u91 Z535 91)⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨(R u42 Z2151 42),(R Z5989 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),Z6937,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4306,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1495 u94 94),(R Z5357 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2378 78),Z6242,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3196,Z7141,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3548,(R (R Z7452 u64 64) u94 94),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4651 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5682,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z6536 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z334,Z3762,(R Z7677 u64 64),Z334⟩,⟨Z1179,Z5080,Z1179,Z1179⟩,⟨(R u103 Z2013 103),(R Z5832 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2810 53),(R Z6778 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4154,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1336 u94 94),(R Z5232 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4404,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u15 Z1569 15),Z5399,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6294,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3298,Z7190,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,Z7484,(R u68 Z164 68)⟩,⟨Z1079,Z4671,Z1079,Z1079⟩,⟨(R u68 Z1860 68),Z5698,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),(R (R Z6566 u64 64) u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3799,Z7725,(R u68 Z372 68)⟩,⟨Z1215,Z5131,Z1215,Z1215⟩,⟨(R u103 Z2057 103),Z5848,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),Z4198,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1389 91),Z5285,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u42 Z2258 42),Z6122,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3010 57),(R Z7067 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z877,Z4496,Z877,Z877⟩,⟨(R u96 Z1641 96),Z5417,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2492,Z6334,Z2492,Z2492⟩,⟨Z3341,(R Z7264 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z7373,(R u65 Z25 65)⟩,⟨Z947,(R Z4611 u124 124),Z947,Z947⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3671,(R Z7545 u64 64),(R u65 Z212 65)⟩,⟨(R Z1124 u94 94),Z4701,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1926,(R Z5802 u114 114),Z1926,Z1926⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,Z7772,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5175 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5871,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2910,Z6906,Z2910,Z2910⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4283,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨(R u42 Z2349 42),(R Z6194 u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7116,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,Z7425,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4639 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1791 u39 39),(R Z5585 u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2646,(R Z6490 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z264,Z3725,(R Z7642 u64 64),Z264⟩,⟨Z1158,Z4729,Z1158,Z1158⟩,⟨Z1966,(R Z5820 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6719,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3883,(R Z7836 u64 64),(R u4 Z551 4)⟩,⟨Z1310,Z5194,Z1310,Z1310⟩,⟨(R u42 Z2159 42),Z6002,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2934 121),Z6942,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4311,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1499,Z5383,Z1499,Z1499⟩,⟨Z2388,Z6258,Z2388,Z2388⟩,⟨(R Z3207 u94 94),(R Z7166 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3563,(R Z7460 u64 64),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),Z4655,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z5686,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R Z6542 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z341 4),Z3778,(R Z7688 u94 94),(R u4 Z341 4)⟩,⟨Z1183,(R Z5085 u124 124),Z1183,Z1183⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5836 u124 124),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u117 Z2833 117),Z6789,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4168 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1340 u94 94),Z5250,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2238 u111 111),Z6070,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4414,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1583 96),(R Z5403 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 Z2455 47),Z6306,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R u96 Z3306 96),Z7194,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3599,Z7501,(R u68 Z168 68)⟩,⟨Z1087,(R Z4676 u114 114),Z1087,Z1087⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z6580,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3806,(R Z7736 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),Z5136,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2062 103),Z5852,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2892,(R Z6843 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z644,Z4224,Z644,Z644⟩,⟨(R u91 Z1393 91),(R Z5289 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2275,Z6134,Z2275,Z2275⟩,⟨(R u121 Z3036 121),(R Z7072 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨(R u96 Z1651 96),(R Z5526 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2496,(R Z6348 u64 64),Z2496,Z2496⟩,⟨Z3355,(R Z7277 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39129 ok39129)
