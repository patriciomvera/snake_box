import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s30071 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1144016568389910586) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 8560181040999756775438) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 8925839367) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 1117004868378099788) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 9371972930014716657754) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 7305739403486046912544) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 927837189810274350) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 1135019264605519916) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066907) (lf 846761398985261082) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347516) (lf 846777891189915704) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894349) (lf 1026932874152804428) (lf 12684894349) (lf 12684894349)) (node (lf 1144019321196232862) (lf 8486484154289517969454) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074083391570215076) (lf 140752723689542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3342685) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 8043708269816829296716) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 140750105313300) (lf 1958095) (lf 1958095))) (node (node (lf 1155085) (lf 119857371365381) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1026940572411920474) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 138001326563388) (lf 14027432137) (lf 14027432137)) (node (lf 2072821) (lf 1153035864554209312) (lf 2072821) (lf 2072821))) (node (node (lf 10256777027746147745798) (lf 837768495797583924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424494424216) (lf 1144034160575987756) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1576329145188302926) (lf 1022439171941974048) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 9445881521099734106334) (lf 7969885255928744820796) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421577519247) (lf 981897977390645326) (lf 87421577519247) (lf 87421577519247)) (node (lf 4765294659) (lf 9297996781644673400884) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 1153009474932572172) (lf 66527500755017) (lf 66527500755017)) (lf 3260715))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 837765198806204462) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 9298276018015710412876) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919729) (lf 8191201127926667378710) (lf 17248919729) (lf 17248919729))) (node (node (lf 113810124972175) (lf 95666437472300) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579237) (lf 918829986595848236) (lf 31339638579237) (lf 31339638579237)) (node (lf 14497235140) (lf 1022418280012775438) (lf 14497235140) (lf 14497235140)) (node (lf 2089207) (lf 1153030367264423972) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 8486313017503677579310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248805025) (lf 140754334040102) (lf 17248805025) (lf 17248805025)) (node (lf 3547567) (lf 1153040264614051902) (lf 3547567) (lf 3547567))) (node (node (lf 158331889188880) (lf 125353386082390) (lf 158331889188880) (lf 158331889188880)) (node (lf 15369609413) (lf 1135006070466068532) (lf 15369609413) (lf 15369609413)) (node (lf 9150634525732254580904) (lf 1153049057351761932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359035))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1135006072748081204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 9372062995410194464846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 8191201130125690634266) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 125353386082348) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 1144013269854748716) (lf 12819308723) (lf 12819308723)) (node (lf 1549304248486395928) (lf 124808529051668) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445854497302812360920) (lf 1153022671488221232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550660251) (lf 1026922978682372154) (lf 12550660251) (lf 12550660251)) (node (lf 138551150198964) (lf 9298077843139431333934) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 882808887701962812) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 140750776664134) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 1117012563415990362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 918836584336949306) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941675) (lf 1153011674090078222) (lf 1941675) (lf 1941675)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1135033558256893957) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 9371927876426256826426) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 1153035863346249742) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 10604306476) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 981897979068366926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396576851988690042896) (lf 9298276025712291807322) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 7010609512704666730528) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 1035923578652311557) (lf 3422773267) (lf 3422773267)) (node (lf 3825639449) (lf 1026933971449659436) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 1044959918455324698) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975724) (lf 1153025970560024632) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103364831690892) (lf 1117004866700378188) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228325425) (lf 9150611976940543574062) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 98966650126380) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 981896874993303628) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1044943972181000212) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 125354929856612) (lf 9731940491) (lf 9731940491)) (node (lf 3959840787) (lf 1144034162723766362) (lf 3959840787) (lf 3959840787)) (node (lf 1712273) (lf 1022405085738827788) (lf 1712273) (lf 1712273)) (node (lf 2007221) (lf 1153043561135718432) (lf 2007221) (lf 2007221))) (node (node (lf 711652314142883974) (lf 98964972683316) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 1144039658134208556) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587343) (lf 1022418281489170468) (lf 17114587343) (lf 17114587343)) (node (lf 17249067257) (lf 1153035866433257532) (lf 17249067257) (lf 17249067257))) (node (node (lf 122608365592731) (lf 1035941170838618117) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161584323) (lf 8412634130898297126964) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 8191093036038052151308) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 981880386882322478) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1035941170838683726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638077617) (lf 7969885235038023893014) (lf 15638077617) (lf 15638077617))) (node (node (lf 113811198828687) (lf 112155286667269) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 1026916379263352876) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376332484) (lf 140752723230734) (lf 16376332484) (lf 16376332484)) (node (lf 66527500640313) (lf 1153018272770555942) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1144013270325116980) (lf 14563942553) (lf 14563942553)) (node (lf 8389107771) (lf 7527109347266800336942) (lf 8389107771) (lf 8389107771)) (node (lf 17248690337) (lf 1022431476434206768) (lf 17248690337) (lf 17248690337)) (node (lf 3227913) (lf 1153049060707205182) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 9298140896832749518900) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 140747017977870) (lf 893003) (lf 893003)) (lf 3506491))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 26941189349391) (lf 102265185288250) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945543) (lf 1135026961187029078) (lf 122609573945543) (lf 122609573945543)) (node (lf 679987) (lf 1153030366593335322) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 136348368306220) (lf 9731956877) (lf 9731956877)) (node (lf 16577454265) (lf 981886979388424236) (lf 16577454265) (lf 16577454265)) (node (lf 16711885001) (lf 1022401787874983958) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 8191210149419573297200) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 1116994971229945914) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 8412643134799017001006) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 1022431477239513148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 999913472794525776) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 1144034161180262490) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286983) (lf 9298077849736501100602) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153018271159943182) (lf 1958059) (lf 1958059)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 9371972912422530613306) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 1153043559927758862) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 98966650806324) (lf 11476770955) (lf 11476770955)) (node (lf 3288719401) (lf 1135020366399242318) (lf 3288719401) (lf 3288719401)) (node (lf 1513254010118275088) (lf 9371981942711529554020) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566565) (lf 855771896305139744) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1116988373152940039) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 119852807929900) (lf 8120639513) (lf 8120639513)) (node (lf 191321265094732) (lf 1022418281220735008) (lf 191321265094732) (lf 191321265094732)) (node (lf 1139548161054703804) (lf 972878680756518968) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357615247) (lf 1135019264605519879) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094107681) (lf 9371981913024715604014) (lf 4094107681) (lf 4094107681)) (node (lf 131407143297191) (lf 140753059471464) (lf 131407143297191) (lf 131407143297191)) (lf 3260709))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 10603905068) (lf 15637815465) (lf 15637815465)) (node (lf 59929625501773) (lf 1135019264605601868) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248936169) (lf 140752387293204) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 138549069316101) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1117019162029260902) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 1022421578413490188) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 6936768495413189017636) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1144050653250650156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612319) (lf 1022431475628900388) (lf 140202699612319) (lf 140202699612319)) (node (lf 2105597) (lf 999902477678247996) (lf 2105597) (lf 2105597))) (node (node (lf 122608365592719) (lf 1117005966346223694) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 927840485056823348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 1153024868095590412) (lf 15638257865) (lf 15638257865)) (lf 3522863))) (node (node (node (lf 139271) (lf 3473779) (lf 139271) (lf 139271)) (node (lf 33538393350181) (lf 1135002774213197870) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 8412697195586731589710) (lf 1695823) (lf 1695823)) (node (lf 1071986469257216176) (lf 7969930271034297679894) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7600842271574581174406) (lf 113258757996588) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025198314593222676) (lf 1144009971319816236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 124805307432980) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543862660726840) (lf 1153030367398641702) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50031738707987) (lf 918836587625283642) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074925) (lf 8412553062806469427246) (lf 4094074925) (lf 4094074925)) (node (lf 140752388227232) (lf 140754334122032) (lf 140752388227232) (lf 140752388227232)) (node (lf 3178765) (lf 140750642446404) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 138547525812310) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 9371972909123995729972) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8191029986742780477454) (lf 909355) (lf 909355)) (lf 3408193))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1116994972773449786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 1135033558256894038) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 6789194540624220913696) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 138546786959367) (lf 10805715085) (lf 10805715085)) (node (lf 12819259543) (lf 1135009369000722476) (lf 12819259543) (lf 12819259543)) (node (lf 51133398278171) (lf 1022420479572934678) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072827) (lf 1153030368069730352) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776331) (lf 1144016568389681159) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 9371873826633658515502) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 1044938474623098940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 140751984623704) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682362613892) (lf 1117018060839911524) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028805) (lf 8486430117691059191866) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1153022669206519822) (lf 1663147) (lf 1663147)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1135043454599921784) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 9298276008120105762874) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 140748226035732) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 113260301951054) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 126454441230422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 9298276032309361573990) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 8191246169420499304480) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243022085866012676) (lf 1135002772669693998) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16711622837) (lf 139646433148972) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1022425977802244128) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902398014) (lf 855787289467928636) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282391) (lf 1144026463994478599) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441185969646010400) (lf 7527109350565335220276) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076843046387410583718) (lf 738667307118788620) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 136350046027820) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 9371972922318135263308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 7305739397988488773654) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723237347941498886) (lf 139648580960261) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466515) (lf 1144050655398183032) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 1022399588314824718) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1153022670682914852) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 1116991672560844852) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 7600869301964008489006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805081) (lf 846767996055027750) (lf 17248805081) (lf 17248805081)) (node (lf 3260675) (lf 891817185998585918) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104910) (lf 1144027564110495822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758931139) (lf 9150512901047276126260) (lf 13758931139) (lf 13758931139)) (node (lf 15638241449) (lf 1153030365653811212) (lf 15638241449) (lf 15638241449)) (lf 3424565))) (node (node (node (lf 204817) (lf 3408249) (lf 204817) (lf 204817)) (node (lf 59926403915789) (lf 927840489888661556) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232238784527) (lf 9371927887421373104206) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 999881586957320214) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 119855827861548) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675520925874) (lf 981883680853491756) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1777753) (lf 124806918242324) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 1153043561538371622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1270064576834265106) (lf 102263641784378) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 1022431476971077688) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 1153035867104346182) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 1035947767908483077) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 9298276004821570879540) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 6789122473134578204686) (lf 1958125) (lf 1958125)) (lf 3424579))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 112160789938252) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 1144052852273938518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 8191147090228696973344) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 837765197128482862) (lf 14027071633) (lf 14027071633)) (node (lf 16577257623) (lf 981896874993221676) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357895706) (lf 1022405086678351898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 140749300269104) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 112159112216652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 1116988373153267758) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229124) (lf 1022431477910601798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 1153049062854688862) (lf 3277079) (lf 3277079))) (node (node (lf 10847144904496058220550) (lf 1135032459349426276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 981886979388653626) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1153025967741452302) (lf 7315693645) (lf 7315693645)) (lf 3260753))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1117019159478976517) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 8486484160886587736122) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 1153030365788028942) (lf 1941733) (lf 1941733))) (node (node (lf 7379454317793767374980) (lf 95666437472263) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1135019266887614540) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 9150621008329054142554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 7674674284960909033504) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 95666437799982) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287171734) (lf 1144026463994478636) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245001371) (lf 1022420479841370138) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675216444) (lf 8191201146618365050936) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103364831690892) (lf 1035940071326973957) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228358201) (lf 9150566940944269787182) (lf 4228358201) (lf 4228358201)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 1144052852273938439) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 8486430127586663841868) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 104459779162132) (lf 1958063) (lf 1958063))) (node (node (lf 9887652990688889487364) (lf 119857371717722) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 1035947771666677850) (lf 3959857203) (lf 3959857203)) (node (lf 1712333) (lf 124803965157388) (lf 1712333) (lf 1712333)) (node (lf 16980549813) (lf 1153040262600785952) (lf 16980549813) (lf 16980549813))) (node (node (lf 1252047977019793414) (lf 918833288956182580) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1531963) (lf 1035953265466703916) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 1044959918857977888) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099734106302) (lf 8191246184813662093372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014032031895) (lf 981897977524863054) (lf 105014032031895) (lf 105014032031895)) (node (lf 97322144410151951708749891) (lf 9371783757939645825076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 7231862344203410636812) (lf 66527500754985) (lf 66527500754985)) (lf 3375405))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 918829992099020846) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 9372062994310682837068) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906513073) (lf 1153024868766679062) (lf 15906513073) (lf 15906513073))) (node (node (lf 113811198713999) (lf 98964972404780) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538930286629) (lf 927837185984806956) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376332498) (lf 846754801915494414) (lf 16376332498) (lf 16376332498)) (node (lf 2023655) (lf 1153035864822644772) (lf 2023655) (lf 2023655))) (node (node (lf 12416393367) (lf 1135006070465789959) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9150395804158429397038) (lf 1548349) (lf 1548349)) (node (lf 17248755921) (lf 1022418282294476848) (lf 17248755921) (lf 17248755921)) (node (lf 3383707) (lf 999903577189875774) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 126452763508822) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 1144013269855027252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 720654007852498958) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1144013272002838580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974931) (lf 1153024869035114522) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 126450682658821) (lf 3288604689) (lf 3288604689)) (node (lf 12416606359) (lf 918836583665713196) (lf 12416606359) (lf 12416606359)) (node (lf 1777865) (lf 15234465812) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812360888) (lf 7010609521500759752752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698143899) (lf 1035930177802911802) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 891816086956720188) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 1153043563685855302) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 1135026961791287386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 8043699252721969889338) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958115) (lf 7674593210272011567118) (lf 1958115) (lf 1958115)) (lf 3293509)))) (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1135033558861054054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8486529196882861523002) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8191327224318187470862) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885902347) (lf 95668115906606) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 1026933975342153806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396576851988690042896) (lf 9372063002007264231514) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389599349) (lf 846764697050382368) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1117005965339246636) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1022407286104293408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131196) (lf 1153029269094957112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12617728140) (lf 1117004866834595916) (lf 12617728140) (lf 12617728140)) (node (lf 4228325409) (lf 9298185929530488422446) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 140752723771472) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 102265185058860) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 1026932871938097228) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718415) (lf 140750776483860) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758472331) (lf 125354929872996) (lf 13758472331) (lf 13758472331)) (node (lf 11289668610479358230546) (lf 1117018062517633124) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1153049058693939232) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 98965106901044) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1135033558256893996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14966972575) (lf 846766896543399972) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 972880879779774524) (lf 2105599) (lf 2105599))) (node (node (lf 105014031999119) (lf 1035941172919189582) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 9150503893848021368884) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 1153011673955860492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359023))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 1026916383156109358) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697804) (lf 1117005965339312206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248690353) (lf 8191246163922941165590) (lf 17248690353) (lf 17248690353))) (node (node (lf 6420178585566483398790) (lf 112159112134700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 1035923578652311596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 140754333843470) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 1153022670817132582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 1144013269854748679) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 7600896323561772761134) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752388292816) (lf 1044959919931719728) (lf 140752388292816) (lf 140752388292816)) (node (lf 3260681) (lf 1153030369411907652) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 138546787303429) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 9371927873127721943092) (lf 47834057990211) (lf 47834057990211)) (node (lf 892971) (lf 5903633721598635327502) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 981886983952089146) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 1144034160575987798) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 1153035864151556122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 136348502523948) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 1026922976333217836) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 1022405086409916438) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1153025970023153712) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 1135009369605242938) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 8486430111093989425198) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 972880880249536572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 140751447752784) (lf 3227925) (lf 3227925))) (node (node (lf 1026913085091496068) (lf 1035953265466703877) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 9371864826031473524794) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 7674674275065304383502) (lf 1859787) (lf 1859787)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 1144040757645852679) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 9150620990736868098106) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 1153049057485979662) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 102265185673274) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 1144027565653999694) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9298276031209849946212) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 8191210140623480274976) (lf 8389566517) (lf 8389566517))) (node (node (lf 945853788618670227) (lf 1135002771930857477) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289616048152) (lf 125351037157420) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 191323345494106) (lf 846764697520144416) (lf 191323345494106) (lf 191323345494106)) (node (lf 2089087) (lf 140749837140024) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 1135019265344110668) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094042145) (lf 9298276001523035996206) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 140754334580840) (lf 135805189808295) (lf 135805189808295)) (lf 3309861))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 119857371365420) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 1144026463994560588) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040927441) (lf 7305631311597431685142) (lf 16040927441) (lf 16040927441))) (node (node (lf 43433863553039) (lf 138549069389948) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 1135033560538775654) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 1022425976460066828) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 7010555471708161441828) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 1144052852273938476) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699514015) (lf 124805576359972) (lf 140202699514015) (lf 140202699514015)) (node (lf 2105593) (lf 140750105575484) (lf 2105593) (lf 2105593))) (node (node (lf 7010483411371519295630) (lf 1135020364721520718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 8043708256622689763380) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 855760901188861964) (lf 15638257833) (lf 15638257833)) (lf 3309873))) (node (node (node (lf 204807) (lf 3539315) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 1144009973467955246) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 8486484171881704013902) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153052362329948336) (lf 8191291199919214952470) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187857) (lf 8926183468) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 837768490630152236) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 124805575901204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496542763149099064) (lf 1153035864956862502) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 50031738707979) (lf 927843786745823290) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 8486340039101441851438) (lf 8389107765) (lf 8389107765)) (node (lf 1153043564894748832) (lf 846777891659677752) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3195149) (lf 1153043563551637572) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 139646903238742) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9150620987438333214772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 1153003977508569102) (lf 811051) (lf 811051)) (lf 3473729))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1135009371282964538) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439694991) (lf 1144040757645852758) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 6936768493214165762080) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 139646903238700) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 1144016568389681196) (lf 12013854871) (lf 12013854871)) (node (lf 51133398212635) (lf 1022425977131155478) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089211) (lf 1153035865627951152) (lf 2089211) (lf 2089211))) (node (node (lf 120409073901723) (lf 1144016568994218042) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911243935) (lf 981880382318886958) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132933) (lf 140750105632828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 1044957166320730204) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 1117018059967332359) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 9150512904345811009594) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 1153024868229808142) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1144050653720461432) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 9372062984415078187066) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 140749299908628) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 113260301967438) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 136350046027862) (lf 11879702697) (lf 11879702697)) (node (lf 1712335) (lf 9372063008604333998182) (lf 1712335) (lf 1712335)) (node (lf 2040053) (lf 8560181050895361425440) (lf 2040053) (lf 2040053))) (node (node (lf 1243022086067363844) (lf 1144009971790233646) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711622825) (lf 1026940568519524396) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 1022431475360464928) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 8191210156016643063868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606352326807) (lf 1144026464598868044) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441185969645944864) (lf 7600896326860307644468) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870067985174806694) (lf 999876089398591500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 3154468899) (lf 138549069316140) (lf 3154468899) (lf 3154468899)) (node (lf 114912724082829) (lf 9150621000632472748108) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709713) (lf 7674674279463350894614) (lf 15906709713) (lf 15906709713))) (node (node (lf 87420906365067) (lf 139648581017726) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824099) (lf 1144052854421438588) (lf 12550824099) (lf 12550824099)) (node (lf 14564352197) (lf 1022401787338113038) (lf 14564352197) (lf 14564352197)) (node (lf 16712130791) (lf 1153024869706203172) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 1116991671687872519) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 810743596210094126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967054497) (lf 1022425978204897318) (lf 14967054497) (lf 14967054497)) (node (lf 3416479) (lf 8560181067388035842110) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 119855693643862) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369543875) (lf 9298086853637220974644) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 1153035863212032012) (lf 136904835899593) (lf 136904835899593)) (lf 3473717))) (node (node (node (lf 335889) (lf 3424633) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 98966650404916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 43435743043599) (lf 9298185947122674466894) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 140747555438614) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 125351036813317) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319140) (lf 1026919677798285356) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 103360737280020) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 6936804530807277813808) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1270064576834265098) (lf 981886982274367546) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 139100906021045) (lf 918829987267182638) (lf 139100906021045) (lf 139100906021045)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 1035947769988956250) (lf 55528357437477) (lf 55528357437477)) (node (lf 927851487757353094) (lf 9372062981116543303732) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941731) (lf 7674566188674247294990) (lf 1941731) (lf 1941731)) (lf 3178821))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 981896879556739148) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 8486529214475047567450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 1153018272367902752) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 837765197262700590) (lf 14027202705) (lf 14027202705)) (node (lf 855785096216887446) (lf 1026932871938015276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584816600607743361050) (lf 1022407285701640218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68727329235005) (lf 1153043562209460272) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805797005) (lf 112159246434380) (lf 10805797005) (lf 10805797005)) (node (lf 17114325167) (lf 1135002771931185198) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 999907975571947590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162395)) (node (node (lf 10847144907794660253702) (lf 1135032459483644004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399367) (lf 1035930175722405946) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1153029266276384782) (lf 7315693613) (lf 7315693613)) (lf 3342673))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1117019160351539302) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 9150566947541339553850) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 936826793993306126) (lf 2072813) (lf 2072813))) (node (node (lf 1006739467) (lf 126452897726469) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1144026466142371916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9298194960918998990938) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8191183119025716002848) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 981880385204600878) (lf 5570207763) (lf 5570207763)) (node (lf 1107989973884518550) (lf 113255469662252) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126021967331868874) (lf 1022425977399590938) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050138345532) (lf 1153024871048380472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10738679948) (lf 1035940073407561804) (lf 10738679948) (lf 10738679948)) (node (lf 4228358193) (lf 9298140893534214635566) (lf 4228358193) (lf 4228358193)) (node (lf 57731273252903) (lf 1022435876628267088) (lf 57731273252903) (lf 57731273252903)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 9150512914241415659596) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 140750239547412) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 119857371365383) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187603) (lf 1117012564959494234) (lf 3557187603) (lf 3557187603)) (node (lf 14027432081) (lf 1022399588180606988) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 999887084515459104) (lf 2007269) (lf 2007269))) (node (node (lf 10671562903) (lf 927840488210939956) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399003) (lf 1117018059967332396) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587355) (lf 140752723378208) (lf 17114587355) (lf 17114587355)) (node (lf 9408965512754617893054) (lf 1153030368875036732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 1026933973664432206) (lf 122606218076311) (lf 122606218076311)) (node (lf 13356277955) (lf 7600977391653600460852) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 7674584201973245181964) (lf 66527500738633) (lf 66527500738633)) (lf 3440941))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 927837191353778222) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697860) (lf 9372081008709192351820) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248886993) (lf 855766398747000854) (lf 17248886993) (lf 17248886993))) (node (node (lf 96217938911371) (lf 98965106622508) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286613) (lf 95663283355692) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154915823812) (lf 1022425976594284558) (lf 134154915823812) (lf 134154915823812)) (node (lf 2039929) (lf 1153043561404153892) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1135006071204577332) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9297969756748374245422) (lf 4094124085) (lf 4094124085)) (node (lf 14564335777) (lf 846773493613166640) (lf 14564335777) (lf 14564335777)) (node (lf 3178761) (lf 140750239793214) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 126452897726550) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 8412697181293080428596) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 999877188910219278) (lf 893027) (lf 893027)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 918836589168787514) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 1026940568519524438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 1153025968546758682) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 126452763508780) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 927843783054671916) (lf 12819308711) (lf 12819308711)) (node (lf 2040025) (lf 127558583386132) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812229816) (lf 8191201142220318539824) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 927837186521940014) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 1022425979681292348) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 1153049061244076102) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 1135026961925505114) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 8486421110491804434490) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 1153012773601722382) (lf 2056431) (lf 2056431)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1153040261392826382) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 95668115193863) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 1035941174596911182) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 9372081016405773746266) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121131109) (lf 8191201133424225517600) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 1035923580867362862) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1135020364117164076) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 1022408385615937568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 7969930289725995352120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12617777292) (lf 1135019264605519877) (lf 12617777292) (lf 12617777292)) (node (lf 4228259873) (lf 9371972905825460846638) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288199) (lf 140752387334238) (lf 135805324288199) (lf 135805324288199)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 112160789856300) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 1035940071327055948) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 999913472794427412) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 126454441500774) (lf 13758505101) (lf 13758505101)) (node (lf 1482931) (lf 1135032461027147876) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 1022418279878557708) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1153012775078117412) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1144040757645852716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587295) (lf 1022420480512458788) (lf 17114587295) (lf 17114587295)) (node (lf 17249050873) (lf 8191327249606954909756) (lf 17249050873) (lf 17249050873))) (node (node (lf 122606218043535) (lf 1035941173053407310) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 9298077846437966217268) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 1153018271025725452) (lf 15638257893) (lf 15638257893)) (lf 3408175))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1035923582410866734) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1135020364117229646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153052362330144976) (lf 8560181045397803286550) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7600770206283894702214) (lf 112159246352428) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 1116988373152940076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 124804636262420) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 1153024869840420902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 972878685320454294) (lf 1144013270459334708) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 68723570860085) (lf 837765193974366254) (lf 68723570860085) (lf 68723570860085)) (node (lf 122060287901856) (lf 140749300326448) (lf 122060287901856) (lf 122060287901856)) (node (lf 3293449) (lf 1153035866970128452) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 138547391594582) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 9150611980239078457396) (lf 56630151012419) (lf 56630151012419)) (node (lf 909411) (lf 6789077437138304417806) (lf 909411) (lf 909411)) (lf 3350935))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 1026922980225876026) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945487) (lf 1144039658134208598) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 1153043560733065242) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 138546786959365) (lf 11879456911) (lf 11879456911)) (node (lf 16577405095) (lf 1035930175722176556) (lf 16577405095) (lf 16577405095)) (node (lf 52233044189259) (lf 1022407285433204758) (lf 52233044189259) (lf 52233044189259)) (node (lf 1007707) (lf 882802290162434096) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 1135009369739460666) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 9150512897748741242926) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 124807186972732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 1153043564356943952) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 1035953267547095140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 927843783591706682) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 7969822180245194080270) (lf 1859755) (lf 1859755)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 1144040758250029158) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 9298194943326812946490) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 891800691847462932) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 102265185689658) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 119857371365462) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 9372063007504822370404) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 1153025968949411872) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243006692703223812) (lf 1135002772535476270) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416622761) (lf 136347495612460) (lf 12416622761) (lf 12416622761)) (node (lf 191323345494092) (lf 1022420480244023328) (lf 191323345494092) (lf 191323345494092)) (node (lf 14093884496544902529118) (lf 1153043562746331192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606352326811) (lf 1144026463994478597) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825606689) (lf 9372062977818008420398) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 5903597691702104670220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162407))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 125354929586220) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 9298140910026889052236) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248936145) (lf 7674566193072293806102) (lf 17248936145) (lf 17248936145))) (node (node (lf 9961448974183116652550) (lf 138549069316103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1532083) (lf 1144040759793533030) (lf 1532083) (lf 1532083)) (node (lf 1728659) (lf 1022431474018287628) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 1153018272636338212) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1035926877187244037) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648939) (lf 6862999539014284247086) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144036915530023070) (lf 1044959919126413348) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162371) (lf 1153043563014766652) (lf 3162371) (lf 3162371))) (node (node (lf 8191075032088930599054) (lf 1135020364855738446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953832472922519257092) (lf 8412643138097551884340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016101) (lf 1153029266142167052) (lf 16712016101) (lf 16712016101)) (lf 3277107))) (node (node (node (lf 335879) (lf 3252619) (lf 335879) (lf 335879)) (node (lf 33538393350157) (lf 837768497341087796) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 9150566958536455831630) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153052362061512880) (lf 1153035863883120662) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1140973581) (lf 9060401196) (lf 1140973581) (lf 1140973581)) (node (lf 846777897163571364) (lf 918833285130780716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103367511432038939215151126) (lf 124805710135316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 999890383050342438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1270046982567772170) (lf 927843786880041018) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8389107757) (lf 9150422825756193669166) (lf 8389107757) (lf 8389107757)) (node (lf 140751985574048) (lf 1022420481854636088) (lf 140751985574048) (lf 140751985574048)) (node (lf 3244301) (lf 936857580318883910) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 139647037456470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 9298194940028278063156) (lf 127007083520195) (lf 127007083520195)) (node (lf 614443) (lf 6789095451536813932558) (lf 614443) (lf 614443)) (lf 3522881))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1144016570537721914) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439662223) (lf 1135043453861691478) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 7010555469509138186272) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 139647037456428) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 927853678659469356) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961290) (lf 1022431474689376278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056411) (lf 1153040263674527792) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 927853682350473292) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 1026916379263680558) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 140754334220348) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 140752387293276) (lf 3211543) (lf 3211543))) (node (node (lf 10846892702916925472774) (lf 1117018060974129252) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 9298086856935755857978) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7674701296663068655630) (lf 1941613) (lf 1941613)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 1144050653250650119) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 9372080998813587701818) (lf 13893198019) (lf 13893198019)) (node (lf 1958119) (lf 140749836845076) (lf 1958119) (lf 1958119))) (node (node (lf 13624369291) (lf 10604290134) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 138549069316182) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 9372081023002843512934) (lf 14027448465) (lf 14027448465)) (node (lf 16712114357) (lf 1153030366995988512) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 1144009971924451374) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1117012562409111596) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 1022435873407041568) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 1153025970828460092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606352326799) (lf 113258623844430) (lf 122606352326799) (lf 122606352326799)) (node (lf 1441185969377509408) (lf 8043618184630142189620) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1908841) (lf 1153003977374351372) (lf 1908841) (lf 1908841)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 139648580960300) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 9298194953222417596492) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709681) (lf 7305757412386998288406) (lf 15906709681) (lf 15906709681))) (node (node (lf 96216999387275) (lf 139648580960263) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824083) (lf 810743593928343596) (lf 12550824083) (lf 12550824083)) (node (lf 16443449541) (lf 1022405085873045518) (lf 16443449541) (lf 16443449541)) (node (lf 2040055) (lf 7674728330355460833316) (lf 2040055) (lf 2040055))) (node (node (lf 5972959257) (lf 1116991672695062580) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 8043591159733843034158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248805073) (lf 1022431475763118118) (lf 17248805073) (lf 17248805073)) (node (lf 3482023) (lf 1153030369009254462) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 119855827861590) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758963909) (lf 9371873829932193398836) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 1153040261258608652) (lf 16712016073) (lf 16712016073)) (lf 3227961))) (node (node (node (lf 598033) (lf 3449251) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 981883685417205812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 9298194954321929224270) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 1153018271965249562) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 125353251864620) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675319574692) (lf 1116991671687872556) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882073) (lf 124807186710548) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 7010591507102250238000) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10671579283) (lf 981886982408585274) (lf 10671579283) (lf 10671579283)) (node (lf 16980091067) (lf 8043699246124900122670) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 140752723574840) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 1153040265150922822) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 1035947770123173978) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 8191075022739054264334) (lf 2056429) (lf 2056429)) (lf 3195205))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 1026932875830526028) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 9150612001129799385178) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 6936804522011184791584) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 918829990421299246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287270054) (lf 1035940071326973996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 1022408385213284378) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68726792364093) (lf 1153049059767681072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684894363) (lf 981896877879017548) (lf 12684894363) (lf 12684894363)) (node (lf 17114325151) (lf 1144009971320143918) (lf 17114325151) (lf 17114325151)) (node (lf 8707908163813707907236) (lf 1022439174492110918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195163)) (node (node (lf 10847144907794593103878) (lf 1144039658604183652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 1116994970223034426) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 891790797719519246) (lf 8389501005) (lf 8389501005)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1117019160485757030) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 9298140900131284402234) (lf 14564335817) (lf 14564335817)) (node (lf 1941709) (lf 8191291195521168441358) (lf 1941709) (lf 1941709))) (node (node (lf 1812045835) (lf 138547525812229) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 113260301566030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513254010252525640) (lf 9371981937213971415130) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056518695862450) (lf 1153022670414479392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1026916381478387758) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 981897974504865836) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 1022431474957811738) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 8191210153817619808312) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12617777306) (lf 1035940073541779532) (lf 12617777306) (lf 12617777306)) (node (lf 4228358177) (lf 9371927869829187059758) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798918) (lf 1022439175163199568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 95668115193900) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 9298086866831360507980) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 999907975236206612) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270329483268) (lf 119857371734106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959840803) (lf 1135026963469008986) (lf 3959840803) (lf 3959840803)) (node (lf 1712329) (lf 1022401787203895308) (lf 1712329) (lf 1712329)) (node (lf 16443547829) (lf 140748226527264) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 927840488345157684) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115739) (lf 1135032458745249836) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070879) (lf 1022408385884373028) (lf 14967070879) (lf 14967070879)) (node (lf 17249067261) (lf 936852082760745020) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606218076303) (lf 1026933973798649934) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 918833285802065972) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 738667310877016076) (lf 66527500738601) (lf 66527500738601)) (lf 3457325))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 95668115521582) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 1026933971449725006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248886961) (lf 1153025968278323222) (lf 17248886961) (lf 17248886961))) (node (node (lf 113810124955787) (lf 102263507337260) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 981880382318559276) (lf 31339638464533) (lf 31339638464533)) (node (lf 16376283332) (lf 1022431474152505358) (lf 16376283332) (lf 16376283332)) (node (lf 66528440295481) (lf 1153049058962374692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416458905) (lf 1144013269854748677) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 17248755873) (lf 1022425978875985968) (lf 17248755873) (lf 17248755873)) (node (lf 3211529) (lf 1153043563148984382) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 136348368306262) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9150566944242804670516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007725) (lf 1044913185855012878) (lf 1007725) (lf 1007725)) (lf 3473723))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 927843788423544890) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 1117012562409111638) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 8560181047596826542106) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 126452897726508) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 102260353220652) (lf 12819308695) (lf 12819308695)) (node (lf 1777817) (lf 17181728788) (lf 1777817) (lf 1777817)) (node (lf 9187586568371679461560) (lf 1153024870511509552) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698111123) (lf 1116994971095728186) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 8043708253324154880046) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 936852083230507068) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 8191327260602071187536) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 1144034161046044762) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 9150503897146556252218) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 7674638246268285353998) (lf 1958091) (lf 1958091)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 9298185936127558189114) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 999877188910809102) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 95668115922990) (lf 10403029131) (lf 10403029131)) (node (lf 3288719405) (lf 1117005967889727566) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010252492816) (lf 9298194966416557129828) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121131061) (lf 1153024869437767712) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1116988374025961518) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 1144027563506122796) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605901) (lf 1022413883174158368) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 1153035866164822072) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357615255) (lf 1135019265209892940) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094107697) (lf 9298194936729743179822) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 140754334498910) (lf 128108608413863) (lf 128108608413863)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 113260301500460) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 1117004865827684428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 17180622868) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 136350046150776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 1144039660281905252) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 846753702403866636) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 6789194542823244169252) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1135043453861691436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245034143) (lf 1022425978070679588) (lf 122610245034143) (lf 122610245034143)) (node (lf 17249050873) (lf 1153040264479834172) (lf 17249050873) (lf 17249050873))) (node (node (lf 122608365592727) (lf 1117005966212005966) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161633475) (lf 9371864822732938641460) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 1153022669072302092) (lf 16712016103) (lf 16712016103)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1116988375703683118) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027648652) (lf 1144027563506188366) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153052362330144944) (lf 1153030366324899862) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7600842263877932630150) (lf 113258623778860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 1135002771930857516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 124804904730644) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 8191246172719034187814) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 918836587491065914) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 8043618181331607306286) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752388292768) (lf 140752723509296) (lf 140752388292768) (lf 140752388292768)) (node (lf 3326217) (lf 1153040265016705092) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 138546787303431) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 9298185932829023305780) (lf 56630687883331) (lf 56630687883331)) (node (lf 909387) (lf 7969669057857863204878) (lf 909387) (lf 909387)) (lf 3375425))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1035930179480633402) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 1117019159478976598) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 1153012774809681952) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 138547391594540) (lf 14026940559) (lf 14026940559)) (node (lf 16577405079) (lf 1116994970222805036) (lf 16577405079) (lf 16577405079)) (node (lf 52233044189211) (lf 846759199962005526) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007675) (lf 1153029268558086192) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776339) (lf 1144016568860000314) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 9298086850338686091310) (lf 12819325087) (lf 12819325087)) (node (lf 107598678058756990325784612) (lf 138001326506044) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293461) (lf 1153049061915164752) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682161262724) (lf 1035953267681312868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286981) (lf 8043708259921224646714) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 828740402936217614) (lf 2056395) (lf 2056395)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1135043454465704056) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 9371981919621785370682) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 936836688792256532) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 112160790339660) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 125354929586262) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 9372081021903331885156) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980582645) (lf 1153029267484344352) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836929063844724740) (lf 1135002771930857479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 138546787303468) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022421579755667488) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 1153049060304551992) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357582479) (lf 1144026464464650316) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969646010416) (lf 9372080992216517935150) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 7674485122781442850828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211559))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 126454441230380) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 9371927886321861476428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040730801) (lf 1153018271696814102) (lf 16040730801) (lf 16040730801))) (node (node (lf 9961593089371192508422) (lf 138549069406332) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466531) (lf 1135043456143425656) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 124804099375118) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 828752497564123172) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 7527082325669036064814) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967054545) (lf 1022413883576811558) (lf 14967054545) (lf 14967054545)) (node (lf 3195139) (lf 1153049060572987452) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 1144027563976278094) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 8486430114392524308532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 8191246158425383026700) (lf 15638241481) (lf 15638241481)) (lf 3375413))) (node (node (node (lf 204805) (lf 3375481) (lf 204805) (lf 204805)) (node (lf 33538124849165) (lf 918833290633904180) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 9298140911126400680014) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153051262549885104) (lf 1153040261929697302) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 2214731791) (lf 119855693643820) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 927840484519739436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 124806381305876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238713) (lf 140748629180454) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1270064574753816586) (lf 102263507566650) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1022425979412856888) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 9371981916323250487348) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133264657432618) (lf 6493974567954688507918) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 927853684028194892) (lf 105015240155307) (lf 105015240155307)) (node (lf 131406606491791) (lf 1144050653250650198) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 7674638256163890004000) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 810743599364210734) (lf 11879587985) (lf 11879587985)) (node (lf 16577454231) (lf 112155958018092) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961242) (lf 1044959918186889238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056379) (lf 999895880608481328) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868939) (lf 927853682484691020) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866527) (lf 1035923578652639278) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 1022431477373730878) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 140753058463836) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1135032458745249797) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 9371873833230728282170) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 855762000700489742) (lf 8389501029) (lf 8389501029)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 1144050653854679160) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 927853679196356684) (lf 14698537163) (lf 14698537163)) (node (lf 2089199) (lf 882808885621522452) (lf 2089199) (lf 2089199))) (node (node (lf 7453250302387237781643) (lf 10604306518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 139648580960342) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448465) (lf 9372081032898448162936) (lf 14027448465) (lf 14027448465)) (node (lf 16980549861) (lf 8191291205416773091360) (lf 16980549861) (lf 16980549861))) (node (node (lf 1252013892092182534) (lf 837768495663366196) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 136901614280857) (lf 1135026961187029036) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418639) (lf 124805307924512) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310257855) (lf 1153029269363392572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122608365609119) (lf 113258758062158) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441184869865881632) (lf 9150422829054728552500) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500755045) (lf 7674566187574735667212) (lf 66527500755045) (lf 66527500755045)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 810743601041932334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 9371981929517390020684) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 7969840199041750106134) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938927759) (lf 139648581034110) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 837765192095219756) (lf 1482805) (lf 1482805)) (node (lf 134154915823812) (lf 1022407284896333838) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114783975) (lf 8191237164420267802660) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 1135006070465789957) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 8412526041208705155118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14966988961) (lf 1044959919260631078) (lf 14966988961) (lf 14966988961)) (node (lf 3514795) (lf 1153035866567475262) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 125353251864662) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 1116991671688151092) (lf 15369576645) (lf 15369576645)) (node (lf 16712016041) (lf 140746884349964) (lf 16712016041) (lf 16712016041)) (lf 3309881))) (node (node (node (lf 335897) (lf 3473785) (lf 335897) (lf 335897)) (node (lf 90673421184014633310388236) (lf 1116991674238566452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 9298276019115222040654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 1153022670011826202) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 125351036813319) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675520925860) (lf 1135006070465789996) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1549287205854838808) (lf 124807857881108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136904835801273) (lf 8191183127821809025072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579275) (lf 1026922978548154426) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 9150503890549486485550) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 855787289937690684) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 999907975236386886) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 1117012563281772634) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 7600977394952135344186) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1153009475066789902) (lf 1941707) (lf 1941707)) (lf 3227973))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 1035940075085283404) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 9298185953719744233562) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 927837189676056622) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 1117004865827602476) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245066955) (lf 1022418280818081818) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020088513050675347548) (lf 7010609525898806263864) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684845197) (lf 981896878013235276) (lf 12684845197) (lf 12684845197)) (node (lf 140200551768223) (lf 8412697177994545545262) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083)) (node (node (lf 11745435815) (lf 1144039658134208519) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1135009369000951866) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 8191246159524894654478) (lf 8389500973) (lf 8389500973)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p30071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b427e814f0682415411a834315ba0a3c8028f9504e60e6c109813b01660704189878510aa1ef2279c61920cd0dde7a385e920e613cc5ed837714bd13ce8398fc1178e412c7a3860f0bd21bb437b902910ee1cec41f8fc1178e412c3d88f7520e639b4279906317b236347a3860f0dda2b742ff85d7046e188c5a14f479e8e0db47a382430dee400452f4f47a1322f6c5a190190f62412c1b48f468f7f20943df509b895a135284cc7b10dee1b0439050978b1e170284ac7430f45424e303864ca12319ec19c506386ba418a847c8410bad423630f8720a0c71ec4831508b896214127e0c16d1f81422637486b50e3140b637b868505760af4816850ca10f1bdc283868506811ec63d88bc702da1ec47e08bc690cf1cec4334fc18dee3f02835c4a30895405e37684110bfa405a3d8c73115ba1ec45d5860108221bb48258bd90a1e41ac1a1870510ca1d0c408906da0da13d2835d04b06aa3cc23d8c6ed0f62053c3958bdb15ba4214303906aa10b412c37b855f0ac217b43418bcd17a60cfc2fd86b30c220d0c1ae871517b221cc34890838e862194380506b95ba1cc45ec85ff0e562f6c84086ed127a24e41aa84a320ce21cc3a1886520f61c04146906b0d222d0c5e686230782194422785b90b6e02b404184e7038a1532840c6f70c1e185c30c8bb91686105483fc2430be541ee2ff87a310ca1c043448691179a0f0422785810142075c13247b18f6239863958bda8f63398438987b09cc339841a1904b0e622f642878bab0946181c56e85ff177e1ad4256907b0e2a183c30b861917722d0c52f841520fb032423f507b8dda21cc43b87430e762194409870109fa1a442068bcd20f30f04222507782c24152730ce6120eb1cc45ec4e61a0962b741aa8e6120e7058452f50718cea1a14261506f89fa41b62568bbea0d70a3c56e506990ea20423d8d04b0e622f6482d86ed17b64094408874310ca419c2e187b0a04b1bb427c84f70b9e4092833d04b20361c5238dc6eb0e3541961ae90638dee1a84386506186da2d0a82fc6170e35417643388690fa1416e374887310ee1d0c39d8865102613e427b85c90cba1bfa82cc24902e2409a82bc161204f0dbc37b902686ef1bdc1bb9026a0ab1bdc15a836f0675413e25984b50059412e8258249048e17c428b86f7127a24e48278bc702da3e02827d04f17b6414e28d8bbea0a308c414f504fa09617a437b83710a2e3dea3d8c7b10e09412e8258a5ea09b05b45e3504b8dee406480050498842107401650478dd61bfc822d01120871bac35986110e2d162e2ac858aa0830dd4391503f86f61c8a81ec5610aca082a81dcf9d0e2940e63a1883d0bad205e2eb886510ea20f239fc73f102d40de2738082a06b17f428790338a3a1bac81986ff10ca1d0c40888731f7d40ce28e84130c2e1bac32c865d0e2a0ebc27a503190d2204a817c425205905d604e8175205b108c0164fcb8836105c01643af9f96204a088c09d075e0444016502b857a00b241ac83510f140a638d8363204f0ad41a050258cc61c52811c5630aca00b280ec60d0c162f6480e8bcca0431ad428f8714a03f21b43f4c8490fd140763488700a0371ad45df501986de297a80bc8770e76204c439874310ca143c37f865d09e940563758716a02705b45d5850f178d3ffe15a86f706de090c7ff50119ff621ca3d8c35515b91d063a087b0a01f18bc5dc50058dd6401241ac85d1069403611e82709f373e6c2eb500b87a2162a804c8371092200a802c23706d24012803c5d7102a212442050058e3a21ec39e87af051e09c238ac6eb0e29400e3508708a0030ad47ffc16106813ff64088ffb90ea21927fcc8490f5d3fde3d7884910f53fd6423874a9fe70ae4343810f05fd0f761d283dc85bf00ec11081cd03d90b5616a867505bd3fc63b4815b90c61e0a0acc15b000e05627f7c2af06713fb615682fe9eff1b0c7bf4feb839a07aa7f4c6a905b13f9e02783ab082a0f6a237c46f07560f6a7becf7d1fca0f841ef8469074a11127f2c3f907f611127bec46f1ef93f8e02682250105140e28185f29fc310642f94fdf809e0ffc0414fdd82fa0b727edc18105b91e36431878c9fb3070c296854e9faf10240414fd590ca1d0c3e0884b0656174c3354fd38b8a172c335832b109e21743e24fd189623ee637a85231f713f3e31784829f9b21d43e04fcb8e7621da7c0cf810a193e9e2ab86950bf63e9a7e4c2af05b93f1e2af85789f8b075c146825c9f870a341304fc18962141a7dfc6eb0c2e104c38a866309e91f563a087d49f7b100c3704fbb8e0a172c1954fb9883e14127dbc55f078216027dac6930bfe0d5c3804fb38dee3ec615a83389f571bac7d847c38dd63eac3a188651f4a1f0c39d88771f631c6438d86590b861c027d2c32d0cbe3e927d7c8771f5b21a43e14fab8dd61f04439832d0cca1c627d4c2a306553e9e0ee85709f4b0cbc2e587009f471bac40888130e861cec43288770dfe170c38a4fa18b3a1b327cfc6eb0c3208dc38b8f9d8bae21dc7cdc869107d3e6634585fd0e013e5e347830b0d9d3e56147861906d20e5c38b8f938f9e3e4643a88729f1f17fc1aa87049f1b1a843884f8b86da0ce27c4c73f10f93e1e2858685067d3e16258850a9f07142c7c0c4b7097200b27bfc5610c5208242cd4f7d87560f8a7bdc6c10e49) (ReplayFast.packedGroup 6 0x126c32950d78b5e18743274ffb86e242e227bc4ad0a3613da7d8c7011ff63ec23f7c8490fdd43561b4836711f1434e28d8714a107420c3e050d190e21f541cb50458dd2411438050cf82f20612862c1dd2189433634284c6a19700ec864c2af06b20b72863c941217f1a7485f50c58d2a155c2fd828f046e0d442b6825d105a21743d250b3851e42ca861c5e90ca5430634284c4a17f00ec15690be8f5721d43d550bf86320b6a85ec20f1a7d42ee13c827f06811d4e0328753014d42e630f87229e2f18742cb4eb99e2e3ae42b48f0aa16f3f343e750b58c42126c32650b3846e09c2858c4b1098d42b62af90aca15f0ad417e50ad8d3216d42bc50ab80de01cc14f482f909220ba2a9c52b0aa542a630885868e9321543a480648f131fec0e087cd0f1140ae247902b00c9429e34885f70aae0b6c16c81d7068615b438090a5905a2174435475b8eb621843c081c09017215440584e0a147050c04150a184f6082a3b9c8610ee5364e0a38d92909b21a4426866aa13f115c267899e8e971d2c03250678382419c3bb509d90121da643187688ea7414c3a3415b82b61d4a84cc4a9010541861b39060a123012c0268304a10b1a54427c85d109e19aa83dc78120df21843ad506d9016419e42a8784a017419c8058c68a0cf146c28f8c56a0131adc26990090b0d41861b28b968feb1fd4829c8630ea541360d78300a09705246c9c0f70105360e1a7834d118535066c98d410b0a360a823c0f9010519be33e866f09851d2e3a58115108e1db27fac4e1101b01947fa880ca0830194248902b8e9221543fb502580920a2a3c7c8550f1d40764fe8a010105406e0778082a0273e4c1cb500f8296020a805c51d1899400e11c834f065d400631182889f5704c409f84d49f1b1bc47c6473b865e1cec27e483d875a0f6a264c30505fa042c0a181288983130433984c890230eb41d284be8f970af415d8fca8f7b1bcc31690408e771f2c3eb88188a631bcc35f86250e450dde378900281671ef42988b9f016641945ec40b39f562f1c3768531173e02cc5ed837720020d0c303873b1756219441e841110ea20447d58bc70dda14c45cf904b20d940062988b9f01662f6c3de85e10bba17641b890910e45200642e88008a6314c43028bd89f0f209c3f84f85829608bc5e9c0fb010521ce3eb87ca907b143c2928bc68a6314c456e4837909220da39dc5f50bbe1774303860317562f3434887070a1e2f1c25885250a0914c652f853110ea21941a786ef0bea1cec80e8bab0a1e2f1c2938bd28a63297c41e8bc70a622f6c4398f870a5e3e145df902117713e1e41e8bd3178d14c62988a5e90830a3c139483d94be20f45ed87438a5a1d0a41ec2390dde1784420836306d62d0c41e8617200203245dc483d907a0d8c7c3860717553e1e2fa85e10bb2104481a85d7177215640648f86908308e41a787c10dde0cac332887320a61c623dec5f50bc2177c2ec87bd17b61bac0598b9f1f562f1c31f86070c8218143018bab15ba2f645e684110472143c81a85570e762ee44368865109221d442088730bae18645a1901b14be032423f82890a2e0d8c38c4fb190e61f0438bc6eb0e2e19941954f858c2e3e145dc4fab8962177c2ee906f0a093e2e7e688648a6314c43a14bd38bbe17740b185088e8717742ec87428f7b17742ec8a5f0a5a1d0e1be8f7a8e771bbc2fa8705069e2b7219ec559201502ce0598bb90c2e0cf4409873b10ee419a059c33d10261cec43b88110e8621947d88bd901662d0c121904b0dee419c3de8fab06860ad47c547bd86c6297c0649000867b3ec45ec86eb06ee412c3de8bab067a419c2e7861717722f4c807906d178d403e19e90670c2e2ee41bb8f858a5e297a5e9c50f0a462f1a19ec7bd17562f4c19e85df1f622f6482586f7202e3e145e34bd39f622f64825814f17a640927dfc6b30c221c525e9cfb117b2404c3dec6070679183e07680cc867b3ec45ec80b31686090c37b833d20c24134307855f0ac21a0c5e68bd306821a442fb8363208d183e375833d0686418482687bd178e412c37b80b31686090c80784f50cc619747d88bd9127a24e438188650e8621cc7df90670e322ee430783630be60d0420e8421057640aa3decfb117b202cc5a182430dd61bdc83d906710e61d0c43287bca10317ac340850aa0f7183c30b85f3083e2ee2826d04d178e41ce1bb906f8a4e297a831c3d10b0d41361a18fb117b202cc5a182430dd61bdc49e89390a1e2eac56e85ff210a420483388730e86219438086890d222f341e085810af208b40f48023057607341a083730c46128c2f9907b089e105414680ad019a0a1a812d04d20b6409219ec33d20c3053c0598b4304861bac82586f7127a24e40b2816d02d22f1c811900f20dd40be33a82bb097e40a61dc802ca01f1034209900f0be53ec61ae80b31686090c37b8fb10166418219ec0b31686090c37b836d067940661178320a003183c3088f87851608245e94f83892a11f2059c0b314bd3d1e1aa8e6d851e0e6a6c6c415088920fe20280828f7b1c142fe8bab0f6310647c247af8dee13cc19f8f8705760af4817477b90c21dea39ecff500c913ce37b85f1048e09247c140b389e621ec39e87af10ee1cec40988730e861f3c1b782b506d21864375837720961bdc295852717722f1c5df84130d6a)) (q (ReplayFast.packedGroup 6 0xb2a8a9c62d06ea1c928a8c35922a11d06148839c8baf1d042eb47078d2617fc38351058bfa4412383c3570e0d4546157833aa0b7416c38c4f8f8c363e3a8a7c74f10c901ee03d83c2a29b173438a514b8d52130a8a4c4c309821a941e15147877212fa8a2c2af05b1450e3b487448f5f05b43d7514184720a8c198513f868e08e4197513d8c5e17ca89dc73f10fa1c6289cc6ad0d163e8a89bc5f70d221bfa89ac2472267092482751318832422a897c6bf0c4a1c82896c87710ce40462ff83550e013e8e7d184f50b92173c37f90110e2944ae2e18714a2533e4427a85cf0e29449e1e284d2a1fb106430583c121fa14dc22251258b3a13643655123a0221c02890c0ef0511447e1d283daa0530ac481484c6a23b02b4041511b838e155288ccea11d3a115c6ef5117821604a288ad03109e9444e1da87e500c91ff6346856a8b771ff442b45798b7615e2888c095019513a634d84e90dc9443e4338858a21b1a342cf86cca2170d6419f51098e8e1e740fa510784860ce270bce171df544167fe8706a207087c1098588a1fb12c41e084bea1771a7416c50a98d4a3f1a853c493082a41e63059078a1430254066508f8926105423c50638832141281fc5fd0dfd3ea63058fa8a05f18241bb50098d1640162fe850f20063ff437f5003895a143c7fdc41109e93f4e31585290e413eee20984f49f531a941e08fc68fdb1fb47d2c80109a53e5607680d09f1f08dc412447b8bce11ea7c0c3a507bd3df62cf86ca9b270af4817475380621d4a43ac6e9214d1cee377873a90d31ba47dd409980920262431c5592011132684884c890c31bd47c045c78b8e3f4a42ec6e91f49216e3758f948af3157c2bc48558d6e418a429c619200921460278f7c8b1315642c4484b8de63fea424c6f3207d211e37b90ba908b1bbc7d448438ab242a241dc04d214120c61178d9289ef1bac27b482d8dde400a415c6e91f1d0cbe377832e8ad7155c2b545878ab2161a0f0c03503c1078e01a81e283bf00d40ef43b5806e0ed21dbc037076d028e01880a2814b00c405240a78062029a090c0430241048e0218122823f010c08f41178066045a05ac041016902e602080b8816f010405b41f7808a07da0fcc04503f107d602281f483fb01140fe411b8066046a0fdc04503f504660198118822b00cc08a43d3808e0f4a38cc6eb0e31209e434882a8e9f21d43a747fd90ea20c23fcc8750ff908fe423823e801f211c00747e1908e1f823cdc8470f351e4642387908eaf211c3ab4761908e1d823efc8470ff11f5e42a87de8f3321543cc477790aa1dda3b5c8550ed51ea63eb87a8900b209c40248259092423a1d1c85d0745208e42e885a8f7321743dc482190ba20b23e6c7cd10411f963e687e4903b1f3441d480f8f9a203a3fdc7cd0ff51f9e3e687e68f6720943d9479d904a1e723c9c8250f251cde43187368fbb218c40e47d990c61f723bec8630ef91cd643087348f6b2184411479590c21e52335c8530cd51e86428866a8e9f212c33545d7908a175a3a6c8430bad0e8e3ec83a285571ed4155423f8f4208fa032c74f00c91d1e3a680648e8b1d1c03247398e8a0192007c739001d1cde39b800e902721dc434881309f9417e375905e86571bbc195432d8dde0cb2198c6ef06611bfe37486fe8e0f1ba438347058dd21c127ccc6e91f311c76375871c89f31bb427c44fd8dda13f227ac6ed09e913ee37684fa8adb155c2b6456f8aae15ba2b8c5570ae143c602490fca1731bcc85c460f8092183a78bc5611e2d43be24a90f0a1c3181c87750ad8c0e438241ec04f10794236379908c87bb013c1ee50218c2e40827f7c6f71fdd11be027846e9fd708847f5420b809a082a1efc04f07bd0f8e02783e287b7013c1ed43e1809e0f82391c6f30e451c8637987208e4b1bcc3924f7b8de63dea0f5c03b03d5142637a85088a0f1bd428343418dee0d02286c6f50a19141637a85048a171bd4285508b8dea422a386c6f10e1907562b281d48763158c1d840cf8092033a2cdc5610b3504a6025812881a3012406840cb8092032a066c049019902be01c80ae8af7157c2bd457f8abe15fa2ccc5610b31165e2b085968b2b15842ca41e9807607a20f8c03b03e107b601d81ec83df00ec0f743c3807a0f0a19cc6f706710cee37b833a867f1bdc19f4fb58dd23ed22bec55f0af916062af85808e231bc4388470f8de21c3a385c6f10e151c2637887089f7b1ba47de47b18dea1ec2840c603215940f637a90809b57013481e425184aa09446d547358e6a003a04cc0cb012e02642f9510187be158c1d68686a09b413417e50ff9d1e3c141ca8ee69f1306340c3808f015d162630885888fe31bac30b84610e3a3e243f850fd8132033287dc24306da0a2286dc5610412436a87cca910a3e2a7287bc6990b6a1b8287ac5fb03ba09727dec6ed0dd6323270bcf15072a3aa218ec31d1c2d15e634c8fbd0af143ce30c8611171d43c6310841508fd385e18d80829b87385c6e184571c2943be31084950ca543b635e831d024a0bfa841c6e9210543ae11e909586d618647d8c6e91f611f0684a87c0a1d31a442fb87018dd21c02873c56121b51e9e42487a6a1cb00f4871c4e50981438601c803d0946113a86fc6210936120286ecf9307311c0e37487029f5308f47d450db8b5e1aec78b50d98c42) (ReplayFast.packedGroup 6 0x33fe67f8cfb058e333a6aec047008633ca6a7c0c108fd332e2af8565045a07b24f9c46d236524ee2b0856307bd24ce20083c29223356c1ca8d4a901b1e5439c47bf845607b236acd111a160b1c66845939a4a35741ca8d4e82d71a7c388416782d6059c01645338c5614cc7bd459187fe425a189c0430626374a274c80d09bd0c4e02380451c063794274858f0b22164c49983130dc21b5437143139992332c0228de5008e380c27485931266163c18987bf12223834179820323a2492c2bf4911808a37941758df109d20bd46fc853124991efe18980451bca0bac6f880471c0613a42c78e1305be37843df89111c191efe0228de506260b7c6f08cc91996011c70184e90b26163c70982f30f7d24ce0238e03008a3794274858f1c26164c1898ccb199219d435282eb05be37c46f0893b1c1a1efe8e887bf1bf513a618980451bca012c17c82f305d637c40228de5008e380c7c08dfb09d21a6c35282df1bc227cc70987bf8ad21efc49949f3844e4712274c0471c063e046f880451bca332c880808107fa0ffc2748e0d2496384c6fd8de10afe27ca8e2c3ff0b8124ee34d89118d9224ec3dfc2c71b910c4e35480451bca011c7018ccb19921efc1898143028a47146f88e0d0b1e1b24709431386261aa40228de5008e380c0258ccb19920bd417c82f305d63fcc880868702521644101820709660f6c16d852b0076020c824849d08fd1efe3df83130d5201146f280471c06012c66582f505f20bcc6fc9101041214c448847bf86261aa40228de5008e380c665924e8627011c70183ff1c260ff470682bf008a3794001805300aa372408b876f0f7e0bac1898df0a12f089c84b49f38d9215a44f9524f80960be417982eb0dc6163c880524d808a37940238e030b1e082470986c9122328741b48910a38b01fc1ef83ad05f24712925c1cd03d1492615a86c305fd2cfe3498691167d491e2c0822d1f8d49160759110a487190c31b85f290c3012c02481bc8a1b05cc2868860a4831064284486182e621841a0450d8d0a1432430c5f1048e0924430523f829e48a625684fca413482442b50d7a1ce435c91f8223245148fe30e85af0c9948f63b0877ea47713f439f887d20414416801850f2209195e89187148cab195c2ec8654a473181c251864c90ab156442a5237828204a2280c6850a0213cc1a052359ffa13ea37fc6ff2467443c365502da21e1b3a286c50d084a40b2869c6b521a548c635e915ea45f0ecc2b5515f8dee457a7dbc6a51f6d48b620f8478a41f17ec18581dd241d48ae114829e8b7716ec2c3522981f60a7a913d0150ba20caa912c5ad0c3a19328c1d18320291c862928720a44708b40f85221880a0f0a90fc367047246aa90ec3d12042147c43d87ef08bd42de85b8396a4371bcc3609219855a1a1a90bc239065548562ce8fa8a2671a148fd9133067d484e2498d8ca4230ee41d8520f8ada209e366882710b1483615982d8a41712c48a54fed8d7a0c647f652099f221c52903c693069a1c02902c16d0f61480e1e084c6a40316fc87280828dab1b7c36a82eb0b2d47fe087810d0d0d47f68f98738889f05140944447889e177c223478981ca1e2424451fb8576091c19f51f987ca0e8408a91dd076947de2c281f6a3eb03943c281c0a3e71dcc08f51f18062038439c51ef8bc217c422551ed8dbe102c2e091eb0b0115ce20286070ae547ae36f86a78c061702240c6a70b0111ee23d84808f67189439242998e8e1ecc14c4759876a1f943ac51e9823e479e00681f4a3cb12c40b18506a3c70ffc1f051e18cda19e426151df8bb2179c22551dd8fca1dc28edc139237d47663e78398a3af0ab48d051d58d8618a4104859686071a8c38842fb860619ec17d43138d920c4a8e9c1c900b2016c3ce87bf0f2607e4189859f03c5474625d84bd0d0d473e268889ea39b009405745738ae60f0a8ccc0e92331472e0808114a39315d40f651c785de0b8c34351c585e61a1a8e1d16f0229470623583daa37f040c08a446988d20f6a8dec4a3078546ee3ca878aa36f02148db51b9a0a61d728dbc0b70eba414c05251b582ae1dec3a851b3811a03a406647179f223f3438b51b18fa21f3c7d68f910e2d46be37791ad104a1f1c43d8716a35b198433391aba02a46a67d7832aa34f1aa48d2c2d905ba468e11581eaa3431af417e519f8ebe1ddc090483f807a20fa8cecba1068e2b7a8cdc351068a2bc28ccc08d015d462e41186cca273146c89c5189a312462a8bec34922f9465e852856aa32b19941954e7781b2035c73b5193811202da6ebc0e501b6375a246c777023d121e243805d09194646361859aa31f186411e8fb0a31b08bc14f518b86922bba8c4c355068e30628c3c6b3208620d44215185847a09ca7c0c3f91f01460e4118878a30307240ef427f84fe03b414f517f8bee17fc589517d868e2c5a569c35506920d4c569517b878a135a8bcc5ff0e0945ae15a916a81a303ac0685177822e1da43ba51758c321c728b9c7b9059945c63458702a2df1d5c3b6516d85460d14196516b86da090c1a051698d5a1c628abc6bd22ad459e1048304a2cb17f438250bb863242ea8b1c6c106e21c8a8b0c34910b9457e15a8686a2af1a748ab515d83ba1a542b6515b869a211285dc2ad21752126360862d10914566357884ea2af0c64372515583ba))) (q (q (ReplayFast.packedGroup 6 0x4d261bc9320a483149c0b19240a68f1adc4274edd8c4a1afc2cb462b8c563b729a2c74923e93b7620a8edca68718b41bd8f7aa683124c99fc41508954cf60568446a6770d1c58f4fe194e60d1c51d407d8c0e3f8203bc07d00ee0a7a99cc0f3015d3bfe30088249dbb124c23f44438a0e142434285f1067d10f621e84430be539fe77f8edd072639fa99bc41520f94cd62ec93338bce1112998c18d01e63e227b3c36d1ecd4cbe20685f2a65b2ae41858a62a6570894105532382c214b499190268b7716ec36651678d86459a994c04b009206ea843d0870be21422993cc8b18c2146463b53259bc2033a307c2850c1e0a2a991c5e91ef5201640284d6a64314ac06481b8a63f160492381e8a63b20dc2c5531b856a45ac0bb84b709920814016507d8c5e41f298cc24306e60d0288ad0d3095a146c88a8876a62f050c094531584121b0c8ea82fd2627167418386cca623030423d530f83860622986c59d03ae4c22985c241040a0752237d1d51efe0ffc41e846f0a154c262fb86910ad94c1e98181670a0e142425c842500594c1610381d4a60712dc2118504a6031884291847e9bcb1bbc6f252ef86a20a3c11b90f4a2c7458c2f492eea5d721942e892eaa5ff3dfc8ea92fd87fe0f6a97dc2b5067d1ea63d48870a247448c80a5099894e42628add2071f16456a90bc2a30696485a900c5bd2401364e3428d92a5e31bac9785269842e49a2836c13d20d9495e09a9256a41f1a5490750b7868a42da936c34724d93d6e3568f5aa43b185c90e51ed846647b28d6c5cd2359462637c918889c30fdc27052df826e4b7a823c04b208d4a9e06d92a6a4eb036c93a528187f24a0297cc135022946de06a91b6a3ef08548fb51eb881647aa886c6af22190e8e2ad83a2a54708b495141ed845a07b2181c35f0605472611691c8a4f3101493c4283883e0a0a8c0c20f2301475e18c91d690ab184c42a52258c06489297bc22903d539de06d8e769baf039c6eb51038d66440a2c4c6b30b11210e35988429077088c41d484b8d82212a97ac731259149660769258862701041894d3f81d234fa299c37d0a651ece35f87b28c1b18347c6511f87f2447a1eec3f907b93fae01d8feaa5e718bc064828aa5e315647ce9042a5df0dc47d952db85664b6a976c4ad0d62213a85bc365216e49c2975cfcd065513e628e84f8a5d3170c2e591aaa01f08bc80751cda39a0f0a973c22903d11ce61f980e70e7115fe352857ea547101495141e183920782972c6990af542860d390a0a5c7188432885df08fd4b86317847c83db15dc0f644e1827e1382002c0370fae1d2400283b4890717a42f88482a5bf0b1c08d4fd781de033a04ec2311fad026e04e809b0be54b7635292b8a56b03d495a52db856200b296cc093015d4b5e01581eaa5ab188420a86070be510de2fe84110a1e10da823c141208d4b4e1a9830b21d2443c88652d182d2059481152cf84f203b404c52cd8ce619e437252cb953e2a4c28c8aa8a59318141bb52c786de4542962cb951efe326a0b5c60902d54b0e43f871aa5831a4c32b4f67856a441a7adc68b0cad382e7058f6708ae3d6a95fc61d0b294af67c89020a5770f442cf8862a17b040485e51cb825a472a95cc6030af54ade07f8114a56b10fc05752b387b649fc1ef52b188664abe04292ae9f6f182c7db52af81aa0292956c2b902254aae0e481f482b7056c05252a987fa020a953c08924e927ce0d689f289c31b2427051c187f64702952c475033a46ca94cc73d0f0e07023acc42f0eb24a62951c5770b8111a61fd8468a543052c945529f87fe0f7a2bac6a90ae94a7633682ef05b14a6e080812d0ed6045294cc0e1085e029294bc08701494a3e09a928ea52b08cc04152938962142a85ec12d2179445e0c79116a3ff16d4301864e85ef47fc09442f185e20bdc34350bd822a1d9c3b990bca5230ff41ed528f8202495a174c1a124e50b8617482e10d0d4a362588506917f22fc45d8082a51708cc19052898ed6046a943c0130036020a942c0110032020a0d2c1a524e50e9e1d383c2a50708cc2e05281874a3e041ed927f8c4e165a93ec135237d024e04880930be549ee3a48003022949e62bb83c2a4ef09bc05a524b8442492a93ac457016d1d2e019874aa4e7051488b5271868a0d94422526f8d161c02936c36704721c5a85ac60321690a0e297850484f309e414185f2a3f3040c8fc526b834a445a132c0f50876024c057425b84b6172c132506d838241b426f45758aea0b7a934c1c90f3a1e4c0ef828f03e9419e097810720ce047a933c103213b04e408a909d09bd49960878128a4c711cc878526188ea0f6a92fc20f0392078a92ec0ef080e11ac06791d507c1496e303844ca4b3025c13c80cea4af07047f88114a4ab0fe423a911e9faf03ec7eb5253806e0fbc39e4d55811202d2694c09520450b0e1618d291aaa0b2466c525181ae331a927c585176d49361628137022d471609690bd8202047a69ac39119b1349e69390bd1a694406074808d0195425e06e80a3810e028a696c0e701b2331a161cd2d19ba0b0c6694d2d858a0b1c6964d27843208546934e138e8a1da408d4d3f811a033a69bcd371a96084469f4d37843a085469b4e0d87fa24ea6f2c8250f8e0cc26f0c07900ee0c82040c07f01020c820adc15b03811efe2af85650f7d) (ReplayFast.packedGroup 6 0x1cbe397902e96a7185c88a428389620a0a4b1cc1512c6305c3958963276e305a4b2c5192009258e4b28be512c649046014aed89ca15524b1c96315da2fc24b1cbfb0d6a12b44b18c0b0d22146c0e185f70c2e104c810865710ee0d0c81893b109f92bb65fd86b512c6302c348851b12ca2f942fb933716a62bb430c83550cad447628d900892cb25944b18c0b0d222fec609c51b2009258e5fd896317e214ac7e88c030a36429c5f2850f1eea1ccc8048c1292c7258c5f2903512cb505460149638d4a0f0430590fd248e300c5fd84ad0826185c28f86b512c6259438a8877206213f40e1814f0982061427384e3223951863568714a6a31a942bd51e984824d423bbc7770f3247a2a2fc0850169517606e92988e131a5c384545b880600f402480ed201d51660b9940aa8af0ecc2605455871a3c22a29c607094619423bfc3c1088d003e007877f02a91f2e30393190d061f2c83f54518d520b72a27c4e70aa945161ac86a92289513624a8621212544f6121913c9f7712b428c8fbaa8970fbc1f98436a89302847e154478a324412a22c14f030950de3039436a88704043a55403882220929efc5fb27bd4eee37693baa0ff1bdc83f532386de4c8a9a8c6f526a101f637a807ca603126c98053718c064dc287ec6a521f94e7635a94028b171acc2c544498c0e1122982c5ed27390ade15b9304a2bb17ec8ae5441808a47f2814c675205150fe2d68fa8a87b2dec5c783d116dd50ee39086790a0950e62f38504a86f128c3295435838614b49ff541f829e060a897c4a327fe152ca0f904aa24f1714903485f8d7e44bc42f8517224d1a8e1af86a28c5b182431654338b5a15f2a18c163036950be11e832aa85b0e941e1542b8c4211f2a14c5ad18b94dc630e9370a45f1944222859d245d40de35284c709860efc81b54278986131c27183c2a84b181c25083bd0ca2102c260537f8bfa4dfa386c5570bf21c32a11c3b30ae143f687e91308e1b1bbc30c823d10491a8e351870ca843126c2958550a83f181c25193338816100c9999238a83b053c0da43afa80a14741d7541b956648945565419846619528f5c23323d5505e8cc9339084211faa0ac1632815504e34685f90ad95046439887f0f921cfc256851b0e3a173e2e784fca81f188c143540d8be20a1aa05c5272519502624d852326e6501e0be8550a80b185c28e871ca807185c28f871ca803177c2f3864ea7ff128c2a840ab8156106c22553fda5d2448a9f7c61d27dd4fee0258049036545ce8b9886aa7f3075c131531da63a200a9f7c60327dd4fde11e93ec9dff1bbc11c840f1dfd4fd630b8714a71b1b0c9c653f385461ab48d5c36b0c3208f48d553f181620a2a9f7c5ad0c9d4fb630d840f20714df6209937ca7d71b0c95f4fa59f4a21e29f4c6191eb53f1e3018fc6a7cf17fc7ad52279f223f3491353e58be2179c9f1c2050c1d4f862cf8588a6b715649ad53df8b3e45722c5c6110b1542561a782390bfe42528a7c2a3229e481a9eec187031a023c0bc53db81d6033215cc2b705714f661b387c2a7af103c30d88168a5f107c2978508a7ab0c2c35693c6a79f18049e753d39f5a4e2c7cd53d180760b729e7c617081e46ba9e6c36920791e2e30892f08e6b0aa415387350f16077a89dc621092a1942335c6eb0cd513de28d913b09ed40f630c9014896f40f425b850aa62b0de498a53cb8d863c5a9e4c16d22d54f1e1a8885a8fa71f4c1cb43af875e3eea335d1ad0cd6213c4398879244d46b62e991aca78b0c1c42d53c386b23d9a83fc62320fd4f062ff835522454b1e0b092c6a77f34fc0da53bd84460a7a9ddc55908264d6a9dcc35922c51c8e1be86c10e454ede36093b586fa42e29d9c0ad053d0cde19b85f2a6e316b432844b7896e12e49b885f2a683181c9a04375855e0d641ba4449892a10542244f7b86fa3dea9d8c14f030d45de080812d22ed441e14790b686eb0dd488353af855a0c5c16c485f8c4a1652392c85f0d9518b601e803b0b010dfe316837f0e494eb61b28a52a757183c1028174a753181c9d3c41908954d2e2ff9011051e08dc9a5886ca74b1564309841310494e8e36182fca74316b48ea51598ab245627e2c6030ca23f142bd4189814206229cfc67d0d024b529cec677056a0dbc8138171212205bc811539b8ed61fda9ccc16122a14e5e581828f16c54e560719393843a4a629c8d0111f16485a9c7cfcd27154cde2959336a71b189c2ca446fa5fe11bc981538b8ba6199c1955389890a153234ec6bd0d3a0c643735387807206129c2c3f525311fd63fa80a4a2170abc885538387ea1d2299bc493266d1aee35d8594a7030dcc990537f881e20929bec61b10494dee026804f0b351e6e0fa879b0ef11fd63fa8488a6f33e0423c5377839a082a9bac3590f5d056e04380dd02b545de8bb811e9fe33fc40e048058d6e1564209851907a220143a653478ab24d1a985c2b726154dce20f85230a114dc6122824100594dbe10291d6a6db0de48b3536b86ca08f41975369824a05329b3c3b30142111a9b2c4d90a994d8e8db8260817f02fc07e53618bf615aa9afc1630a4e141a9aec5590c2620929adc61320710ae615c802ca6b31b0c2cc5357a3aa321a9aac37923654d4e27d85d5065d4d46317841f0be54d3e35886cc85130b94144534d81ca419a9a5c7a704c1)) (q (ReplayFast.packedGroup 6 0x121423e803d0bb619c40bf871102ce26d46d5815d1521059ea988ceb19a217ac2f180b1090a11f406d85650ac634940b8816725a2143c8e5939b091105c62f585e3016211f42af856100da01ac026909f135a05c436c85c0a5a305fc68a89a325a251fa93ac08907ce036c93a87650ff6123aa84c5611f01361e2af8563080254226becd8708ae35f288bc141222d54c6025810b1b55427e68d8d1d0162178c2f5804b009e33ac23e909f1a3154be22c845d1af148f691e8156a94b115c8db4dab8aca158c01c94a484fb088c13e8daaaa5b0b2408b54eb84661b7ca75511183424442a95c0e5038154a602282150e89549e0af9022aa4b1a543498b26a04b0124026828a82df05bc02685e30bda0dcc812816f8d0605baa91d4a11291548698c8d7882e305c468c551f88a20f7298ccd890b0a34f20b8cd0d0b0a348a0b7d31902de05c4811551d87e61242a8dc7310c9d42de18590b6aa33157c2b08233080a1702a8bcca91a1e094c685548ba9161b32969c6af25a55456113820aaa270a7c0798184aa2302840c2550f95a6543659983471839542e2a284c2aa1310fc1e155078d0219c4263550586aa4d2a508ca110b3e286aa81c6810ce2130a868d0d121d1540680887a925dd53fe0748082a9fb0a8c1a682caa9f7176c33881810e2153e61138daaa9ef124c1ee54f586ba258aa79c55f0aca4bda402c4ad100953c6340867129df100c26154ed800e4be2694c10b1a5153ae20494b4a9d32f6c5e8859f17ad53862f085e90c9d43ee31190faa037101c80d518ba31621aa2c5cfbf106a162aa6ec5ff24dd48561a48704a27312b489c4921a5ea5384024804f29ba2484a74895512da13644ac94eb12ba14642728969242a3da67b48e0f08ae3d7aa75d4dd22622482a70c049009e537449094e912aa538444a89590a3249044ae54e18a86012402794dd124253a44aa8f75112a4904a70895ca9d3124c23d4921924225b2a71ce0908ba3d62490d4dd124253a44b9492192a253b4024804f29ba437c4aa84d929d6012402790df12aa185c2fe8e110e6625a4a71868b1eb651841a1835310f2248441182ad0d521b3c18382d89c233db47b184571c2153b6024804f29ba437c4aa804b0a8a53a44b9903512ba50c444a54eb8a3e2562a74c6c1293d539e310804f00923e0aa72c40f2439538e35686af12e618944b14f7d8d5e3df2a30c61728c1537e1368f9aa9bb53744ae852711295376a6e895529be145ca70c4e512d213644ac921525ea25b290ac4ad0a1e2544a7089730c4a258c1e886132576218c90a89608c4b189435f937aa9c31a2c35884ad009e013430b90d310f2200441184d30d960f442ce935912c5537ea6f94dd12a9537e44a852d0a4e25cc4ac8b5312b95376295889488cf18842ef84670c991aee2d786baa9b7045c00681e28cc308dc2ff83690c321bac2878411105621b443288251f22198481e4841846e2102297c1730a5d53660b69372a553013c95454d781e603ec8f754d5883e14229f8c1f327e1534e0a1926aa9a30d9c90b47c1a4e21f049774f83882a3e0aa67c34f047253361b594cb8c323ec2a08c6b528214bc630882390c024bc2a64c50f207d531e1ac8186a98b0d5c32b54c385fa068c18054c1a08620d42c454bf8cbe1c0219ec6b706791c76359871ca97b081c8c854bba42e52e67d7939ca71f1bbc380886d10ca4e3ca3648178aae17dc40b90e8a107420c19854b78ae2208443590e8a96b15842af85c0a96720bc8ae51a984720d3c1b38fb19f6252cc32f91a8a967405432c8fb0a9631cfc43e881910e651c21d5c59b0b2e0eac97e54af845a07aa15dc2bb048e0d02a56c417248d52ae1dd84c68b9f3e4483484ad0a36173c869433d8c260cf2a54c6b50cad529e256851b0d6a3e8a27cc41309f15296047802c8cc708e41a3832a8cbb19a4331865d06924ff61b392eba5d24ff49758700a947219438054a18d5200ec16d4497892e353a8d1c6a9241a468c7e44f8b9f1650baa4fc72b21194aee30992baa93b1cac85c50938c3e424aa4dc59f10a90dfe296837ea933047484d5497a02241747a3547b8aae51ea9fbc6ef27ed525630384a32927106422254918be21112a47ceef0ad23ad2a46c0ed04fa4ef2a45d10f24dd52262cf8842a90f185ca42c34906ce448a238c20908e12dce5b9851f16cd520e3108478a903098c06f825ca613085c984547f86922fba754d47f0a861514754547f9eda151c74f547d9002426a894d069225151ce3569472a8f717ec7c754798c2e18645a55301883e4c02a39c34921d221947c89472a8ef51349a090e101e64142406c80d03f551d6356947386ce1c62a38c367232951be30c83690e3540ae1fa80e12055465638d87190ba24652238c5f108e20a2aa36c23d26f91c863958720a8d7128c2aa53b58e564ed2a34c5c10ca9519e295847aa8cb147482f531d823a07cc98e84d6a31f0dac1a4918ea8c70d247cc543986924dac7c5926e8e43187c39052958ce619b429294390e41491e303907ea3ff03ac06550f78c2e147438a4b5388262d4a7c2c4e50d361b9260bc6990c3e1ae42bc4c1587fa0f7a152c2a50e95302e39692c88af3180c2da91ff21ee15e43268f850dc5300e185839697f70ef42604bf18946111a537c4092529258e53792f512c52f96185868f0d99) (ReplayFast.packedGroup 6 0x88c67e8d051a12115c9274bb78206495a161c041026a541ca818403198232ec6638cbf042e24ec662804707ce211a0b8c041026a012c0278bb7251e541c3fa8427008233cc65c83e702e1062e07985650abe4bdca838d872a06100c020803d0bc617ac341867105ba062c161945b201e1b54025804f08fa2edc6538cf3197233b467884570592249a653d28f00812ede02086d5251e33d2161d5070316010409a85650abe4bdc161811b0ed6361c5db8d59072235a25dbd1f50081062ea83950301e6100c020803d19ba062c025900f1a69062e0208cdd199a34d4020812f2a0e540c6c38ce101e61fd42138403007a516c807804f19be0f9c0c54bb5841a157c2b281eb1a4d2daea7680a495af1d8c1758d5c908f040c3a5483b801207d2418c233107d08962f185ed0ac21594112820b1fc60b9407d91208fe70e5465647bf81c603746554763808e011469d475188220d9c97846e78eb6355236ac0e524a1062e65b8cdf19c205c622b8788817300cc01a8cd2814f35241ca8d5880cb023404a818a8083019402085472a05010603280412a0e1a043388cbd0172191c2458171014e130a245c6db2a3105c6a838065008232f405c84050d0219c40b894b50db2130a0b8cd111a1e334409b85630abe10141e18049007a17ac2ed8565044e08b46868d0b0daa112c046802d01fe045c934876e817302e434086710a86130a05ccd231a360fd466880b9195203843738171026e04e4688945b1a3905c62458d0b04fa34340228d23043200d401e87450ed205c48df8cf882e309f468680490aca158c04a8d29005a33ac07f9440817333442f185db017204dc09c8d111a3a516c32840b98092158c2b2803d011a00b407f8cd11a36348c2458d0b0d061d440738d0f04fa34340e480b904ce1d8c69488470f7e045c3b3879523ee05c23dfccd11a160afc16486d51a2a08bc0a183210e5a0d823b1cd0b01fe3344340868319d6044c0bf91f31a2a1d9ca9640b98092158c2b2803d011a00b407486810d0634fc06587630172044a3b1c5e30bd615840d693788ea3348c2458d0b0432346c1fa87510092158c2b2803d011a00b407f874b19a11d4602381708917348c24594f30dcf178c2ed86508cef012401e85eb0abe176c2b1840302960f0ca7f844a8917012401e8681080203bc245822b0f7e020c0a5914a891715842458d1907d6361c65480310abe159468894f303de3fac68782bf1a1a037c668813702361da4a9440658082019469240a79b0e100432486771952343c06f855f0ac60f0c21394eb19a2344409b80a70eaa1dac08d82bf19961b5233bc55f0aca52bca8b4065aa0e540c2a28064891711ac1ee40658fea00f42f185eb0bb615842b28563089614ec7c084791992012404691b3005a1a0434181970322044a020d50700820194a83848b0d0219c4261856108a20f74a97853b1af9122ea83855f0ac610048de40658ac211441ee8d1908ae117468d8d210abe158c20083c3084e361c65492af0eaa1dac340867119a2130c0c291cb034a33aa020d507008201940b8d5091a310196a83855f0ac601942008d870786109c0b891b7196505c62af856308020f0c2b094f681730574a9340658d0219c40329507017202c42f585e308fa157c2f686830aca19c40b88cdf295e05ec0c094fb1a5e3f6c6b2833f15ad02e605c81671afe05c43fa842702f634141fa80db09161fcc837919282cf1a04338806481731a043388d7900cb38342614041aa0e059c3a880b90ec636241f585eb078a178c058847d0bda158467080411aee019433b95211a7a0a2c1378b6a8cef0bac85e8cf480cb35dc2f583c50bc602c423e8d5900ca0e246a440659ab233846c4803d0cee1a0c2af85610ce253cc69882db058e2edc5da89272632167c1118bb90dce100c825404199c217ac2f180b108fa1a0c2b085650ce2010441d952100ca3564a798d3105b60b1c5db40658ac226b401e94f1106101066c4804101623524696821d00ca1d741738cf480cb362410e80331ab204dc032880f1b16151c2708d848ec71a04338950a8ebb04b4a2141198f3a1d8a05cc3c50172035406c81191b0e192465540b98abe158c20283c3084e0f1405c8755255e128c08cc0b1196902e63b5855f078a02c434085650ce202e40038085011232d46c38ca702fa130c65194eb023252bc16140b981620f14671855f0ac610141e1842701721d7482980a5094632d62f185eb08fa32d42f686830abe1594338817b29f60604a57833f05ba35a46708ad71a61338e2af8563080a0f0c13394f919c634f41358d49046217ac2ed844b01e20a7a671c55f0ac610148de47518abe158c68d84011b0e0f0c65484270062021406a80a50eaa1d4483780b904ce338ca7c8d0d04d619246874ce38ed6010469183eb19a2472c6758ce31a2204dc10f874899c70bac686826f05ce345a0b3c1671a3e059ca8385eb078a178c058848508fa05c42f686830abe1594338817b29f6060419f8d6d19c646942af856503de2b5c69941678bd60f142f180b1090a11f41f395070bda1a0c2af856524ea059c0b8817b29f6060419f8d03199e469c0f78cfb15af0b245cd8bbb069e2b5a3fac6810abe158c33894ef078505c62f5855f0bb6158c22594f10785059e67c816701b632a404284330fe9059e2f585e30162)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa430b88d31186147c1a986568ec7146c882475d8eba1a0c4f8475d8eba4bd450b475d8b2617e42b389c7084e004c34888e90eba304c4ef475d938e1ad400b84b11fa2509c4d786a90c2e147ca6289388ea7104428791148b27164c85689888b27164c85686831301164e856868d0aae004c356875309b2164c42b88650d9e0c1c97a88cb131e3ed424389228b2725e400986eb1f221fe481089751fa225f42c984ad21361c647df874f023a0d8c4c282a122cd1d4e01e84c08e930c1c243470786c6004c4ed84c906ce256a36cc6a90d422502264c24322d60ad410486c325e6132236ac9f90b3e4754505469f8c2e195a33bc68b05920b1ca454013802619dc85689968cef004c33b92f5144119de009868313fa19dc4f390e514361a34038806f00e601d4287869f129206ec10e8343220a274a34fc01321ca1a0c4fe88f30e0e21b4417915d0b3a47545084683807600f435285818c06160233bc01309624d7c45d4671807600f421a84331d7e14dc75e462d807200ec01e8da71b4636a421685371b490dfe2ab9084802700f41bf8671098219dc00985252685004e01c80130022433a1bfc62d06fd1a0601e90b08cef14ec9a14671807a130431687bd0a72454a316c03d0bdb19b433c84c68bd7252415695228907032424192f28bc7257c1ee896a890f0ab4a5041c98bee17fc46e41bb8376020c0e48487002e145c23845db937e146c4eb4471819218bc1bc849b21be41f423883de8b2725e428d897c8917155c81c87a321e9121e2c981c90376020c28b9343090e122c28b91e48b2707240dd80830a2e4d0c243941513cd159688786d28abf070c0db44a5a03a147c4d2448b9376147c4d04487890e146c28c89b6890f274c28e899c839306ec04185172686072445f8487083e145c84544879132147c44e43dd8d3e18b2161c35f043b1aa415693d0839306ec0418517268607220ddc51726860874024804b117e0de40e181ba8513013402586850cf20c1213ec04d009217c42f3828a843b01240258517043a08941bc81bb0386089644f851f11350876027804d0092145c3178fcf083e120c1458379113e146c45341c9917e228c28d889c83170fe4a164167815e061205cc6c11fa5029e2499198811b1e6c08f40418082541c0468d8701721efc0c587f5084e059c3b480a7239632ac10e8ca5071a0b9c65841678082062c09a95072a0602346c380b90f7e059c0e4859d0066100c01e827d0296089469b8ad70e8a0fac2a18d8084fb0234a818041037e02e42a18592843b02e402087f319550726020808d017206fc0e4821d0c8a164a10ec1c9008202e448841c9aa060234a7585431b21029e829876916d5023605c95070fea17ac2ed844b0392023414480a71b12352c243821b1ab5029e14480b9014e09f410f821d1a85029e14483f5014d09f60e4818b008209f4001925684fb062ca8381c900821fd409a842707ba09f2144c5db011a0724a8387f50bd6112c16182890916121e243804707ce1292144c0b92a06541c2f185ed0ac215941068d370cee0a2410544a58082062c09a88470eba3424a988cf689170b0ca81814b0bb602340e495070fea17ac2258041031604d42138403007a02b47f18bb507b9121ea839503080624ec6bf43dd80660fd424887f70ed649ea161d5030296176c05c808d2a0e1fd42f5844b080600f42b08d491b1208740568fe31a7a011413e83eb1f0235e213ec0412a0e07242ed87f50bd6112c0c58135108e1d74683953119e90236a819507011a1b7ca8c408d839201040c58135006602e4a8395030806178c2af85db0ac2194c36c92a30b8201ac1068227011a0f743b1827d0ed61d2416183e71ab24b7c69842c3831634bc96f8d5684fb072402080b92a0e1fd421387f7014e12441f38d47072a355a053c0410172029a0e4c0b9008203940718d48811b010405c95070fea109c228808d0fee121c053408d8bb6541c3fa85eb089601040c58135007a178c3b5816708fa023495b90228317541c2b08f812a0e010466f818b0172335c2ed85e3072a3364673848b0ca1062e02080b92a06335c0c58ce529d60e5466c418baa0e1fd40e48cd9094a062a0e4c0b919ae0e54020418b87d602e4a83950319ae08746c38ca30082011c07187f5084e06fc01e814b031632dc024901b0456334c1298753030a04bc6948ccc8317541ca818403029600f47f18cd50b0a328c05c8cd70fea109c2f185ed0ac202c4957826b050e1d544868799010647dc11581c919a502e6a8385db0fea17ac05c906a82e345bc94b40b9831605fc07985650abe4bdca838d872a06100c020803d0d021a0c05c80e50daa33846988d070092023413e945b24fa408c69e8d590ede044c1638145010608c48e98d888173062c0bf95071b0e1fd4213804102e2338466780b9196e0b0c3b2906f0ff61e040e080610912542422b8cde8587541c2b092a72326547c66f40b98aca157c97b95072a0605c46698d8719c202e4201804104fa516c66a8cd9008a083c09d893b19be0f9c9a24171aa0e010401e81710092023481180ff24ad05c60c5817f01e615942af92f72a0e361ca818403008200f40b8900f194e0b0c5db8ce90aca157c97b95072a0603cc01e8403201e062c0bf8cff1b0e341c341867105b6178c2f58561028a24ec041847d0462) (ReplayFast.packedGroup 6 0xc2c274856721d221ac411852f0b3a170436686b10d7e4ed444e452f89d20c2c01d803d0e563ae2274c03b007a13a42bf84e90616187c01c803d0e5648e47858daf130210d478944e980e601d434185c10d7e4ed445444a580e601d434185c089174bd4245868313f1122e87292f5142e0c2c009891500e601c4190844d11dd121e411868f06164d3a226c01300760a3c0ee90ab1d5d10a67738dad04ae3ad21eec5311dba0b94243435b8d2a4552161c013047a08e446042598bf6122a125c6210936148c916421d8d523f2200bc2a3235500462ed84a5002e14bc00886ad0496250410e83430e92216a125c52f07ba092c16189308497181412583431f19092e25283690bb6004435693cd10f6155c2fd8f9f0c0a08dc147887f0faa1e9c2978013215600e41cd8261037e06342068039007a1134125842b0852164a125c35f1245004629780170496004416189388023005c252852f06d2176c30c828f00224f3443d8ff90496210400990ab007200ec01e84e90e5a0d0c75a8e1b1dde36b46a6885b04b2035404281371f3e10a405292890ea9004629780170022092e8638a1680231acc29780130c0a004439690d7217e24da008c60507ba1bc429784a506d2176c11b86190026004400a89f1140a24e42fd85610c3a08741ad834312ce092c99791ae8a5f176c00990ab094a0a3c1b482370c32005c375803b06a24f542f186b30a5e1bc41ee86050d0227c450285fb0f8207742b0861d0916259c7588eb3081a0ccc2f946818c0a0f7400990ab00761cb486b8eb503ba27b2297ca17141614bc87392ef03e61e8c3d590b28bc712942ed93d506a20da400b93cd10f621dc3d38fad25de21142f186810a5e285a340c3dd13e20d7427445db8bb6005c252868111de087430280130d12230c474868d0d5a42ac18593cd10f2208c88686cd11ca167430e951a8d03176c00b88ef09d3181434b84e88bb7005c477835f118618141a184a500260da434088e90e5a435c47285db20851a06252836906be230c1a186ad279a176e43b8fad108a0d7446344e98e5a1c2a252c01700264bd448a4449869201be1b58706802f1a0c274876b0892004c00b88f711821d941ab806f120a1d8c481406f8026230447b8fb510d6208c009803d0d021a6c260890f09b23e5a00bc4e90ed6112400b88dd11860d4c87488651f22234c3b1902111ae3f44467401789d21dac00b84490bfa1d74370835700de1ad44df406f8c321c4c038806f00e601d432b88a9137e12942ed475d86aa08dc30c84490dd643a440b886d0822103c417934b08523e9c4968fd11249005e22485fd0eba1dbc463801712bd1dbe6c190ea802f155c30c85fd0dd608dc00b909510da247c41787a7104a0d5c0ee8fa70852098a3aec6eb002623dc460890711f21d947da8557054621ac32e884e89d31124009802f0d521a0c36a875d1106230448388f90eca1a441a790e910da21ac43890bf055a1fa441187d5121e528486a83070d0243441cc86cf120a0a5c14a944b027a1d8c274475d88921a0c36a85fd0c321dbc46e895f046e0d3c3ae476f88921b542fe86910ede463c463476f8ede1a4484a82370c321aa4375881708221a044ad479b8d5a1b3a3b7c34304391dae34886930dc11d9600986b512051aee30e86ba8893112485688ca8e0f08f4a6544498e0e1aa401d90c9089242b44a744498bfe0d3c11c94cd08911d761b58fb08893004c01c803d11fa43542248fb10c2e23fa38dc34f1f611c1e38390ad12451c1e0098707215a23f2383c6930d0642b4a8089808dc31a0c49846d98c0600ec01e94328dab1aa4865468991de0f7446e4671860e4342316d0130e35164e01e8eec8a5f00f484089f8894b14bc2524013a1ca004a262c69b09ca1ccc3704471807200f420c925a802700f4260876508e2004c36c86a525ea27e40ee86a90eba164c038806f007601cc03a81bb0c5a19c418583211d6d004e3b285930c0211c434486a90eba1b5400b88651f9a3e44436882f0d4a13140098fd112b624b44eb921727be1c1a00bcfb50e020d3c48f401380261bac00b8617081e40844ab89bf0472360c40b4017802601c4037801700e601d40dd92ff1f7e26aa36ac0130eba11c435286a90eca1ab426286d5125a275c907859f0b3a1daa36ac039007a13040b681850a764a32262c4710d12004c3ae8593299221b4417850f22721a943548765125226fc36a915c88e3004c3ae86ad0b261dbc238868b098a143ca64913910d6208c3cd86cd060e0c2c15a94a112511e6e009868b0d5a01c4037807300ea06ec3cd44c58eba11c43458765098a40423cdc50f200a3e8c32e895688e31a043b292f50b26004c4f189cd0822146c256847112d608e41b383470e76053c45981c3270d11c697a868113c6164c20889cd095a004c28d801700ea45ac0a784fd0e7e21f481089b3116614ac23844c58ede1a043b280130eba1ab401e886d10d620bc41186cb0d9a136418384c50d0a5284496915d0d06275a3b7c03d007616742bf86810eba1b544eb859f0ed747544ed46d5807a00ec2ce857f25ea004c3ae85930ed6146c80486d48ed700f401d859d0afe1d744df859f23aa270a3b2d2f50eba164c009876511de143c89c88d28ecb1d94352868111ad1d9697a875d00261ab447781c911ae1a2c7e88681119e)) (q (ReplayFast.packedGroup 6 0x238a1bac8e30bfe10e44d48031006a20ac43688650f4e3e4444289d9120e098c2988239046e19643498963121243dc49a8375141d14c644289d9105621b43d388e30bfe10e44d48031006a098c11c823712c62424298890f06ea40cc507453191c617fc415886d0f4e00c401a8263046e242411c8963110a27644328f9110d61ee421c89a9006624d416782d10cca0c1c87b8a0f1ece45ac298817f24963662442c82b10da1e9c47185ff006200d44428263047208dc4b193c9121120ae47185ff1f6a24d441589d924162214380868b09ca280a415c8e30bfe20ac4b1834f120a1c1438089eb0a1e1a2c4c18a030782438a415c8e31f6a24d4415890f86b2238c01b80330a1e260c1aa89051c3e0f044f549058bee43a48528910904305b49494439806200dc4838821130617f47e8843913b120864878495082a241c47185ff20f227ac488882110d62412488c035006e1a442b84885868622141a787af12c5243e7e889d89217053c949490786aa238a482d0e90e0a27ac28790a7130510e628784110e0a407c21c47ed8d6e0f443098519082612b43f6845e8023004480d416f802205ba481c011255123fe0088c168af300442bc48fd80224dd23e5c0110f9523e6008912e91ef004481b450d8022143215cc011057112de00884b691e7004498248ef80224c6a474c0112661239600893068f5f00443d748dd8022426246bc011208d234e00892da919f0044807409d80220272280c0110a01232e0089134918f004489948c3802240a2460c0111f1104460088110863b004418e48bb8022412a279c01109e522ce0088d92915300448244175802205d2451c0111f952276008904e913300447f1489380223f7a016c0110059020e00880829117147c965488396b60a3c57b48819b62094c75d487d8022101c5e948758262047a39ac0350e6920163098804902f1ba440b4847804e468a3fdc6ed28d91fe637b913c8feb1a4ca7e43ab8bce0eaa24bc415092d1fce3548fdc8f83040c926444d81de11323dfc35529b913261b684c88f7b083c95547b381ae35522b1c56329591eae06a945e8edf1aa49d7476b8d5248323b2c6a924350b5e35482d683230644922475d8d5247223a4c607245d1cd615187348e871aa443a472d8dd24dfa385c6ed26f9004e3959434800b004420582312095000621780050eaa0294000800b0025024699c82650122490a383cfe106920d5451546f19d1e0e2c78246e790ce3eb415192070b960caa370c6b527f91b66008869b260a41640b092310576413a36ac30505fa043c98b46978d520c641ac9399275e48340948fec82ef00440bb85e7083e4eaa344c5b514011a0e2ec85df08f91a0660588ae8ce3013c024804b1b96115c71946098c120c0a2f5c13d02761b3a2f1ce4b08ae394a2edc04f00923a7c6ee84571d3111de20283c10b8111ce23b84730be5164e0d7812885b71aa416d452f828649948e344e9838615340db84a589b25262250c01114dd122e06b86e6890336bc6e086c91b7911c61d083e5076d113623580cc87bb0c2c08d431b863646821a5c51f15290b7634d84c285b3037494b42c3869608e415181dd0d2a17ec436886b10ca20bc3d387b91f9a3e9c12e948129fa0b3c19883f1043604dc42341df83be3a541c48e8683bf0e54a2a41c98d520acc16e40758f9221cc39f887109f6172438240739d06376422b8e80807b180c2da92e48077004402590a28073004435482d9241a1a14814402f8c0e187425080158b621932009c037085e0fb48894011807201cc03a8013005e23e41a48011002a0ab485f94a1121e0c1c3458683120e43a4435886510463f34886890b05860cac33286cd0b3a1cac1ee4039802600bc0088015007600f44458039120e1d0c240403980e600bc009801500ea23e485f890f055a5284183801111160d8c1a490e910d6208c886890b0a5a1eca017c02f00ea11c4463402f88e2005401790bf11d100be01c8471110200ba01cc073002a00ec01e85f509020722017c0730d160d941a4823d08e2005415f8039005e00ec937943910d62194438844d10463f343ea829305220cac1508665054e0aa4a50830707321b3436783f7027a1cf43a387450eda1e4c829811703be425c6cc4471846e01cc1aa85ff002201d4374868309160d94449895f0a66155c874895310da21949f6937d129e11c44ad448b8d060a3c039835500ea0054245895f0e924342245c683046e0a3c03983550bfe0054226926f21d242fc4f8444d802a21944388fcd0faa0cac1cb82a1060e5282008c0110026246c479828f089a1a0c4fe444d8022004c48d807512de0d940398349002a0afc33885ea80eb1b5400a4073a5ea004451086c1276a22ca00ac01500e6439449c4073802a004c47b8073123e0d9497a89410d1600e446183610bfe525ca1c81bf283d01ce00a8011129201c6395884a802b01c403990e50642005403a420b895a13ea03ac0111436082c4fe86d9094a01d2105c0110616004c48d844d11e501d601d803d0afd005601d803d09d215fc872807300e20c8424580750a5e0054009820b121e27c42fb853112ce0d948ad45318d820dc4857452f8026243c1a986d913e243a443687a725de23a2274d0e5002601cc0388321091601d4487859d0d0627c486288e880eb0d4c349807300ea) (ReplayFast.packedGroup 6 0xe1c1c58f008d2f08c434b4a0f913a283a510c3fd07c11b4e8e884468da31b4432c86d29437286c1c483951d25286e774838b1cf1285e11c8de494231a94a554a0f8d4a52ac0164a0ba50e4a140bc43b1805a22741d84a098cea4332502c4b509624f72501c26b148527f62f0949093f329741858aa49377038c4dd49f193762626073898893db0134111808293d7260c0f3818a93cf49ac72e49e38066384a4dfc0e5137d277e1f683b693b70ab4a28469780921a5a4ecd285015d275e73d8ee707223b824e9c9d31ede0fac7ac49d387ea0f9c7b249cd845208bc16a49c7938e273407080db1b2927366cf80d51bb5271e06e80e501ae365a288c4ef0a211b8e35e86e2938737ac1c58df481d301240748082937f035c70449bb9cee375c6f349b7845208bc16d498193023fa24b5c40112d5268605489a0936707140e38082935f3b8473d838b1dd526ae054818492d703d44b540fd815203f24d4c5dd0bde112a4d2d0e90d22465a4d0c15f0309267696c809300ce234a4cbc28d132d18a6314937a932f43fc1c9838f1d0d263e78783951d41262606c8dda930b0ab416d4983809e0fe40414981845651424bec0d901be36524bcc0e312cd25d688f83db12df0eb4263496ba50a4ad24b3c1351fe2046a4afc6072425256e04481568eb310b48fc43a187da0e843ac49579d0a39e41c78e8c92a73b2c1088ee0929f47742384949828a240a4a0c21f27051596345835306161594937400984d6002249dc1370e9524e649c893b1b7e10b46da493b885e10cc7a849399e9a36ec21a8f6a926b37a422b8ef09103384422c84551c0510a610b821b1d6900061f6800084a310a4128888091ff0ee40164699869e08e42ff94bf065515e634c85788e531ca447f45618d5215843619218903f153c2a58147828e03e4250471b84721c6a40dc38921e91f5e2ff94ce8a4b17c42f485252875004602480108017144440f881b0fae1dec1da800b02ad24c60e781e891c319d486040cb8042049c06548df826e0b1ca6d48db8aee4b5c93c48c781de01240a584a090eb15dc7f547c382164c5a38bc6e9229d1b8615183450d261b82386c82317c91a767d58399025e04f426a469781da020a24ec57724450bee025804d05f507be0268227010507460e881ee8933127424c808286fb17842ec9024869b10443864017802e2bac1a6836f1469005e97a8b27146a0d341b1837d1652238446d88df282a19741a48b1b002e2c94356868b0cd60de415082a3054e0aa45648adb0386186411e93cd00de2c4c38b88790bfa146c42b880115f6128c3e1814f02a60614056893705b63fac29884d909c6139c36784d509a6020c43a87bb0eea2c8c1e787368a63070c8f0904d0a99005e51a8b2706fa2ca41a683791592005c35a8b12802f0df45948349002e1a7456d44e98d5a2f92264c7330d7a0c647c2434d89920d3457592f5164e1a2c3498b250d2e2b6a264c37d16524bd459388e1069a2bac15a84c916362c4c35a94a70a36143c57d84e9164a28d4963816120ae2b6c8b583530bd20c2c564861906d24f343168879051a208ca29859d17c913a6470834d15d61b6451a44c982da13cc1a0434da5ea2c9c1be8b2909922b6ca9282a3069a1b8458944c989d24bd4593837d16522c4c26486b5164a14c489c8617118d13a697a8b2706fa2ca447089311636143c57d834906ce28d40e18b130d6a146c38c87c310f621e443b814f106e200441186e715b60ab40c280ad09922c9434584a309d214ac49a8937209a0bec25291e0926f0c1c18b83150d9e020c26c8bfa926b2c2415681f31fd60cf416d8b2305d6082469f81b28993475c7f584c892634bd4593837d165223841a489310a2e2394011893515f617f40378ac91fa250549f2908a926b490451a493186fa2ca41b392f5164e0d243e1814f1626422443b86e715b61aa425892930f62108ca13492d884610940164929856207aa34ec8e1063f1ccc272869d0c0a452c900831f25990df6395837d12491b8e35483190dc50df61be8a34924b1b0485c4923847a0dac19748c796363f44584460f918e452a264c2ad06320b6a04ac62904860db4104916b0992183c04a828a923f08b411982da92370c1c16d46d986de1b6248ac3ef076d08161bc85f1115208149794911a6f6281a463c359118d243e151837e921316b47e346278412189a483c6c31f011dde07092968dcf0d343734177848645ac1b6827d02ed023610f9308801308443bb875f016a001c004808c8eb703543ad87aa8c4f189c8c883d901920de4145824504820ae4016812726d924161b5917491c708a416b432d8cd20cb238ec6110e3920d61b28834910b43bc880934090d31044a64850f246920d61a4938e905708849bb449f893e353a3ddc2030b664f2a34ec4e50d391ece33c914a83eb1ecc08c81f48e5f1bb4a0147278b6a1932388cec71d82161475646a18c22434a34acd9d1b7a133c6dc46058952446a298c34906ce405443b8fad10ce1c0c32f886888731af4262437590aa20d48104037a81a4b8201ac37514121a8401a86050e2100d61ba8a09006a0d7c49a403586ea282401a868f0d2a280c39789ea806b0d0c1ba8a09006a00cc01b82cf054653d201bc37514121eec3db882f1f9a00dc4f5902f06ba238c4b194d10e4e283a01bc0371f4e))) (q (q (ReplayFast.packedGroup 6 0x168c3664da9953a146c5534da79b2e1c626d2caa3012a29226d1c6930d222ea23d5cf95008203b43d54da186ce29aa6cfca9b20422a3a6ced1d512c53666518851f145d365e35686b51535365635686cc907b1ab48c542f180820bc21ffc3ff1079364e02086d70a5d35961a28d649a1718646854cc58c32331265fc619197d119e233847a80eb0d2403a4cf1a68233c2280c501210d12e633c84b891df0d249ec46d58cf21b52298d0710a610f7609a83dc897312e4477471b8bfe1c6a46fc21711bd364607d8407119d276607989d89b17147c28d89a295a72b4c8cd919c85af08b416b40378c5e00da6c4c61f0d4d15ce30186070ae624cc32a4d11913a130a281c6f50a05254e688895290c3180c98f42ff90c20bfa6c3c6f7196219042f94d858d923dda353c6550d4e194a6c1c6550c3a17026c0d149080a130221ec041087935fe35691830d9d09ce30c827299a3178486146dd8dba33426bec58f2a292c262db8fa8866f1bdc19b44559612115422c8dfc9af30de49df4d778962130a6b6cf2d099e390221ec43d098135a660d83651729335e18586ad19ad3596356830b05460d9c91391d89abb185c5f942fb80d601a419082fa9a6f0da469b8f932079356e11c86ef26b533161b58cc5285d0f8e51083e29ab31bac30c82372075355e34592328e4f180c3934d558996134471f4d4d83363532409c4ad1025353e209947a96e72dcc28d851d16c935360cb847e997f0da481e8ff7216518562ac86150e5d1ade35b86b119352efe3458693177d0f66361938d24fe0f6465f43e390220f8a6a5c5ff1a930a3c11b825c9a8f128c6a1c607089534f61e887ef106e11949f8833c9a77188ca1b41738a4e05ca69bc3691cd934d6272854c9a6745e48b8916515fd1a6e34d889d246134c63458bdb0d26327a697c62712c534b611b82609a530de49b74d0b847a0dac8d743d78b620f5a42ec68b0d9518a635686b517f9189e36186290c4d0cb67bf8d0b22cd01d632e836700ea21747fe832c9a4f1ab481e4d258f8e32ca266cf231e42133471e4d239f9a0d949c593f69a43147c96049238d6e475c98e8fec91e71a947e3432d865a4d4a305c60b11e50dce1b5892282df05bc1b9924704fa1f2a68fc413200e3eea68ec4b3228d23ce1e088f29a1704748bd48f38d4a4c7a430d32b060914361b782b511e6342c35e909082e705cc430850c9a3743a438085ff002d346637a84b10ac1345e34994a88e2f1a4c38b43d787ae4e32593c8f3164d204e209881299ff1a2c91991709963090c14f484586d632c442246f18de23c724abccff12ad248e81e8faf124534562ef85e70c99119e233942a92df30547c0896e99ff33fc78183951dc91f0601991430f813446109821b1d91343e0e7875c9a1b086c06c893a9a171a6c91882b511960d02280c5010a1507a611581e88b6f16e42db8082913322649594d098bbe179c3284d07898210048a44cf1a23e3f9c92d4b258d7a33c2372c6bd164a1b92682c40503dd340e1568fe8889b113401291c099ff0e4c1c88ede91ff17842f4865087070e0c74488ff1cf933f644e9147005933ee3ef951c99f341ec8c94cf78bee1a44a5b42c9859245da67acf711cb6133c7b04cf3895a104c91d44bf8cf212fa16ec4b105b933c6354921899db03d453744b78c4612da656c5ff195933ae3478ce98d5a48243664ce78d1a1b32487c6ef121d1a66308863f8bfe46a231acfad10ce1a621c7c329109d0e1631a863e87070e3c1c283831ce10e3e73f838f1ce918fe31f80f525b133960eb803c99c71a4432b4ce18826204ca024cdf9f861d222b8c571002d33761aa8ae899b3177c2f3865299af0da486e93cc99ab1874669492982260aec494834099a73324a34402380464c2c0674cd182964062667cf631ef2161476c48c38c0e02ac4614ccb8bfe332a666c6171eb5332e11c90829993102c2038654998f1844a424cc590e64b0a660c049009e11ea65fc207005932f620892f099770a6c14e808299730d9c1b48a40996f181c89d4cb59f9a32ce1b2942e99633ebc4824cad8bee005a161c86d058652ca3d5d0f104f10a0695791b90f5509de13b82810be532ae33a82fc9953035c0e0400181c20002445c45111151b5634286d4900b1bb44024ca78dda4e924d2c5f71349127e310849e869714741a5484786b2211a315c5290c5528462598a10994b1b7c950498981c6262246dc22d11b5078610781e0982f188484748ef86da23ba461c685118512de37a84b6935f38c460b8f1483bf077c4d74ca381ca495a284d37321e2142260bc2c71d8905c6070817097a717c40ea88a8976b1a949014a1b94363b7c783838d1d092dae9938b6b0a3a146c6254b6b98aa147c63345d98bb217841424b2981ca035c70342d584520b52496c92d25252c9e8af88cb204d0b5616a81f096132c247aa48819102538c7084b258cea0c02591c0db01ce37a258dc6df132d037e06f80e11de52c4e09a813b1c392c2622e8e0495f7234ca284aeb9b423a9c2198ea095b742f470d49f193e23bf24bec0e312f927c676485851de126ee4dd89f08013036400449d7869e258a4cbc99713ad2b5ea478efc931f263c77946d380821b4a564c1a324e529be04780ae91ff0e2473942d585aa3fa2451c8a311fe0ec2494c24900590b5649482d4946b) (ReplayFast.packedGroup 6 0x38dc0cd8ef923664a940c084511de23b9c24480470eb21f042138eef24f210a20f6cee1014636b40788adb1c6e050477c8771101e138477e87cd0ece1e543bd84d9222e397408182571de6152c59192a50336440477892370302099c3ac80271a063bbc0f68d051d6a1ef476442579df214fc77d84ef0a22109c8cc825192b637a2051c771101e13843b487830f9a1db43c8875715b638dc3bb80a300ba037406a84df1cf637a429f8197089a3bec2658ef081473bf42048ef901422b6c71b81c11cf6050429f80f911ae09440f78efb045a397476484ef1d6a14440518513058e497c21a825713490946204814101f2235c0f7822d1d923ad4163918102fa09423bbc76d0eae136477c8adb1c6e3bcc2aa854b086605043bb89e6880f037406b8dad233237a206fd1c32561029606f8087086646d405242c98296101c06e80d7185a36b46f4822b02fe068475a8e1b1dce0b2471b4407880e2b6c71b82e703423bac6f48c310f0241bc1758ec924ee09bc0428dad01ea00ec106819498630704617c1351c3530b607280d71de600446f44c2b87ce0fb477892551ddd30a607280dd01ae3bcc6d689f31bd1307e1f783e91dde3bc45e2c3a508d10f7639e876d07ba3fd25d4cbcf178a143c5d4483b8466224a3bac427046208cc770813b045a3ad470d92df0ed21e0c8cc8dad01ba07022f1c5e31ba11b7e31188dd1976194a36bc6b927690c9636b84390b7a16fc39989b306491b5e36b84390e66128c03394e70eea1b9436f8d470a964ea466c81c30a6a21248c646e58d7a1ccc7c246d78e660c9421c85bd0b7e26cc272873308721b9436b8c1f107650dc30f90e10946152c26182dd0512067c29a4c1f887216f42df84a30e6621240bd89b30386539c272854b0f6214d241dc0f1087216fc14f46e580960134372477d81e648aa3bac733064b128c57641b181ca4e120d7ce271b3638b4a528dc4833b10cc0ad4195a0de1e5441d80b482ab0554726819b035e3a6c1c38f3a82ab307c3b9878102aa3a6c1c3812f1e7606c46548e0082ab307c3ba877d033e06540ce8f3b1cce380419281070112055260fd1c51c51305624d85290aa12f862f5831107312e9e1e485a1230d1ea62ff8acb0f5209725c4cd570f7d2d6e147866106aa4d8a41acfcd1f220d2428e94708cb70d2411e88350cb6197c3858d2495ef0ca427e4a798b5a3c5c92592b89107035c072846087b34e3402783d88e530b6497a8c308db30e9c26042d994f21b645f08d7f18660b64616861117110b6636c8be10df20b64a0a8c29069235fc619862721b64e8460f8c2f0c2e14748bf8f5a8db335fc619897b02c24b1c8b58ba716b62bdc9ea86d9185d1c6e82e90e885b32f845ad8c3105b230ac2fb834900de30cc30f8c1514f10b666188b5b17c21c6c617888305b242dc5d342d9986230bc345856717c20d241b2823d057e2bdc3df85ff2a0a525c436886510e250e416c87a71f9a1f543aa825d19660e5c3c78217054e078a38dcb5b0e521c6c619472992f61ca26bfc72b276d30562968f7a971318fc57b471b8c320dac38d8af686af1a4c7da835722e52b2e2ff870094971ad4869851b095a3e9212cc61b04b122363478847861635fa2e6cb2301c244046d6431fa8ee429c97a87330b9a2b3c00b895f07720ecc20a8d47063e429c55f94e70c42181c37b8de501262b34123802d108e02b455e835325a62694565859d196e1eec14f45cd9fa24bd43958fbd12be0ee439994e7082a351c3108607063e429c4468b8b16a22dfc5c68b75171217fc1aa86f70a361ad4256868b0f7e3d6c6f2809310d621942e682471196213c7c885cf005a0a84844814f14960d8c0938928911b257c1d984151a8e0284395831f1fa217ec446835521d2269443688650b3a1e9c7c88cb7051a098411a85d11bca1bdc5a78b5921a62d32446c95f07720ecc39594e7082a351c97a86210c0e0c7c8538fd116ae2e145bd8b970dee37940498247119600b444688290b9e053c5288127255922367d3884716890c7e4af83b9063e14ac60b84150c0e3f9424f84931982070c2a684e7182a1eec041431f863e0c9e97a8a50863f390471f90a7082a351ca73910121de145c5298a270dde0d3c4468a4b148e155c34890e9095a1ad443282c30e9e3e442e78a3f063e0c9c6d34e41882a18ac8808d469c7f3f4452446ff8d161bfa71ec369144d38ce66882869c3f188423f4e1396c62ebc61c92ef1605140e9658e130a05387641583009c274b2c1a5851b150d384613b86529c1b180c2db864c9c1317fc2fe8af88aa7126c2a94d6d8bf2180400b4d559092289a266c4cd1aaa35b2281c34b1511010602085029b0f01046c3433780820cda34dc0410d352c960208b249c0f01048f4438580820e1213bc04104ed0bde02082f6933b01044ce4e0580824b62297c0410a5d11ce02084728123010404847f980821fe26fec041248d37d602091c69bd701049674de7808241fa04dc041013501f6020807c9bcb010496a40938082024a13cc04104f10b8602082e09bbb01048af476580821d926edc04123a1026602080989bb301047f945f3808217ca343c0410d0d375e2ff85fd1605372e1d984369b830da49e04dbd8d5207942c04dbb8bc217a43264db999320f4463a4db5877607aa6d7c23d046e28aa6d5c6af061e)) (q (ReplayFast.packedGroup 6 0x287c35885750a9a136429083d10aff128450a45218a3212b4209806900ce0124025806b00da134c3ff88bf206214822bac06900ce01ac03681c3117d148691f81b48a2706bc512851d0826012402589d1204212b443b88b72062070ca0e84fc897f1cc425f89e5282a22da284c3d1141912fe39881af097e27a44de851f114e012402581c3036a053c0b088ef12b912fe39881af00d2019c035806d099612fc4328f91117e408444f44bfa51a05b4284892109ca44c425f899b28c6287a25fd28d0a12132c027804908f6089425f4509896244c400f806d2291132e024804b038650c225fc14f02da23bc49041af8092013c23d89b9136a06bc4d19415251a08940a7816d11de25520d7c049009e11ec4dc87331362267c28d900912ee06bc26c854d06bf070c44d41af8d5a12844d68fbf10f2208c42e859d0b3e3ea44d3416b803a007c036835f0c1205ac50491a681bf013c7ab80491bfe04cc0c081af1b6e040406f44a1809e0134244c61d232111ce30b863e88ab11547b4446b982e3e044af443583ae0b6a214c39720ba3e62204c50f1a65101e07a80ae87270c2c34586b106921b9c3e8885917c20e5c1cc8be51f2e038c1fb939286ef0c34673435d8b3e4434186c3070e850b8e0e194208593136c94c42c58d52234c34342578c3e01f2116c6c10e41083e748817b1b6507b62ba8686816707b41078bd901660dda107c1ed041e2f6c9db8a5e841f08b45a186f9041e2e7c0f6834906ce297c1bc83611e3908b61078b9f0fae2b72107c1ed016608b45ec825717b62b7452f816120e62f1c82b916b0be22d0c3308bab041e351a116c35d0e1d07be20f93010c4237ac86c41ed95ba398452f82c503da2eac1168b9f03de2f1c1648bd9206a2ee452f81610cc2070c9c08b42859308b41ae8b9e83db07b473042c5845a41dc5cf4257a646297a128c7c710f64652116d075069208b40f78bc714be070c3958bdb03da2eac20890350bfa342c5dc9349168508b60a7872b03de2f1c5ed81ed00ea143c5d541efa82a297a0f6c1ef03da2f1a0f7c73117b2128c56e835503de43a45e6877f041f0d540f790e9179a24f40568b09078207ee27384c083df17fc49e886d10ca1e9c7fc8f9114be07bc5cf81610f962d0c1b4828f046e09cca328b5a83df297c3eb883516864cdc5dc41eda482297a0b5c60d02d60f0a0d5cf8b0e0105662588b24822b1a9401683bb10c103e614780ef846e1ea2052c66d097d028e0518dc88123128c04840a3809642f46e9405b8ace253c08a402387260032008c13d07ee4a62006c00d00223bd409c8e1a802300340518c2f1cf5003656d8e3700b63bd40528e7b001a39740d285510022068c16481de80232b6c71b805b1dea00349398e5c801b029473d8adb1c6e016c77a8ef901f214dc77d84ef001a07bc6f4801103563bac01180ef03821e043bd87b502b20d9c29040238022029473d800d03de008c6f440ef9cf6124c203401180b63bd456d8e37028a03e40528e7b0a6e3bec00681ef1bd2004410680ef1df213bc0a781ed0a12124c23588a1114a29ec77887751dfa0fac203929883df035c67c8ca8801b3be402d8ef501f214dc77d84ef014a39ec56d8e3708a200340f68de9011232a43c0877b089e03fc0ab41ed81de0334010844e801b1144006802395b638dc02d8ef5014a053c07c85371df63be427781ed028a004407781ab0096354409381ef05c60bac17784a1045616644f88023125a376c2bf8ad718f507be05281de83db06ac948802524ba231c0ef400d88a23be402d8ef501f214dc77d84ef029e029473d8adb1c6e37a40dc8089195211743c08ef10ef61e5451081570b060bd4173800d1d92254c0fc40f9814a39ec02d8ef51df22b6c71b8ef30aa203940ce952b1b5a1e1c3ef80f908a207b40d68935223e3bbc21683ed092107b62288145025246cc0149291126903e60528e7b1df23bcca95878120de06746d680e50aa2464c6f48c2b0f12109c8cc40a580b63bd4051c53b1df615147798adb1c6e3be402591171cba13bc70d8103014648dc01388e515b638dc0878ef31df235440528dad03023b9c07c8a5d0d5237d43b540f986a228ca051c1971bd22c8c0448459247a02da02dce1b09b22b6c71b80a30286016c73d854f1852495c08189e680b7028c26c8adb1c6e012c02d8efb0a96207c77e83f701f23be456d8e37222e39748ed810309de499c3b384cb0ef63bc41fd81ed032e09420f6c143246e00a4177889880b72b6c71b80a30066354429f819b0a5e3bcc1f981ed1cba476c08187670ed21ddc3ca8dad05ce48dc01382eb1d92011402d874b2a52083c77e875d1d69016e7648d5100b6173459182670bb246cc95287bd03f611cc75a8d0f13e107b656d8e3703361f0c051cee10146476c72e81ed02360b140be8ee683db028c770803309b22b6c71b8e7b0a9e155497c8c29183e046c00181c125321e14186880a8147136456d8e370ed21e0c0518e7b0a9e30a40e040a39dc2028c6d68771101e138477e876d0f222b6c71b814101e207b412b840911ae07bc106822d1d923ad402282c724be494c2b38eef087e473212bc1ed15b638dc77080a31b5a1dc440784e11dfa1db43ef803309b23544779854b07e6066c88b92371cba00a412b83130e7a254c21482f50aea0be46ec425795b6) (q (ReplayFast.packedGroup 6 0x1ac03686251b1201ac0338849053d007e00e80731982007c01f8529097e287a01fc073003a007c024804f2856107c23394e70b6a00fc4cd89e914021a4480289d4807f14a4660401f99824b242948a24803b01cc00f801d19824b2401f852b116d00fe1b194e70092013ca15841f0c4200fc024804f2856107ca73836322d21a2c233859d0d5a21e441186cd011a21dc43387bf11990236183887710ce405c7cc830b069224bc8a2895c807f27844c590171f7e1c643558910803b01cc964801c806b01cc964401d803e01cc02480a306c601ac036815520be21ec43b88370242037c0d7801d13f612842e0827714190076433882f00e60d8c035806d003a00d425085c0806b219c30b86eb0092028c027804d13a64d6401a89ef0aae43a42fb808d007e3d64769845b1f3609b4486836d026500fe02480a3009e013401f804b01b6115c2298e4f1da23e6c098826d1019007634588370dd601cc02480a3009e0134035806d0b06170413b823f05123d642298d1b009e013400e806b195a07ac00b935d049e1c42144c4570b0a3b4a11fc23f230d09de2cf9489047f115c7b741af80e6007c09080df035e286206fc36320be21dc43388791046185c11f8a1901be27d434885f70d6652144b4836f115d08fe1b1804f009a1ab411f868b19d2167432a9359051a18b43df834911ce44344b0836f115508fe027804d13f6339c886859d26b22832090c073024248945068603047e0dd44e8412180e648941b1905f10ee219c00f81210556281a090c617003e0484457836f12d218fc47541af86c6417c43b8867003e0c1c47584731f6a25a48a280b28243180c1b1905f10f2208c43d8837003e01cc02480a300ce01ac34582770242099c0d7829f0b3a003413594c084ef185c674823f8b3a06ba090c07322060d8c3598603244a159c02480a3009606bc2ce8375230e2174a608457027e39545f2823f1d864a8c7a681210fb611c2090c7730f2a479c090423fa4be46ec3de41af80ce013c026806b0caa350468a8277053d05561b189b1136a45a443b88670921007e1b18073009e013402486bb003e11ec4408f631db23db40aa89ad0b0a21ec43b8ccf105e219c2da89a7259226d489b86910bee15ac216832512ed007e192804f00e6007c024806d035e119c2da83c321c506be3898073035e14d40e18aec835f139416e41559f7e417c4d6413393ae239a091c04d0092188c14540df8942281a039c733091a01cc3988a1880e7123406f80730a561cc445b4073891a04cc03980df0a72048c183804d00960ab43d9830082671cc44da412388aa037c28b81551f7e21e441182bf10f620dc2a08049035e210c42a86d10792048c09e84df10121da408d906d1376035c3238dc682470c8409984df100e1dcc09141af88aa037c15f848d047e150429c804f0092168c2d08289035e0c848bb8dc2835f00fc94c812f027a06ba144c45501be145c0aa8fbf10fe1f5443d87ef0c22150429c804d00920a2407280d708c616146f14289809226241ce83630512452a190c04b0ce238d211fc731110d01ce24680df08aa055439985171f7e21e4411887b0fde1844359854100d2013c01f804900d61cc444389b5128a1a3c1908dab06162f9411f8f9700e6168409988b72532149c441841313c9123606f845502aa1ccc28b8fbf10ee219c2468513099e145c29189bd29ce405c4bd4513891a037c22a81550e66145c7df887710ce184429c85210ea61664291851313c116664d889a31f32482c1a989268a43123406f845502aa1ccc28b8fbf10ee219c2908523099d148606f81550e26148429a94e7112d148624680df08aa055439985171f7e21dc433804f0092519c267c9b109231efc468448d88aa037c28b81551f7e21dc8188879100221ec3f786110d66133c81a84130a420dd425683d1243a48a426b8a4b08ca0fd4083813301b6124424687f68a431ccc4e480df08aa055428b8fbf10ee219c29044cf8e66145c7df887710ce14e426789c90a431efc46a451390ee219c28944cf899e278429388ae899f0dd42ce85171f7e21dc433887b106e526c26785138f7e2362267c52711563ea4905889711220d4c7cc44cd95a63e620aac45501be14e4034806700d601b4398872b0e66289450f84bf13aa055429388be82ab27a44dc8a1f0d16259429a899b02aa0f04260415587a2287c2c1804f00d601b42e08a012936167c2fb883302aa219c93744bf8a2e12fa22ac0df0a2e1154398872b0e6613344dc8a1f144a12fe29194e7097e2752266c7330e6212844d68a07141a148ca73868b13ba2714609898685571a2c15544bf933640244f4445581be1cc439587330942145c50a8a07141a5184345887710ce0aae80888e6847f01a40278049009601ac15f830b064238ec71c84571b9906be0278049009639446e784571c91037e3958731097e144c0d780df13aa147481a82d9047e176c2a68d3509b2272434586ad28c221e443b882310ce1b3c365859d1f5227041c890e8847f070c44f40df8e6212fc28981af08261bb4027804d0092012c28c84ad0bc6115428785210c2e408435a8877206248a408385990a8e382c2678dff1af63b3c06f8089099a1bec37e834906aa0d4c4268f9b03960aac136823e8b330124027804b0bc6176c59490668a431cc40d784bf0e66) (ReplayFast.packedGroup 6 0x3dd439989b0809300fc00d801d0936002400c84850c2e408443d87ef00924a34026840f206a012c22f404d80120124946803f003a128c00c84850099012600c803f0036007425184850a6e012444b8527009b25fc209921d0942261a024c019204221ec3f78617003a126c24285fd081e40d422f80490097128406f4049803250549058072807f006c00e84a3093600644cf8729206a26f4a0a889e8037007424d92f5003226d4024801b007d012628f89d0807f007425192f51326126c4da840f0032185c242871510f61fbc22f89d10942012a00dc6b513a1002697a803f0012013400d814f0032013c4cf851d0092058444f404f8036053c00c89bd099605b411280488037007424989d10036143c16c404d803a126c026816102da00240a780190e26007428188b7009e268c28784a312ed013e00c902110ee40c40279229114d013e00e8413081e128c4bf404d807e0134265804f116e00fc2658019044a053c4778894809f3f44026c019029e007424d8d8b009d00fe0a780190a2e00fc295816302c20134024804f809e0d9c47789e500ce26d2027c95d19e62552026c03f02c206a40b1852b003a14f428b814f00321a8c817804d009e0da41b388fb06fa1c2417d404f809e268c4ae892f29762362027d411009e2554033c8132739013e8b6913f118901364de8959133e24ac46a89c10826185c15183450aae17ec50b403f807e0022025c509136901264ac88ef13a100fe00e853d00321c4c034806700d601b40248a0b114e419445b850f112e124c29a4009801200fc2938048807f00240a78019007e229c2958161134625744de8367297201d201fc01d001214dc29e804b003a002429e852b0352058400c803f00320d9c7a240498a2e053c00c816d112a0d9c47788b7009221cc43f91690d01012689f888880373f444de4009803a00240df801b0092064c2a285490097023444f4049809e0124025820f1c463d0c7228f391bee021406a8101025a134422e919f016d006e004817d0032006c0b1816106c61c4c027804d06d20d9c0aa895d090600fe4aa8b5312b1006e1b48367111e3d9c44a400980321c4c00d800906c60da409940098036053c00c871300d2019c027804d0092012c035806d007e229c0b6889501460e047bf81bb115a23bc76a8e591c1e3d7c752871d0b0a22dc097800910ee3dcc77b8fad0c7a45b418188908147013c0258f431c8a473c79c403f8036227c00c801d0d6a12b41d7849b1135006e00c801d2652058c0b08363003625744ac86b5095a0ebc24d89548037058c0a7801b25ea21cc43887c90e7e006400e804f0092437c251803f13ca25fc2fe9214807f13e401f401ba6520d8c00d8075a27e236201fc0751369006e00c801b227e235200dc6b509ed006600e806900ce0124025806b00da006400d853d0a922754051899b007e22fc2659329036a27a41b1814f02c2104425684fb12e6206439f887310de45b48b0894d02d62892051c4a3003900fe00d8019133600fc4f4850f0e62289201fc019003a14f4034806b00ce01b400d84cb117d006e3958019807e4edc11680a30036006442581788147028c091c6c12119028e00e84a30a7e019c00c8166807f048c00e806900ce013c024804b00d601b4051803f0aea04c429b8f711cae3d74751812f01ae070445f87830a56149c82987d9137227a44ea850f078e0f2c4cd92af076a1a5421f8f4e826315d401f801d00d2019c024804b00d601b42a789d509ca22fc50f84cb036a1a2c4f4814f095a21a4251899a82470074251899b007e1364034806700d601b44ea808d0a1e27a4a0a88be81bf27741e889a2811b013c0258cf480e7224444f83531a2d00d60b0850c803b01cc00e803501be24940278049011a26e41b4890104fa0df46f3836712a9037e00e80731e7e00d4712804f1e7a0f9c02480a301b6037c3fb848e81bf012c94d8e46811b50ac13e86830c42194c033806b053d00d600e808d06fa09f46f380730092028c0278131024600d445b896d276e0d9c06f408d809e01cc00e8049014604c4046826f024600d448c4123803a01cc04680490146013c098826f0246223c424813282474edc04680490146013c098826f1102145c0e1852727f6053c0b08155024608d40cf895d12e6248481a946b12a1067e374836713aa27a447a8413245217fc40a935d0afd055648e836711f504ce034806700d601b445f888f04fa0df46f38367112904c679f84571e79048628c84ad09a5007e11b8614803b01cc00e804f0092145c440847b06be154200ec01d003e037c0398035276e22da06fc073007f4b24512401f803a01a4033806b00da037c45f80df007e007c039804901460d8c30f86b90e4e226c0468121069222ac2fb869102624344183884906c60134025888f06020a840d54131809a0124146826b1c66223a090c84b1129037e03993b7007e007c00e89b906f201cc0468049009e22040cf9119137e06a4051804b123a09b41b789730692037c02786bb142a184c02480a3009a115c22d8289102e1a247b7408d8092028c027804d1da2115c769403f803a00fc034806700d601b445f804f00e6012400e801f007e26e4440819f0352012403989b9009e44644df804b011a037e72790671cd102360248073137e028c02584571caa419c735403f80e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1641738d5f00ae34e4010855d0ab2014c3f187e50f3a1dc40fc81fd0422099c1378d45198603b4888806080b3015c69c80031ad615742ac8d53042607e43cb87d900be01646b0405f9aa6015c69c82130aba15640fc87970f1a336c0478d2b1a06000c6b5879f103a017c24e8d70811f15742ab82c703c5018e118806a80b3156c2ab891480af0bd46af82eb1aa60be417980031ad6340c02b883900b2358402f8d71044e10141c4838b1a8a344c0a080f70035017e2ac85570d92087c1fb85aa80b3000c1758d0319b6354c6b5855b0aae0fbc1db87e30fca1e4c3b888df249634aa02bccdb1aa632842ab87690f1a237c69581cd05be1a94343802d19b635ac8ed8d01222e023c0c640538ab6155c1db404f8446013a001cca100be344c00184bd097637d417880531aa5000e02f8d1319b615742ac8d61019a000c17581191a72042c0fc87970ed24be407f844e80073584001805f1a26336c2ae85591aa6018c02c866d0cea015c69c82fd03f21e5c3b4927d1592340202ccd610006017c6898ca100b1018e6508213043e085c69c8d711a560bcc17c81ec8007017c68981450042156c2ab810f089e04646a98003041a018c10d83b71a8a1f6409887832a56359a001c10f089e046425986790d0a19cc02f8d1319b600cc0a280210ab6155c08d83b70fb21f943b8927d25f2340400181a10e8a035c661411b8aba0fb41f883e51ace35c46b1807312de47046a2858f198634e4a61826b03ea340208cc0cd00be344c66d855d0ab615642ab82e705d6357c69c810b03f21e5c3cc87690fb21d7c93e92f9076e3404003805d034249dc661410b8422351436e8d72819b336c010855d0ab615642ab82bf1a060bac69c811b0ece1db43ca87e103f2018c1db405f994203346b880051a8a042c3f2805f1ac212f425d8df505e2354c1c48d5e8217046466d40cd819a336c0858d6100be1f9408cc7710232445c6804119804246fa085cca10aba156425e84bb1bea354c10f81f91a720bcc17c8686819b336c01087970ed2445c030d1bf1a01017e2ad855713be15146b3405985e2014a02bc2f500a70e2c6af40218042344c09a8cda804300846b5813919b500860108cef025a336a010c05900be15742ac8021031e06640cb8d011abe330c04480531a7207e408c927680a70bac030402180ae014c02f855d0ab615640108cc3246e03fc0858d0119b6022409b87371aa61e5c17581f91a7100860758021246d01866a9813719b50086030805f025615742ad85590052008406580cd04ce336c22881371aa60bac1778d3903ee1e7c3f383d31ac60ff441d889888f7167495c447183ae352a233c37100da3eca01fd08b007e4a32097d299027a04bc84d43ff8ac247547bf862707fd118e1b38239068e4f3a22dc35317ca443c7cc4455822600720b7c16102dd114e25183251b0650da21fc38904b9106e6fe8563048645ac311836d083605949f1801c8117041408184fa801f022c00743e7882a1fe21e5c51914cd0f26309935d046a34f21e1c68b205a404217bd2f516ae0f0c3458abf202221ac1f38b590e560bdc7ec8a4085ef208c40083e716b21cac37983c325ea2d5c34583cb0d522d3435884d909ce1b3c42e83070792167425586850cf2217c9db82db05ee38721f3c3c325ea2d5c3458b4d0d622904a0a8b4f18262d2418f8b4b157e44b487b43cb87962d64395861f0e4629021e5c3c3166a0c2c3478b4d07962d3c7e883e7169651e45a4851f28c233a487e887b0b3a2d4441b949b12c61b0ca4a841fa23e4afa1f3c3cb169e0f0c5a68fd11696147ca30887710ce4bd42668b5687970f2c97a8b5687972d3428d83c3166a0c2c34786b106a640145a4831f28f233a432b859d0bee3ea45a843c987860c2c3b28b3487872d541e18c0b16ad0f0e5aa83c3169a0f245a58b59204221dc43383cb09922cd21e5c69306a61c042fe832516910f265aa8a410a56070c27287330a9d0f0e36b8a40876b0d9c53843b1855a1aa494e82f6875f08cc01d437d8d5e30fa11dc08b047a08ec00740158c3a129c00a435f881a48fa190c34f04721ea218ec3790386126c295932120fa0574102414799a2051ca7043038cbe19641a3921e819f145c1a18f5a8133026406781ad08f10b1694a8d768013002416242fb801233f208ac00902290b7600486de840b002410242d98012383215cc0091b21051e004814685570024688428b80122c22144c0090d3509f600485b684ef0024280426d801212da127c009197508fe00488c2844b0024494420f80122f4a0ddc00915f506be0048b26835700241d8419f8012283a0c9c009114505e600489b282eb00242bc416b8012183a0b1c009093105560048936826700244184131801221f201cc009007100160048004822300249004101801223f206fc00911f1035600488f68147002415c409d801212e2046c0090f5d021600488dc8107002446940758012233a039c009013901b600488ca80d7002441f406980120442033c0090639013e00488ba809b0024279404b801222ca024c009115100fe0048174805b002444e401d801200b200dc0090105006685e8e2a8013006400e849b007e002428d82250a3e50544d14009807e006c00e84a3093600240248977009614f429b808d1136143c29389a280974a344d1850f2012) (ReplayFast.packedGroup 6 0x1474674418f904e1ff20b8c5590c221acc1c78824828b50642294141a75a29d209fc3b9098d04e60b68442826b181c9994133972a2e1c5b18b7d20122e5a095cda9157504a680580c11b51046e394851b14f50466219828080cf019c08c843880cf1b9427287330aaa12a42538066823316f42df8178821f0f5c3dd8178821b28f4519851b1461042e025833e820717ec67140ff8d6a12b489488650e0a170c2e4911481eb0c1c36840f18e56424a075c72b286d034e1188605053d0166424852d14a214b442480eb095201642ab8559155a2acc3dd829f27dd016628b852d10962a7406986c1293a0d8c30f8059150503ae2968a9d01a61b04a4e83630c3e145c4258a8301d6016651d828f14e608f430d84110dda3f8451d86011a461e8c13093d30f5a1fac80681f300b210cc22f83c507a2166c55940eb8aae1564a0d40d38a5a14a454840cb86c22b4c00040b78b364bf42cb40a78d520b84681408f8dea07ba043c34928e101ce159823e80a31a9402840658d1a3df2030c72b1829017620b921080b719bc21e40598dda347a02bc67f13390156303844480a72eb45f4884516c101461df827d1f8d00a67848f410d923d22013c66d1955002e7898d851ee1001e0e98d7c8003388400090bd1c850006014800b1d1e009c02881c11c421e0c3b4878120de00040058e8f24ae49f40038e63016e0ba46f940518016042c747402781ca3ca406e80d7004e36c40538df28003002c000854f00160144939818680a3002c7478e21026a11440008f3500a2068c0d08f1d1be6035c22c845d1e523c941fd83e119521e04837854f24ae001c0c6927701ea3b34101894880a3002c7478e2108a2398c08180511c42398c081800b1d1e328c7944051804e495a014c00b0002153a013cd7501c6037406b8ee71b6237cc8cc8d3f0876110413c400b80163cbc0008f35222e398c0e192370052043c71080271e66476c3b887cd1a0e109c28840278002152c005c1c31e66000479a91171cc613bc2a28f29028235d491b83b101fe0434087850709ca002c78f8ddb05de27e4782400b80023cd427783ed085a002a000c0010a76000402980271b620384075402780a601440138f2480a300040a0819b254a04a46f9802901b6034a013c0511e3e00040138f0500b2398c7108f2f1e6604fc3ac80ea80a300040cd80271e0a01640298e631c42040c79780511dce476c3b8880f028214fc79480db09c237cc79b84050d2d0146710805100ba34340738df31e52019423693da80a73cbc0298db100b2398c7108103004e3c1409f80551e4a011c1f4874b0436085c0478ee71d763c7c02d82d480ab01647318103000203c40138f05027e0504952805706261d2c106821f11263cda029c0271e0a3cbc09f80591cc600040a0819b00aa3c9402b8129005203fc71084691e52014c2178f1f00c2023c3a54055804e3c14797813f07d200c402380550e7a1db402c8e63237e388202ac0591cc6021c0138f050002050410d821f011e3b9c79b805500e63ca2013c2eb1d9a0b9c78e80271be60164731826f000204640658e21032a1d9c8ed853b1e5d046606d80eb8a7e3ca2065c001033635d429786a90282085479b8d932515016688b8000804f00040cd80eb1aea14bc35491171cc648dc01380cb1c420bac1338ecd0a763cbc8ed87670f2a1ef40f48eba80ab0e8478f40019d1e04ac792800129a60b9c7318f1d00aa04cc6f98059021704d47104059891609bc02c40559d1e0004a698e6305ce3c740958f2502323cbc09e81c10f0241bc02a8df3011249dc02c405588ea06b48d98182800304ac7928e8f02323c1409d810b1e5e015c09c8475035a495422691b31e3e3ca46d8811b00aa000209cc12b1e4a042c79780571d1e0464189811a82173a3c782813b02563c9408c8145034a042c73181c10f021e148378133062637cc044919308a2288494880290b263c7493b85371d9a3ca42c789411e6d04ce1fe81ad24c200a4227412d872a0032095c12b034a398c71081031d1e046492b412b9e5e0fa474780470232388408d94d3176e398a08dce2102363cba047cf05042e023a08dce8f00663c1409e83dd1e0a084c76682f50de1023e0478eba8233039406e80d71e5236c44f98df2821700cc710405787e6015c069c4691e510336083804301ca47f2047cf050426087c76688751e6d0186023831324aa3c9202fd2dd126501661758ecc80af0fa41f78f25074a3c7a029c171237d00ee4839280804300ac6da400399b6000c85e8cee8007008402b8d3900b2050c1738d5f00a63584001820d042a08446b88d4500d603dc07680f31a26330c657826f0eb5000e66d803300a6358402c814300ae34e402280031ad600842ae855b0ab207e43cf87950f3a1f9c02f822b00c2351401d8d6707e647c43a38caf01a6039406d89831a26330c6b18197236611441e9403b880203ec01d406180b2017c115855d0ab2015c69c81f90f2a336c01980531ac20b9c6af8045000635ac01087391ace100446b838d1a25017e2ae855900ae34e40fc87970f1a014c6b080590286000c6b585571a56078402f83f307ee359c6b88073046635144b58253195d017e2ae855900ae34e40fc855700b21e7c40e879d19b600cc0298d6102860114010874701a604cc2d48d7080a7336c0018d6b07de)) (q (ReplayFast.packedGroup 6 0x8fc2d8824e84bb16bc37141f181f22f2c1ac9077155103e6590843b06a60afc144886d10d621943d387b91f9a03e4604836104720c6c938800319022e1c55481f1019508ae11c85ff06a610fc3fa41f1a742321c21d831d18b20a14309872d186d0746050930e81f30a2443587b910da1e9c07c8b8725de074464040f99ece0d645e58b21051221b43d38f6706b22f2c590828910d61ee40f88c8703a210ec64092d301f2322a0f8c24320ae02520e8cb210876074464587bf10d6208c0f88c6b0d622f942ce92dc83e32c8421d8c8b0f7e21ac411830b0bfe0d4c34982bf03ae492c16582a10cca3e5c26c81f11a922e1c1b691e105f907c615f822b1262415c55441d196420afc144803d04ba07449258b870d7a0ad4121916b05fa0c1482b87c281f32c84144886b0f7221947e6886d0f4e10ec640831b01f207c4604431b83ba0d4c11c921710361fd2144cfb5087507c643687a704ba2e1c985916b02d20a220e8c86d0f4e09741b68b8681f32c8464081dd08760d4c34982bf03e2492c0e8831b06c6171c604836d01f22e1a2e3c43b0d264e4212ec43b0bfe0d4c14792ef046e3204672825c88173f4493190a12525052e205814b003517061a48cdc837707940dd45bf85a606320f4d2f503d104a697a812882574bd409545bda5ea43e2099d2f50265016697a805880a74bd402945b7a5ea2ea22d5d2f51a6116a697a8db88b474bd483045a1a5ea2b4a2cdd2f50e0d166697a950c8b274bd4a87458fa5ea50f22c2d2f5285115fe97a917c8af34bd48794575a5ea3ef22b5d2f52015158e97a88b48abb4bd4458455ba5ea24fa2a4d2f5128514be97a8a228a5b4bd44894529a5ea325a292d2f5122d148e97a89908a434bd45c24513a5ea2e3a288d2f51689143697a8a9c8a134bd45bd4507a5ea273a282d2f51395140697a8bf489f74bd462644f9a5ea2a4227bd2f5177513ce97a8c9289df4bd459744e1a5ea310226fd2f518bd134697a8c74899f4bd455b44cda5ea3062265d2f517fd12fe97a8ba0897b4bd464444b9a5ea2a9a25bd2f5180d128697a8c68893b4bd46424499a5ea29ca249d2f51565124697a8c98891f4bd45c9448da5ea327a241d2f518b911d697a8b6e88db4bd45cb4469a5ea31c2233d2f518f1117697a8c1c88a74bd464e444fa5ea318a226d2f51889111697a8b3288874bd44784441a5ea23b221ed2f518ad10ee97a8c8c86c34bd41b04439a5ea2f72219d2f514c1106e97a8bc0882f4bd45e443fda5ea2b7a1fdd2f517a90fce97a8c2687e34bd45b043efa5ea2a0a1f4d2f518690f9697a8bac87c34bd45f443dfa5ea30f21eed2f513190f4e97a8b00876f4bd456743a1a5ea2c7a1cad2f5162d0e4697a8b0c871f4bd451d438da5ea2bc21c3d2f516550e0e97a8c7e86274bd455642f9a5ea2e2a179d2f518b50bc697a8bce85df4bd460742bda5ea27da13bd2f5191d013602682bb04ee0d042118425057a0072175d2f515750ba697a933a85cf0a8c374887910ee213c43391268263153c098855081e3128c30f80eb046203c212bc52504ad0b867e88aa485bb1aa401684c681974bd406541358c4650dc14d84a30c0e130409a84e705b90a1e0b7841a850b0f047d48fb70c461914323844713fa492c143935505090b7e2fd80651ab6215a16bc36714c90b562ea8af6858f186406b41eb8c02007a021c0470086135a0e6c383039a07ac1c583951dc50a665478a391502118c5384141997205020d6c2bb035a0d02140c5590c221cba13cc59d0b3e3672137c6eb1f2245343a7425b8b4e169449d42539c0e09049f1423fa6ae2e1a117c36706d20bda102c6231c21078ea0a8b1c82b707747d3936704b5055e5138f671455035e1a386ad202a21dc7d6832b054e44fc08494d110f63fe48d8926d10ae0c0c5f087a3235a0a3c8c2885b1a6e022418780d703821e043c1906f0ef61e348c9815708c61c2c0ad85fb03c6096a0dec3790c5e032499081bd0a92049c1028d4c844f0c2c675409d813a05dc28242219b3a0bda0d0c51d0341087e99b831e842f404c38c421585862aba101ca710cb6212452741fd805a03520fcc0d9053107de40883de83eb0d2434586ef0b8e3f5493741eda23e48842ca41eb860e0d0c1c8838283d30c2c5e441cd870639fc1c3838d1db5068e36d928a8343329c43d8fbe828f0734110882b27de07aa09cc14f11dd03ee31886390be501060f380510035008e0208555055e010407d8655123e33247f48cd11fde04e437b91631ece029c1b782e5097612cc25885510a6a18844af86a7232249840a380230001051e0068ea71d423a5c7378ddf085a280a09cc04101f6195458d915681f70abca2880fb067e090c3be818281f70abc7f480fb029651440208169031a1df499c8135049d03ee2aa8041855e068c0f68139258e051c0d086370c8603ec19f854f008207ba0d0c147027207d44cb414782720abc2538179034207a419f94e1028e0b5a09cc53d0c9615240fa907703da255c24d81390a0507d625484a7033107be24d853483db1b0415786a90dee119c34341e98fe608ac7f440fb855e03ec0d08cb083c32cc41478b94835b092400e41a3855e3fa40a59451045602120d0c22f11c5066e07d922a83330c5418b801a80f701ec53741978c0e0f047d48bb51b7a1914055802c832b) (ReplayFast.packedGroup 6 0x2cb4411868b06760a2457980cb055a196c98a8ad08513415c0b7828929ae3342262c36d098a134419d941501ea1a2c0e193ff16062c64a108965161d1346262833b09a2070ca0a8b11014e508443292bd160d1346009833b09a2070c9ff94210e5240d458244d18d161d8c0e193ff0a9e50842a884d909ce2bd424280850fda1eec57e44c580260db419d8b31282a2c7458a851b01fe070c9ff850f15fd0dc643b886721d2005c1b8901705162bfa1b8c51b16290db66bf833a814f004c87480170516382493780a686ab02b4678428b87822fc40fd80ad05150d4e395861f24721674a1b80f1002626941d9813527662fc219dc157147a187c0338a390d160cec516807300261cac15980f101d60d8c146827f0c5628bc19f8cad002e346c2ab90d110da0c2c6aa8a29277236bc385433f9f6e0f0409a877d17e10cee19d806714710cee0ab8a3d002628c4039872b0d16511c05c8a2e82af1c4c0098a310d6a0cec516833f146604340ab8a390d160d4c51786170cae32b47d4943f0b3a0dd451b4353867e28cc51880130e2604340ab8a39067628b48538415195a005c7ad94730c3228ac6fe8a26867f0cec516833f0a2e44c219fc33f14520404515833b145a106448588ee867f0cec5168a310dc24814515433b94621ad400985fd067e12c419d8fb9145228bc6cc83498d261a7a19fca310e2628cc086850f01fd0cee2fe80130962482c7dc84e5145e36646668a3882af146c07f850f064a28b2039c22d00e6029e0338b1c80e71cac4248ac705660dc4574823d0d823f4c583836300261ba406582ad0eca12ac58886b103ea199c0108af91c124f5c7cc40218c3e1cac37984a301e203ac849829f01a603cc369401380e60d540108013068641dc519402180260d0c83b802106aa029c1598a3c814f004c010835506e228f2010c4c50026008435a86ad06d9008600980a702c20d541a4834300424f340ab40218026029c0b0835306aa28a400980a7029e05840b484c500e60d541a18f671c7a0abc43c882310f620bc3898343228a260410e8307021a405c82d86fd0df6008426c84e30d9e06640bc8aff015a0632010c1d70d52130415583b3004206ec2b840a780260d0c15a833f06760d0c009907706aa0d4c514801306861bdc03680a6898b0d0c85d84c506a60d5451444c580260d0c83b43f995b2143c56a416582ca061a011c5390a76008a039c01306860232009c01306920d5457985a10686134437e86fb098a143c07c806709462bbc3148ae700e6146c7f49451060e075c0e78ae50c2e5184674887b10f2167441788231f521b3c00b84d907f1073e251807328a226043038621214e4d0490991a7015a0ef40e7801b09ce016a268c01306920d5457985a109922bbc5739139098b2ba4a0a8a2a80270d541a484c501f2004c51544c586aa0d241168ae906920d5457384c50a322b94299859a898b168480484c9231103be34580ee8307026c0c1447b8e5602e2115cfb510da21ac43287a70f723f341159216887f16d42624435a1d2443c03243f9a84613021f0cfb501650efe2688b15077e31dc1b68bfd0c7e13441b68bfd077e31dc58a87d716f2185c3088c4b18de189c54d43bf8e564edc54d436d9536070c0b094c700e231dc268836d16f22a6c5df905728b22c542f88c670cc2541439480a11a8d0db67ff8a9a86371a9453c42b38e562492144ccd120a236ea103c4e7049d05661ac8022829b23843a140f994ca05640ba80f9029a2faa0acc15901f22fac10382838d6a1ca20acc1750dea0f84345869317ce05645cc420787c203e45f582830e2a21dc433901115c50536394851f029905d65f180f917d60f840338be70d5a1a2c0ba8a65040e0a0c32b85ff15c50a0e07c8beb0c2e18643088bdf1a5e0bda11fc6ad10d621e4895926e840f03e45f5851b0e5105d61f0835515c505361418bde82270acc08940f99afe299207ac43b01f22f2c0f88c09069203d40ba8c8b055a31ac358814d190243a4435886510463f341ae8377190e167430e87bb0d86475495f8597047e081c9b5814f0512062c1fc945319e20b2e07993bc8513130416e854709ce26ac481414d82ea322c07c8bcb18d61ac421d868b16421efc435882304ba0534479912509810976354898526264ae20a6c0f502ea0efc645843b01f22f2c59087bf10da1e9c0f88c090472065c6eb83490d52075c0f385771a92098c0bc8b87014216fc3118fc50a8602140a68125155105d639980f596420974146828f170e188c0ba8c8b0512193c11f86031902167c07a428981f22f2c21d8b2102ea322c3df886b10461a2c12e828f170e0ab42ce80f519024e8464386af0d961b3426c830709824a8c16d40f581f22f2c21d81f118120d24590817519161efc435882310da20bc34585ff055a26942b683b303ae130416d84d901e905d607c8bcb08762c8412e828f170e188c15686bd06321b8c0ba859d0595097612e8c8701f22f2c156843b0512322c18c86e30b3a16d4165c74319010a260f88c0901f22f2c354843b0d161efc357832110d6075c4118289060e4434366847b19010a2621d868b03e2302419081d701f20b6c5e5425d81f22f2c15681f1181210ec12e8c8b0f7e003443887d505121a2c21a83208513160c21d81f118120d2407c8bcb060e0c5c1cb8365170e))) (q (q (ReplayFast.packedGroup 6 0x21dc43387bf02ad08162678aa504f62a043038257094610640478ab9040a367c43b886721d241e4555427b954a08b410280011572133c2fe8427281201f414c8617099e0d6405983bf1b2e3482102c013099d015602a8447075603cc0fd89ec828b336483c814483c70dec15941d3a8f60e3a0dec3d10925037e069923880b31cac02c884b0931016619180df0e5608b436080590971037e15983630a1a1cac24c861f0de60c9430384a301e2095ca1b9239097209fc06f84ad0c56145c38f807d08260e3c2cd82390e76053c0ba8135040a09ec1d5847682eb037c069829f0a7602b40c2405980b2527a0b7cea90a7214dc29d8ea0824701f487e8aa9153e12b47d4859d0a060f0455a83d110c6027626c84c080fb13e40338a8f0d1601f426c8a870d62027453b80131f3221ac41186cb0b3a048c0b786551a121cac29c908b1526304c544416f824601f426c84f900ce2a3c345809d14ee004c7cc886b10462a1c3588f9714b221947c884e309ce093c522833b279a541454980a10e561d9425d8938824701f426c84f900ce2a3c345809d14ee004c7cc886b10462a1c35886cb0b3a21947c884e70a6e150c0428123045a422c5499401279a0a6c522409d89f2004c30384a300ce2a3c03e8a870d62138c27384d909f2027454981d3279a291431182c5049e14e432891310b3a140c42e8823047d027627c872b0c3e03ac19f8353151501f627c809d14ee01f439582b30c3e03aca358363051a0cfc0df8a8b00261c6c1cd407d813a29dc27c8067151e1a2c54986ad02ea06f49e68a450c46090c03e801303c63ea468d88650a0605ba0f1c09d14ee2a4c0338a8f0d5a06f49e68a45058a13e400981750b3a191c0f18bf1236643ea0f1c4f907660f040f142c589f2004c311813524720ecc1e0859d03c7269454541bd80ce2a3c0de81d390ee219c27c868b159628ba0dec01309f105d654984f914ce05d452287d7145d05d60338a8f0d5a027453b84f906ce19740fa82a314b205d443b863502ad05d63548d1d20864bfc546409d950e13e42fe8067151e1a2c35881750e562a4c0098c130e022a244328f91279a29140b785172606027497f8a67198e2a320bac123058a2a4c0338a8f09f217f4345801300021c04432816f0a2e153c0be928c824713e40338a8f0d162a2480285170246140a0b7cf911f9a3efca379471151a291404a8a66816f4d947cb40a7a79a43dc522407380ce0db419d81c3014e004c598868b02de128c14580171a3621ac41180730a9a136427184e7163210d43588b2d0d961b0c3dd859d257e0d5400d40738026029c598868b06e205bc1458d1b10ca41a4435882310da20dc00b8557195a181c25180ab0676070c03985170a5614e45878b190826526c35884ad24522cb40a7861d02ea2b843548d1d030a016c8f082ab03a602da0bac61d16620cec38b8be515e6167481394530f7617c48f780f31b0d05be0538b310d1601cc581816f0a2e401458c416f814e2c640538b310026375c937886520d221ac41180731606104428783710d160cec0e186b104163eec0a78b0f0936153426c8cff0d9e3e5c2ce830715c20ab40de82db030a03363be919925c501ce053833b00e6505407a40a78676029c066806703c50336053816f10ca3e44066902100ce2c52066c0a702de21947c8833b0386033430c90d3162a1ccca108b0482df004c874801702de0a2c2048afe82df1af421f40cd80ce2c2c18e8acc814f0cec00986ad098a029c06688651f223f3487b93cd02ea0e1410f851b1586021c0b78ae482eb1ab487b868b02ea1d8c1c2cb05063a2b120bacaf5063a2b02066c4c5014e1a2c0098f9924de149c2e187290a3608fc41180cd09a215c457a40cd8d8a131405380131f32149c19d87290a3649bc2e484ad0b86434c43b903109fa053c43f87d50d16171435686e9047e213c411880122e2346c0e1837109b206bc0ba836705460fe4260914b04ba061433784b5019a07948cc83850a56012470f40cd8e52232457a80cd15fa1b0c2d6841e835f1a948f081ae8a4f004c345828b1a35033626e84db0d5a0f4490e83751b56135c06686c90731134619d81c3002614ac24d831d0a4e1534268926e8a4f1ab419d886b10ca208c7c88f97279a405455e92c7045d134665690a7002645c465685fd06760c7424d852b0d5a1a2c5608369279a139c42388790e520fe44118a4b078a09749888040898b505419d40a78d5a0cec00980a71c1249bc4328f91279a2b1c5889021063a2c1a053c6ad0d160cec053828b10ca32b47c893cd158e087c0b78b07290e2ba21b8c4d10676131429585270a2e004c1b885330b2e2c2c57a911d1609165e00984c50a2e0cec293852b09a20dc429981c30c2e40d42098aff0e521a2c11f94611eb6208c43d8cad0fde15c426c8555090a487422f8afd078a16b48f092be8ae31ab430b8a4b0d960f141e8859d27d62bf2299cb1d160e3824666437186761344262852b0a4e145c0098371163a14cc583437189a20cec262852b0a2e004c1b88b15160a14ce30b853286e30cec25184d1098a14ac28b801306e22c2c1458017051251cc57243718d6a43dc30b83710a673d6c1458cac89a3131419d852b0a4e0db40098b3101ea2c3c58c868b0d6225940e18b03094651ac26c828b195a005c68d843510d6) (ReplayFast.packedGroup 6 0x10da027c50f0822459443290691c5e022c43687e92896400c84e4033837e019c017828d0026000403181570a1e45942088e2f10da219443887e920d21f54045839f073604dc1b182b301fe0c2c0198f7128961b247bb86490a96145c804909c806738bc01980050a8a06047bb8f6b127236fc1fa840301c2045c02787692a523b5a031c0130002128c07b81c50302351c5f880631a29055e009800100ce2a04009828d037e055c43887d5073e0e6c185836314ae0acc1ac82d71509055e03380b7150103fe55c80131b2e0efc07f8aa502ae367c43b886721d22aac87e8a810bfa1c0434980b302020a620abc3bf1b2e0b8407fc0130a36055c07f850f1502181c1458aab0bee1a4487480a50cae21b43108415267e174441787a70142337c51c41578946126c540903500f903c6052801300fa008493788651f222a7c068c51d28c1029603e841309d6004c01086e9111612b403380a524de1ac4804886d10d6219441b90691f2248a487b814f150a0a2c557949b156a034453a865b121e294c5318f7f25fe1aa41d6813e81a32abc51e947b019f45ac52940a5804213ac4458ab90d6a40d430b8a810cae0a2c3488aaa8043019c39580a500e200bc06785192012008407c828b06a629b2010c0670e5600bc0528071019e146480484ad0d620acc1b1865b03ea0a840f18a430d820082067ca690cb6212452340a580ce1cac0178071040501562fb85fd0b862a14557943f024500fe36284eb005e1cac02a82eb1fa200fc2fa85fd0bee2a140528aae816f1efc03940a589460f04a494055a9b21b14275802f00aa143401f808d8bfe0cea02ac07d204221ec43b883710ce023405b80a500aa0c9a05bc07d0d8a13ac01785f50c0600fc189832729360254249408d816e02341ac80b9871e4f5421940b780fa408443b886700ab1efc19d403f80261a2c380886d00fa1cac258803f00aa43f43528a85081e180c3748ddd0d862ad49ae80a514a608dc19d40a582ee379a02ac07d00aa1cac436883700fa2a7ca4d8ab50f4e346404a8a6314a64bbc19d403f80261a2c38088651f2201f4356861720424f34a3091230a2e0d8c845803f0bbe179c2128253148d01564328f910e562abc8108a96809b00bc009872b1552013403e861700aa140c7ad404d809a01562ff8a32809b00bc3958aa90d5a004c345870110ca3e449e68a49093636947b3916b1f7e145c0be80130d161c0443588230e562aa43568359016e2972017c205005e00542fe804d00fa3f4402a80b9155217f434580130e0221947c88001152a1ac424d93cd149236948b58fbf0a2e501a02aca950d62126c3458a6b00261c0443280b91f223f345548087290a145c3088551021e2a8a026c02f002a17f4102868b009a2a54358805514d60294a438aa8814b29ac3458849149217f40098d2329450156102802f002a013402a884b155101562fe861706960152026c5fd009a185c0528fc1019e0232052c6170bfa029430b86ad0bfa1a2ca428a68809b01341168a9e809b08b40688013000203c425485fd0d16004c38088710faa21ac41188b9117a1ac42588fc102da0d6429f840b147a142c026932d04ca0d8c21483c312fa0e645f08295059103c62fe868b01a2004c380886b1046000435884b102da0d64285932d1f423452068c22d01a103ae1a78cca81a329d420785fd0d16004c3808865147a032c6ad8d191569029628f8054811f004c000405580263d6a00ac02f040a12e47e8850d00b20bac03e8617204221ec00a85df0c060e3c18985571dfe208424c401580aa1874286805905d601f48108879104621ec3f788770c2e103c2de86f50d5a1bac2138015011e0c4c2ab85f90d1a3e6c11a85f308460e9c1ed80a50c9a194c2ce87ab0d96220426c84ff1b01029602c82eb0c2e1bac2ab902110ee103c2fc8f9b10f2208c43d87ef105e15742b184850952117c23083c7014a1a34356859d0c9233a43659413001a086c26e824d04d207e2052d401257e4d6405284e713d9023e02c82eb0c2e48942d6848508be0f149f540558a1a0164175807d204221ec41b87ef10ee185c20785bd0dea1bac249855906ea53941e8859f067a16742428465062636ec68a86030be61a941f186231ec20c9c21894de805f081401783ef0972181c2519493011e14341d9807d00aa43f4189405580b20bac810887b106e20bc346949b0926187491c859d26c20e3a017c20502ae29ec017805480d708c4202817880ab128c303820500aa01ac03e85030a6a447c6c7855111021eac69d80d080d7128c30390e1289a08c4202933f01e601aca2790e1289a08c40bc405592be2a5455486ad094601f429a902110f2208c02a859d266a48e202ac85d09b2152a017ca7b09461a2c30f82b301e203ac849827f0b3a18ac009825704da09ec35f802f00a909ee03e8a950d62167445088a51546478c1e886130b76380c7ac830f0622036c1f6904084db187c07584a30566181c078827f0c5601f400990930b3a3d346fd89a508b2115c5508f531e9648944284257876626941e08aa082af1a2c0ab827b0c0e095c2518419274e0284009800102fe01cc136950514a509ee0ab822d1509055e7e8815700fa09ec4328f9120421ca213dc15700261a2c5658a2c82af01f430b86ad0946181c9d391b32926447c44085170e2a)) (q (ReplayFast.packedGroup 6 0x2ca01dc1c302c2001c013905724b206e428b81b3024e4164116939900260aec0b993230076012c7518177051236ec099859d03820454126404b871604ec732848b1bf100ee0e18161000e009c82b9259273201dc80c8e5f1d0e37c4589848a804f001c0e181610a5606e4076829f04620b8c320948d03c6126c310939900ee406415d92e7045a004c0b99323056a049c17e8027041e1aac95c8479167e346c01d886b1b1a208c2a684d900960784367808186162cec59e8763166d012e0478f97168d001e0e180072842001c9cc81c302c2012c0d981df02864a2ca7090568097070c0b08d3f0309001e11680730bfe4e640e19323009614ac24d905711fe1674003808f168e4d942b24007a0ae070c0b0852b0372126c0f190552732030404080c70c4208b400981730dee17842f888ff066a026400383c50b3a070409282fd04fa16344838b3f1a363634436886b03c220dc411884317ca2d02040c08120ae0ebc47f404b845a01cc0b082bb02e64e6499181a3011e2d1c2d58b8716fa2dc418589650d6214645b183c3047e181c25180ab09b2167402588ff0681068e0b99399038605845b981a30372286c82c9324834705cc5b981c1045a4e6400981610a7214f40d1867b068223fc2ce81af0499068e0b090270a7a145c0b082bb02e64e64991822d11fe167415a9077068608fc0e0824d0b5a0bfca8a812503460bf2126cb3f195a346c32b886d0c2e20bc5618b3922ba2da211fc08f168e2b445be81330d62182c9078b8c845b0edc963803502c208b4a058520845b08b4991846c845b123c28490570be20dbc0b0822d2042434c23a85790a56078c24f83d70f76049400d422da0ae08d4288868f06161424358835102c2149443d88790f4e1ee44118f9717ca136426d84dd035e0be42fd81dd06b6169c16894810549085e347830b0d620d4438c821710f221fc14a829710461f547cb8be105920e6210dca530a36291a108c51d19c1082e34982e6840f004c8224203802608fa0b2c35902c904fe33482d481e712cc09f407f81e64632028c07f00a107f635a86b683f3004c937414b8466052a02ec4b300b907d613c82f683e312d495641e38a56157a0f0c3bf16be1d8c5c141c18d5a1ad41df40ff81fe133a0cfc21101b209ac8844177893614dc7eb81b882db0afc0654157802645c20a6c529088a077421c4149945629c49f3849881ef391c85e8e2480eb052407b84e300e905262a385452832138c0bc413786ce0bba09ac5a305ee0da422e411785d212da089c3430179043602c82ea81ab0cec1c740cf8d86165205fc13d038233ec3c340bda0ee1682035c623026a50dc91c806b0c4604d4a1b946b077a081a04dc117021a033c05982ad01264c2c4c292dd28a20c5c13e809b02fe02a40cf802d0226049c55c409b819e02cc08681170126261418a86a50b024b742028179062e09f43228647017e2ae2049c28b0c06188c0f281e701fa024c254829d0ca2236c05e82dc812703540fe867d0126026c0c240fd838a071c02040cf822e12340678c1b057e1a4c15180fd03ae08ac59840fd8d4a4b742c084050b7205e40398361276203aa05ec0bd01f9045e2468013019e306c50e8c9521d2045c05982c31661045e2468013192a43a4436810d04ce045c0678c1b0d5201cc11c8ab9063a50546308c8b194e326c96292ff07aa25d208bc48d0bfa17dc621828b192904360678d69172a12340098c1b00e607842ff863522b61f440598397060e03840eb898481c317fc00983211a92197c65a87a2819f023c1ac90771571023e0478b951ffe2ae2047c48d0b56004c1338ab920ae08d403981e10f522b2c435808f0166123403981dd192a075c2d583070582180c15a848d0dd205841b79459077e07c42569347193616b43619249257e15f409383a50359023e2468073172a078400985ab159621c43ea950501420e7c0df8ab900ab05840c2401f8e563f4455484110a1e126c2fe86a50c060154432906910da1e9c009868b2012082c0a7801f156a4dc42d6828d0af6075c0478a75064201ca047c6030af6075c0868d49019d007e3958fd115521044287805510ca41a4105814f0bfa21b4047916b14a6007c039408f80aa21ac345872b1fa22aa425686e922b215642c190090a2e1044287886520d2082c358849b0c4217f4352882310da1e9c0098a750e2e0ca4531810d142209747e2929f0aee0794a41842105b90156009872b1f3249bc8748a8500aa429c557408b80264e848ea8aaf0b3a339c4d2885d060e4cb41d984d90299018e019861f00c201f401085f50bfe17f46568653067e28b2027c06701fe00bc2fe80f10d16019c017850f207e219483480331d4e126c2a88f6b0a2e03947fd84af24ae38ba019c033001a013c03181c5038e004c00081810116351c26083b3011e188c521828f0675023e0338a81002600bc04780f10936195416c859d134a29f2047c5f50bee193c13e8a7c8117179c66c9401286e129c13e86d880c700cc2a286550b3a336429d84d9009e019c00980010302351c540806317120cea031c6ab0d5a527c542404f8066019c01784270a1e17f40478343009e05242a2853b0caa33647b5859d030236fc49c842f134a071c13e818b1556520c078404f8686019c017850f22ca21b43f48f71009e145c2a5848528ae) (q (ReplayFast.packedGroup 6 0x53c0df9510803f003c03380ff0f7e21947e68f91003e004c55a80a328e201f47e88aa30a362a6200fc58300ce028c03e800f0d32160c03380150112298c3df801f10d6208c156800f06ba013c557828b1509007e0078699055a1efc435882310da1e9c417868b0472004c0528a85153e003c00f835d155d029624d8621001e17fc3038415214e2abc01d86470e91028e007808901aa08e43df886d106e17fc228847301462ad42ac86131dfe2a140918a9f29362aba051c00f0e5600bc653865b10922932044c00f01aa17fc558808914e21a6455c872b040a0efc01980610149022603880fe802b0054032c00f01aa17fc07f802108f601f200ac00f01aa3ed44328f910d2617fc00a8065007e013454c86b101e211ec55a93cd182629340608a7e80cb003c06a8fb510ca3f3415f80cb12c653443958ab4802b003c06a8fb510d6208c15f86af25a62f942ce806501961cac0078fb510ca3f347c886930bfe0054a688611040e29b453488f32042434c7c0807d0496368200ac00f14ea2abc00a822a80cb003c06a8fb510d6208c3578be50b3a0c2c1e184d925a617fc01f804d01e2126c23d8065155e2a7c85a90a7003e2a12032c00f01aa3ed443887d510ca3e4400993cd1f7e145c10d82b522d6090c2a681bf02fa0e641b1833880b32e9c43f87d510f2208c43d87ef0d5a36ac5f08059079a1cdc3a288830736039c06c846080b321fc3ea887b106e1fbc2c3858b08be11940d8819f073500560eb92dc801f043403384cf0d5a003c2e186190c220c9c24993a123aa0c4c2ce868d01da21ec43c882f10461ff436583b30139003e00a849300b2003c05c814f00ce133c0868d19007e11bc2198499064e16849f9401580b213ac086850d001e01f4810887b106e02e40a78067099e526c00a8313251a1a9429c8d7680b3003c03e850d00b206f4007807d0a1a01641e284b908260434810887b0dd61b0c7bf92bf064e16b40e9831280b30164007850d00ce133c03284db09ba136408685bd00fa408425c84ad082614d443f87d510f2200443d87ef01721ab42b1855d09ae117c2328107023e121404480db0ef215343b0873d037e02d41b4830f0e810196086800f00fa143481084b910f2208c52583c507a2124c361810d00ce133c35692bf0b3a16b4365868d0625003e07d83ef0172053c286810d00ce133c02c85630aba031c9b984b9095a10440848313001e17c4210841d0146019408c8327026612648858341071e10cc1b182168267043403384cf06d6035c1c74119821a45ac9d0849909260d9c978838e80cb0194193916b093208e41c740658ba6172c0868067099e1ab403241098822043403384cf0d5a1c5443c887b029e1bac2ab868d0bf2213c3978329093245ac19380659ab20e3a007c00f0a1a03ec1f7810d00ce133c35680590172053c063871526e612e424d84ad082221e4400887b1ff2158c2ae86a50c0601941e284d309ae1364083881102121b0c9d085ad12124dc4193927f07660a341b481f3074608ec138406589361884032847c82134a7c7c090a880cb46640c2405180a2180c13e801b26a208a4328400f8a1a03ec1f7810d00ce133c35680590172053c063871526e612e424d862110f2208c43d85630aba043c0e381c50926019426c800f06261a9402882d903ee1504a41400f882212b441b86eb0d1a17e4a4493e1268e05c414083cf0396042400740658936188403384cf021a292c03283c50626520c2a082d881f702e40a7850d021a019c26786ad0dd6016485383130aae1a343d880c709721c54256887b10f220bc41b8823109e03ec24986c30c42125403384cf0d1a10546a3895f07660e3c9b085fb0b3a1d248ea82cb24fd03ee31080b9029e1ec425c8067099e1a3420a850d0ac60434a44859f27c244341e283cf04263e0c6a3895f22020ecc8b593610ade12640a98734817303b405c810d093221dc7d68367227e035205cc067099e00fc28680ed0172037c43b9031097248a4208841307de01f40608607110a4d04310885122023e0a06fc10d01be16f205cc10d00b202e409594d90b7902e637b80ed10fe1f5443b90310a1a02e41ac876f0762035404a8327021a0da437b85610d860ad403384cf0d5a214c14781f306020c1c1ce81bf1a3201b40ac84b91e2e48a420680fa8173043404a832700ce02e426740ed821a019c26786ad01da126408c8fbf0e2a124c30c8095064d0466086850d204201f402c94d9025503b6086850d204201f406f810d00ce51d426740df80b23f4409540c78a2e535409540c18c0e0f9c14340998d161a4c059408181be50da01ac035000d00ee24a8cb728924cfa013cb8d03ba2d1a003c36f004e001c146822d273201cc00985ff02e6070c991816100ee21b401d87a720ae08d42f8925904c206e405085171a8e0304099868b010101de3df83e0807700ec0139399000e01dc80c828d045a01cc00985ff02c221b443887a70faa0e7c09e9027051a08d492c82610eb637c46ea8def0c9606744e1403b804e4e64003807720320a341168073002617fc0b981c32646058482b823524b206cc0dc811d0a2e00ec3258539018202dc43687a7013209846f68f0d02323c4204cc30b01322d1c0e08b8881832e540598b6d03820d2204cc0b706161b1c4358b3b28fa2cf2025c3110612) (ReplayFast.packedGroup 6 0x18c229414380c6113a09dc063088904e6031843a8267018c21c412380c62ef208fc06317ad046e0318ba28233018c570410f80c62cb2086c063182104260318c6c820f018c5c6410180c62f4207fc0631921008e6bc802281f70b94a074057832e180c35292dd0b0251440e48631077619fc158801d00ae060a01ec03d001d03e69ca839881e3104c28c83c881df0f44309859f0b7503b628791651ffa3fea074c5ad083e2422073c007001d0386222828f08d9035e3008d4881930ab419640538ad6113c233851901e901265c0806f12c500f6029822e806b00d417b4033881e104421e402b805600cc031844c805700ac07c8063002600cc0248359055e00f4264945116c64e5c6218b0303ae03ba024c00f0066018c009802b01f2019c62180b710d6208c43687a71bae2c0c5d78fff000e384c6a481d700c600cc35292b90b3a16b41be8be4807b00ac9e180f88057019c00780630066310c34589951332004c01583650e520e4c5d78b0300422b2a015c06300662d8c39480630066505461b84ad18861ac401e8c3f0c4e475497f8f7f0b3a0094015911f05ba2ebc5818dd705460c2c115867706ad00f603180331886156401e885900922ebc6eb871680931a2c0318033055a0d7461c809304b900f60318033009a310a019c00f00660dbc01e80331ffe00d414193cc807b0124019816122a2004c7ff803510f621dc3d3886701921a4c6d1809915aa11c401e40c98092004c565807280a70da401a4033801e1ca4a0a8049006617fc039403381f2012437083670d6a014c2248b5d166e146c264871916be00cc43b405380a601f406487290a36147c18e8c208193014c03e811a80a7003c029941501f201240648c2108e62be2064c379038603e4064804880a70de40e180f90092014c064c1392641014e02980c918461acc07c80491f7e21dc4338729095a082c5d284c9016e3092064c05301f201247bf872925fe447c35a84ad004a00ac16e8ba515ea1a4c1518fb504de2192029c37900a63dfc394911f095a1ad47bf83c50c2e4084525887909b22004470832c80a7019c20983790386012439486b5095a408443c8877100240c44339229029e06148cc81b3023a135c1e880b71875012600783d30e5250541f4851b01c203e41b3834700a60fc41bc80d700920f941b094bb1e3614ac1f9404986f21ca4a0a83e9095a146c1568fed1a52475c876812703fe08241ef861112460f441f9852b019218bc0b1804908fd035ea0a83e900a60fc41bc80e101f20d1c1b38729095a146c35a852307ba138410b916907ca21e443b831d055a20047d683f3065a44fc331861708260f7c0a981510cbe0a9c02c405381c203e41a3836704721ca428d86b504ce1864482885300a621e40f9880101ce035c27040e7855a1af418c8733060212948ab40e18e521ad415a800f282a0dbc7ff92c720ee0fa41f883e506860f4c28d93d510a613840f993c52341036e0b4824925f5025e009843906a2111202fc191038647fc04b92fa8083017c020893281b3020c22a404fa1be188424d804e81ab15440d28554818f0b4c8f640b983824fd205ac2b52745029e4e38ea712ce38ba052c0630a69028e20d83d107f502560398444811b070c007408b936e247c32a407da82a003a03dd4d7196101c6347868d05e1019604c870280c735fc00740618b6616c400d404f80a2062a01fc2ed03a9001e7ff80068067219c0fc402f8d161a3c25f4023836e003a00fcfff001d00563dd801a801f019c032800f00ce008c06a807710da1e9c00f802f0066005404a86c3007e294c977804e807f160c0078067004601dc4328f91003e02649ea8061148e00fc18f8a491826290a030c6ad003e029c01f8da4809f0c6c55740338046003c03380d500ee21947c8802f14c61ab49e68a3f003e4f248b58a5d029e173c52d402f80e2007e00f803314ea019c538800f0e5611ec534802f0796402402780f88067007c534801f00ce29c4019851f0a3601f47e880628067003c011801f14aa019c53886ad0406208c274859d006621dc026c867016d00ce9e68fbf0441008e00f802314d2007c0118067006629d40078013009a29ac7e8807d0a3e185c0a4404d855a007c011803314ea019c53886ad001e004c28d9009040603e4411828b14da17dc1bb93e903e900ce0268023003e003c033872b14e200cc017806101e10136046800e804701c4080800f00ce03fc02680230a1e0d64157801328a2035405b8f6703ae17fc43680f10f4e073c6a48a428047003c009835900ce008c08080ff009a0abc0ab8f3110da1e9ca2880d51ece075c2ff8d490435008e080800f06b2004c0008541004613040b5914b0a6a0ea40b4818d00da00b49cf81bb00f5018e007804d14d5013e2518062803f007c06a40218472004c14780e103ae21c43ea88651f9a0cac1cb82a11235007e00f872b001e17fc010807d0066018200fc01f009e1b0c007807d08e622f403380ff0f7e17fc0788aa91a32298c18d8214809f007c007806701fe1efc4328fcd1f2221ac411886d0f4e08e4009804f0d5a0d9ca38882d0a2e053c1eb87bb093617fc08781850a9a028426c84e704c22174074828d01131674971404f803e003c03380ff0f7e21c43ea88651f9a21ac411868b06462a7c358808b0282294c4168f472a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x22204bc2f712c6081c18e8da080a301cc1ac83430e6601443458acb10da21944178f9100d303d435693cd00d201bc34586ad0bfe521423980d727422d9a034c0f50d5a4f34034806f83fa2fba034c68b0d5a17fca42847301ae31445b391d5261a01ba028c0f5180a2c742398c54807f301458e87d7170500de18b8307055a025c35487330c8e1914318859d007e00aca28834306b203642c0805126e23e040748037013a01a41c3839506ea003c1c8852b2621027627783bf01b62c7201bc7330382191c3229371006e0efc04e80db19061a64602409d813a031a01bc7330382191c32293710b3a01a4076803712c6118c42d8585001e0c7428940378c2200dc25b926d0606215c6ca403786ea156430084110a361a846ac887b106e0a042c4823903e6140417b80c3006d03b625084cb0ea211a2074c01901361a2c7cc886b1046097435880df8d5e067a06cc01701b200640be81090d163e64358918a81b3070406c8069077e31f406dc4ad0a3603b206cc2ef10b6118c00782f9063a0bca034c68b107a3e6201fc73300d1002615686a91bea036401f800880d308cc32386450c6218e40cb8068812f1ccc32386450c6218e42b382ad130a247c04b802b00d350940bc9283033202b40c28cf1089626a4a5e80690ac1025e2ce873300de276c1a18359130a0c1c04b801903820ab42b386a90c8a17e4063868d19ce063c42b83b31f22130426387190a72052c25a812b00a604a424f94670b22083a063c019097a13342778463197a216c26f800f0922189c24740978032070409a800f063a15ac04b809d86ce133204bc0190d1a339c674885910ae185c7d68f9128e21402037c06f0e660ab404b835928a1025e04d859d01c2269487483b310d6208c04b809d0da101be34885f70d521ccc322859d055a2614a28830706860d644d290e9076621ac26084c71046052c063867d1b2a0efc0378763267a00aa037cc0500de2e0c1ff800e81af185c3088c52812f0ab41864063803e00f200cc1b7012e055c3778163003204cc151807d027212b403381710d621a3c09d81e10472018c0d8814d0aae0dfc2fd874f0f4a1f1441487b72902036c8ae835b059e054412d40cd8d860c6a031c09702ae04ec11c801903c204cc03381710d1e058c358807d027212b415186ef06160d84883828b000605a401587a127421044300800f02924d7418e8142803301f4066814302c6018c0a483d10c26156400c84d9099205c4358809702ae04e402984ad02424aec40181b102763bfc067c28b0055018e06686a90032138c4ba8143012e055c37786c301d234647bf8489036204e40b4813503e6155c209823d0c3604ec2fd85d72165006603180cd0d524784260914b223e12cc00c81490c3a3dfc04080d6803303340a186a91aee04e4209914b0956130488f806301be13240b881630c260f4400c87ef106e117ca4d8855090a06c42ce85550c0603f42bd401987a21ac4401801909ad018e0b180cd02861aa404b81570dde04ec11c8063005601f420786010272014c256800f0386033c8f084c12296447c25980d70292156430983d126ba20143a68815217a3e1c27e8e15269a117a06bc61d01d207b2067c06300fa04e404b813b005618040668143081e055c11c8163099205c435886a90dde1364271897501ae052430e86c301d23dfc06781b102d216742ab868d0ff61c9206bc3d126ba200c090406380c603d4258920b0a72418a031c09702760a2c0d885fb0aae1aa407980e1099205c4066814302c6055c06b830701de052497f8169026a018c3fd87d281df1a3435880ee81af025c0ab813b019a050c0078413051606c435480f3094613240b889851fd614c426c929105be12240a440cd801e0ab43548163012e055c24d84c90a56070c18e81710a9a05a409a86b10276038427184e7002a033416d81992622127c4b785ef0be210842b082b7005900563108497002a11aa066c1d70936153426c802b01ae1e943d188231f9a198c9b5865f029e1b2c0c2859d01990456035947681b704cc0ab813b03c2450204bc06700fa04ec09c81d301b606c408a8143082605940998097001e3ffc82b800700c608d412c4165a58e003a08ac17101b606c4346807d027617ec09c8163056a1bdc08a813306b24b1c9e191a7043a04ac0b4824723f6075c7f582371bca053c01584112452205441786150ada05242ce93ca822b036c0d8813b001e05c482c8161000e43142ce859f029207c41ec40db822a0d64508821d01b603f40f2816500390456007905902c20dbc15d81f1022907fe0e180a481bf014c06f81c30aa507c609381f083fb40845fc41f5863e11d2070c01303e9018e03180e080a7018c029409780c6025a04ac0630129009e0318026826b018c09a409b80c6026a047c063011d0536031814c81eb018c07a414180c60502095c063025507be03181ee83f3018c0fe41f780c62daa0fac0630b31078e03194e883c3018c2c941dd80c6140a0e9c0630ae9072e0318a128393018c4a541bd80c6251a0ddc06313fd06de031852e8363018c29441af80c62e420d2c0631801068e0318c4e833f018c639419d80c62df20c8c0631785062e0318bf68307018c1c0417d80c632520bbc063168d05ce031897082e3018c246416980c611b20b1c06308cd055e031845c8293) (ReplayFast.packedGroup 6 0x48a42068d46809f00fc00c87330382008c28d871910ee3eb481884ad009e061c0a7913f245208442088501039e00aa027c6a90a8e070c26190710306514436a80fd1fd500fe00c87330382008c28d871910fe1f5443b903110f61e9c1578359228a08743b78981060e021c0df8547038e03f42a0803f00be0e641ce84c102d63fac5378255051e236c4f5804f1b6e4f2c2c7408786b208740eb80190a3612b40c3818d029e028491482110baa1724208825f0056016e14781f48047006439983bf0a1201240b284ca802f00841ca8021003200dc01e80570e660704256851b0e3221ec43c88771002208c818800f03864b1c1c684ef076e016c0158197002e1a340118d03010e0632011c1970946070c39981c106860dcc0a78185015a05544c28feb0a62136429c84e309ce135400a811d0045016e0e1851b0e6607042138411069a48a400b814f030e06141a19199198a197c12e81e705a61df402d81b9036a047409282f52136021426c853080b714f429c9371105614c201bc0570042006439981c10112016c1ca84ef0a3645a443d8879055a00dc41b8823002e003c346831d262a0e44a4d838681134f0c02b802100321ccc0e0836306ce003c26684cb006e0c74256851b026e140413c80b906ea21e44b18801019101a61a382390bf61a3433582a117c2098c0eb82db060e1b3c36683f701d1016e9e180570042006439981c1055a00dc02d83bf099a13cc256851b047217ec38c800f10f20c741bc880109be0cb40d0849080b7027402d40378c06024c9a880371309016e15693c300ae008400c87330382074c029916910f621e443b87a710463eb402d850104720d1c89f8663029e197c00781c3262a061424180a1197a00ac0cb80ad05e605542fd93f91309016e00c916910ee3eb443c8823055a4f0c39981c10c2e104c02d85050a0e132c2bf913f0cc60c0c0a98151054e003c02c931508d1016e00c916910f620dc9e182670e660704354805b00d2258c076822080d30064a4d837505de1674301809326a1016e00c841322d221dc818922910f2200425680430c2e3eb441182ad02a6054411c83470cc6118c18193d3001e0a9c01585fb262a065c13b82bd00b1015e01080190d521ccc25e84a102ca12dc08b83a106ce01242908057087a014c2318251005620dc0cb80f307064bfca4d849c80af008400c8733097a05941d084b700920274290404984720d9c163403f8a8e2fec0bc4021801e015c96385c100e600fc56588651f2221b441787330042070c0c680a1030e053c0248c05055a3fa418380f50382216c17b831d00d100fe96382ad0042514402b80f50e661a443458c7d012600fa02bc1c300421ccc0e98187031a053c0b080a100b6015c039834f0472012432f868b06620efc1b39410810f02b40aa4057802601cc2ff81d30042070c0c3814f02c20634050805b0e66021c43290e90e021a2c0448c0d007a024c02b40878e66070415f8f910b9e43dc5f680c7063a0bda02dc73301360254070868b0bfe2b2c436886b10460124a8280d880932b2c43687a70bfe08e407582630542075ca2840218d521ccc0e9834306b2012401080870136025434585ff159621b4435882301b208e402d800f033a0c740d18ca7033e4754076cf7f0b6225d202dc00f0e66021c04d86b1012a074c1a18359009200842ff868b159621b4435882310ca03643f481c300b61b3c1838239159621947e6886d0f4e17fc4c281d70642098c1c480a1288a20b202dd06909b2070c399809b0d621a2c35484c1098641c41d984b501da00ac30384a30156065c5fd82fb043e15344ba851700b6041c1ae8377035e16749f5405b8c0e19bc311824100b617cc1af818481b3036417b40eda00a10dc28b938881d303e41cb40d98e66026c0d2868b055a003c3588623063a0de498a818b01e2258a043c02100920d641a1873300e6021c06c82f703820efc06d851b005602240cb83b5181a0c746ae810281b31ccc1b3863510ee0efc061c51b2111022639983bf01b6146c844802b10ee065c43390e91819021e356804900e61efc4328f91001e070c7e6886b104621b43d385ff00420d641a186a9055a0364310849b063a14ac17b803d04721a64043882d0a36053c07480c316ea0c7c04440e9863a2dda06cc2ad0d5a01cc3df88651f22003c068886b10461a2c06c82f7262a2fb4350896281b31ab403987bf10ca3e4400780d11f9a21ac411868b0d32021c28d8b65055a4c54624402180920d0c15f87330042026c063c61900e619841b485ff018e21b443d87010cb24f32063c02b046e17fc14787a71ff2352413090b3108202849578d470eaa10343c7881724bd00861ac83430d16031c04a85ff159621b4435886510e21e9c4118fcd0faa54141478d490062075c06c802102e60ab412e8985021a0c1c0ed83770d9e0e7c2d2813d28b9008604a834315960d9401040d98cca1ac465981a4818f1a2c35680518c323704039404986b20d0c39980f500e617fc028803f00921ab4345861906d2448a028c051013b0c74007404980a2126c31080730bfe03d41ac83430d521ccc01f82f70d5a1a2c3df803d04721a64436886b10ca4bac02487a710463e447e682a10186021c4168517001e053c04e40c38b5a3f1204ec1c3093618845bf821f011306141bb94172332)) (q (ReplayFast.packedGroup 6 0x485c039404fa82a007c0399217282a1ccc0278034813b00f407a4093834a0d940ce408f8a9a192c2a7405f81f6400202ac0ad1a85009e00c86e91f1e009a027cd2718090136121940e802b01f402780150b3a013400c805309f6185c113805e809b013c2ce805501260efc04785ad009a13a406f8be4811f013c02a8093077e0c2c0098693002a1674047809d0e0221ac41184e90212515c4d2409d8b8617dc0848c47032a3192047c59d09b2159404785f70211024e0e384a90e662bb202ac04f00aa017e03383be80ab013c047805f00a9023e2ce804d09d1017e009804f0b3a017c08489a5076607ea02fc59d0b5a067c357845b019d015613e806102124b4c0cf404f802a0afc027807d00aa02940ee805f0aa219242a78ca51c2d0226254855080bf005402f807d00aa0774052802b009e0afc0e281c702224a2c0308f1523c607e41858f63011216a426f40898d2617f4802801301ea035c32b40878386077c0d4855080ab0afc02780cb00be01a437b84a90c7618cc70281c300a901a606581611ffe070c03482312a2501a604380ca80bf013c00a82bf0946032c03e8051194a017c7ff816100d2021e668905680d308c40ba405f802a0afc05281dd0516488c4d74051894615540ff854a809f013c399859d005601f400f869300be1ad46098051010d017e03e801f00561ccc2ce809b00b71ac422d40519826017a027c7330b3a003ca0a801f0d26013c003805b0d6a014202dd41500d2007a027c00f282a007c399859d00b6003ca0a801f0e6600542ce86e100e63ed4435886510463e44274902117e501360268858802b0054015804f001d01a6192805b813602543588fb50e1a21aa00ac0150b3a016c349806700d2022428794c9294e21ac243809a8113005402d80670d263f442ce805f1fa203d435a80878dc2116c6024069893601a403bc08d0aa901a615f84d9002a016c03385fd0d263f442ce816d00be143ca53808f0d621bfa02fc0f50d6a017602880e680b7003c7e8801f05c5013e3039213268202b424d8621038614ac2a6908f1f02139c0304015802a0b8c00740159fa2167400f800f00ce126c0e1852b0a9a136427184e7009e00540154059805a19b424d82ab098e241c29c948280af143c07a404f877e17f42b2404b90ca32b49dd810f023e072c16180fe809309140629000808b181c11c803a807f33242608401080a1952017c1bd039201dc435882310da1e9c3f485ff002602640e1802f0246126c295831d0a9a05dc26c84e309ce54146a483c30d9600540eb82190096167401592dd205604042b48436805f104c411883703222594256802b051604042ab949b28f6213c08f817705424c52011c01f0e66005c03b88651f221ab49e6800f000e008c068802f17360d9c0618bb0805f007c399801700ee21947c886ad279a003c011801f002e0c7401e80c31675008e3998007003e005c5ce8b3d08e60c745d9401f802e1ccc00c802f004600ac01f86ad003e105c1fe84110c02003c7ff905706de001c089803d046a32fc42d878b03e60c1c05a83fa80870ff4300841100323e7c0f5855707f60334178401f805e007c01f80190616010c1d083950a361104221868f002e00f41db91690c3221fc4468ce90faa0fdc26e800f022603a2021c0190e6600bc01f93d501cd00fe011802b005e006400b8733097a02cc27784110c02003c7ff905706de001c01e823503824f1c65f878b060e07cc05a8490804700bc00c80170e6600fc05984ef03821ccc060848f051e0d442518019279a21ec41787a702b6008a01fc02f0182006400b86ad007e105c1d0852103d24f1a01fc0190d5a00bc060803d002e1ccc0079057000e044c11a8619279a21ec43c8ff91002208c01f80b104e609d44208293052201141fe8441072a3e5c66b851b09b604ba01fc4a320ae27f41b7816103860ad40d981b9024e14ac0d6911f00b900be00b8733007e12fc266802f096e074c007804300560e34208830b00321ab430093c7006a188c18e83790a02185c28e946119d221ec2ce82210792132a021c00f0616006435684b7071a4f1c01a831d0a02185c28e8ce90b3a09e47d482ee807f005c2d08019002e1ccc01f80b30d5a105c00780430092146c20d4049854e0aa4150865f00320d9ca589169027e21dc7d6832f02a6013c288804907f9013e00c916910f2208c00786ad0a92156c18e931509ee0fec30b841300b1010e00c836723564ba4288831d09ee185c20991af04720ff201fc01906ce0d14151803f0d5a1a3c6b2830b244e19ac3db87cf059a0e5c08280e324ad00fe00c8733097a00fc28d83be807f00641a2800f05460d9c3998cc5091e0c7426f946510ee3eb490b84ee806f039405f4023851613ca010c61708263e7405c401780ae008400c8037007a005c046804f068600fc01184ad00321ccc0e0851b0e3221e4400804310fe1f5443b8fad2062208c43d87a700b600ac20886012452053c0c280a100be0a3c696405f8032123c17b852d0472198c13180690cbe075c12e82f880b7006439981c10046146c38c887f0faa12b443c8801009e0d0c34e803f008621dc818882310f63fe43d38427032e017c0c280a100b613d428a87dd0f06021c24782f70a5a01a417c40878c3221046548d3680b717542e4841300b6098202fc14f02fe) (ReplayFast.packedGroup 6 0x41c4260807d002e1814013803f0ae6006c86c808b123e0144020400580fa005c35484e3000a002400a801d00ea05640c3818d1182466467680110112334406a89db055a017c0a388db098e17b450281a90609007603e8017000a00240468996802b181c25180ab028a00e2004c00509c601f401481cf0029001603e8017000a045400a4005804e00140428009057208a44c24009855a00142a284a909c601f400b80090332077a004c027000a021448f83630002138c0158005093614dc01380850a8a08343548975090a0d0c26c84c900fa005c006800900a607dc0398f99052e21ac43888230faa007470c8eab1d3a0e641f580470622278a00ec0010d1601f400b812d12ce1e6c02b8e2e801300040b789791c61001601584e300fa005c01380050caa093c0088009001d0046013807d002e195412786a9267227643be802501164b7434294268013000403e8017038615441ac8185034e0042002c00100560d64271807d002e009c004824f04621a5c002813113b2061400780118352007400880a6803b271c03e801700022bac4b38e248013003c03e801719b200ac27184c9004e002434284bb096a022c49c801b015200b46de8cd50066334a004c6a909c601f400b808d19a2336426388db0012194c2ee8573004a158403e80170ca6138c26491eb0d4e021c03c8166801313242f2861d00124a0c4c24009804e284413e803501061aa434382db05da075400e815d001100d605480bb02be027a019c027003605e403e80170d520b8c4ba94bd134206aa013c4e70002071401a8067016600cc0098099004e1554a35849b005601f42fe8f9910ca3e4401b86ad00922ecc30b9461009e018c80a40498002004c7cc88651f22034406d8bb0806f000401a8067016600cc00981c5004e51ac0158f9910da1fa403e8555090a0152013c001006a019c01980130166009c015807d1f3221b43f48049090a00dc02ac0f51b9607ea01bc001006d013e000851d0c2e52145ce4049800200d403380b3006601f40e2854d0a2e00dc000802700fa00ac019803500ce02cc07a90090321009e0e284a30a9a009c295800e804f000401a8067016600cc03e8027006f008c0394027800200d4033803300fa004c07a812303f60a2c20983b30202155c2fb90e9134a33dc436859d03c647540138118806700cc03e801e8067000401a80670166006435681c50aaa51ac242849b005601f401984f7082e147430b90f710f61fbc0fd845f0a9e2f1405180a51efe12249b48125007a0b9407b4035838a0c5c9b4920b002e15540f7854e80631ab402e4029939a05e44744015855a005c251832500a2022c27384e30036015405685ef1a2a111c36986c308ed000615f8001068602f40074011826a143c04e40038282060c0144001857e000c06580310dee000c00a800101220042000c003000200d4018808d006e18dc3218337030900de00a80119b76004201ac5f1002100c6001801529c2004682b800e800701f400882bf003e000c1b080310a1e00ac01a800f0c0e128c05582b520ae0dbc0b0824713fa01b488f83b90326049c1124035857e0d840608607094602ac15a86f7002a379465b9341082a0ccc123807b00fe088c02c82fc8063019c07a80731f6a21947c8800f000e07049e64003800641dc0074003803e00dc0398011003e143c01580030d26074c03385ff1f6a21b443287a71f9a00c404d8049001e00d415180eb242e13c404986b10e2d00d601a92ef009d0126008850f005600543119453051a0124007404f85160432024cfb510da20bc25187a702b617fc34981c3063a012415180eb0472053c0c4826080930afc142810c80633ed44328f910022143c0158003002a0124133862328a60a3401882210d661a8487b800f063a2fb2024cfb510ca3f34436800f29a21e9c2ff80110a1e00ac3038067002a00d430c8237104a1c2c01d84ed27d22fca01bc01f01ea01cc7da88651f223f3401b809d009e003a01bcfb510ca3f347c885ff01ea005413391d529a203d4349809700dd00c67da886d0f4e17fc34982a301d608e4007814f03a20982008c2bf001e00447ff80310b420d841bc81c300b6192c02484271e323a2c7938a35006e1b7479540498062016c32082bf001e00447ff85a106c20a7431180491ade381202dc00f00223ffc0b64049801e00440e18fff057e0d840c64031801e00447ff83790c46070c00a82bf0092514c018805b0e6637841b080af0319016e00a800f0022188ca29837900923ffc0e182bf0caa0d84203818c8063003c0088fff06f2070c15f836103990046018801102d900c6008800f0386005482b905902c217a46dd9239080e0612008c0b5007a02d4399800f282a007c15f811300ca21ac34981d3013603d40088007006a0d8405c4011801e505400f80950bfe1ccc04d80b5057e044c03288710faa21ac411886d0f4e1a4c00a9505051e4bbc1858d49006202841cf81d703b2037405f805b0022024a02dc6b11f2e17ac1644011801e415c2f8801525ba351c084802b0d62016c0088f96817f4b740dd40b98126000c15192ec816b1ccc0079415003e0afc089806510e21f5405a80350172026c04a828f180502e600780b5006a1ccca0a801f057e044c03288651f22070481e40b58e66003ca0a801f057e044c03288651f9a))) (q (q (ReplayFast.packedGroup 4 0xc27280b3004e138c1278099016e01cc4368007022a032c0188001000a01f40e980f5020205dc6a78122800f00040018073000a139404c80b3004e138c127807d0c8e008c004800a80070004002807d00ce02cc003828b0006007c32380130132002465680b700e621b401187a701ea046c00580450472048c8ea804a80170004009828b000a01f407a8101023605dc2fb90e906ca4e3c43681230f4e01140394009800201f400f80130516181c0028cad016e01cc43680230f4e03d40808557018205dc11b803b0e16048a001c001000e181c25180ab000a009c0339019016601aca35808101a6070c2f491df000606040bd810a800f0004002802700ce4064059807d0056001c12780090c0a023403b80cb0a9e192431b864303361bdc28b800b1c0a4b742db84811ada155c346842b002200641fe85110d5a3562008c001000a02cc03e850f006203d2004c001004e001c127802b000a019c059807d003e004c04c8f9900e621b401180f502ee07ac08f87bb02f2023c28b8008800f00ac03e84a700ee007c323808d0002004c002806701663e644328fcd1f2217f40478517002251c49f48fbf001e001c11040118a2e0014033809900130004002807d01ea40140c8400580fa009c00b800520e200244db808500ed0026002914b0966) (ReplayFast.packedGroup 3 0x32c1fe84f700c60a3ca7287f10a220fec05882010099001e007800100e601f4033800701ea001405981d3005e1ac40c840078002001405980990062000400280b300e60004002807d0046032a001c001000a01f400184e50166001c039800b00460024065400b8002000c0038073000a1394059807d03a603d40c886b1005e003a004c001000e001400184e50166026401840078002001c015800500061394059802709c6093c03e8019082e1444356803d279a010c43d40078002001400184e5004e138c127807d03a60a2c0038019003e105c1fe82f10a22106c08a85570bf608dc28d802109ed001e000828b000a)) (q (ReplayFast.packedGroup 2 0x40c47fd800b093643644c7860307fa10b4038936105e1002e000800500ce01f400384170032146c05986ad003e000c04680270056002494581df06c61c6443d88371c2e167427b80a510aa0fec03084a900d10026000807d000a001c20b80190a3610440018067003e003405986ad004e1954242849b010a) (q (ReplayFast.packedGroup 1 0xa3c288400980020014003841b000201f40028007082e006428d84ad003e019c046802b01661ab400180270012167494581df06c61c6443d8877105e) (ReplayFast.packedGroup 0 0x100fa00140018007003e0034004806b07fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30071 : (runProg 6 (evenMask 217) (s30071,get4 s30071 0) p30071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30071 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,Z4692,Z950,Z950⟩,⟨(R u68 Z1857 68),(R Z5558 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z7020,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3903 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,(R Z4999 u15 15),Z1164,Z1164⟩,⟨Z2028,Z5827,Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z7437,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4212,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),(R Z5136 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2334,Z6253,Z2334,Z2334⟩,⟨(R Z3180 u64 64),(R Z7693 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4490,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1603 u96 96),Z5287,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2611,(R Z6650 u64 64),Z2611,Z2611⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z5655,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7136 u64 64) u74 74),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z228,(R Z4089 u15 15),Z228,Z228⟩,⟨Z1235,(R Z5030 u15 15),Z1235,Z1235⟩,⟨(R u120 Z2068 120),Z5914,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7478 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4260,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1446 u96 96),(R Z5171 u86 86),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6338,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3258,Z7749,Z3258,Z3258⟩⟩,⟨⟨Z742,Z4522,Z742,Z742⟩,⟨(R u1 Z1663 1),Z5338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z6792 u64 64),Z2674,Z2674⟩,Z3522⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4923 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z5705,Z1966,Z1966⟩,⟨(R u120 Z2900 120),Z7254,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z316,(R Z4122 u86 86),Z316,Z316⟩,⟨Z1290,(R Z5061 u86 86),Z1290,Z1290⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6058,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7551 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨(R u112 Z2490 112),(R Z6448 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3339,(R Z7790 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4600 u107 107),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u106 Z1755 106),(R Z5388 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2716,(R Z6883 u64 64),Z2716,Z2716⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,(R Z4950 u15 15),Z1100,Z1100⟩,⟨Z2001,Z5751,Z2001,Z2001⟩,⟨(R u57 Z2920 57),Z7359,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4168 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1368 91),(R Z5087 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6146 u74 74),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3099,(R Z7642 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z628 78),Z4400,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5256,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6537,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R (R Z7829 u64 64) u110 110),Z3386,Z3386⟩⟩,⟨⟨Z887,Z4640,Z887,Z887⟩,⟨(R Z1816 u107 107),(R Z5523 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2741 117),(R Z6958 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),Z4701,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),Z5565,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R Z7026 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4052 u15 15) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R Z5004 u15 15),Z1179,Z1179⟩,⟨(R Z2052 u48 48),Z5835,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2946,Z7444,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z404 1),Z4233,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1406 32),(R Z5142 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2345 u110 110),Z6286,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7704 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4502,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1611 32),Z5300,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z4905 u15 15) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5672 u107 107),Z1931,Z1931⟩,⟨(R u117 Z2845 117),(R Z7156 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4098 u15 15),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1254 57),(R Z5035 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5970,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7487 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4278 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1464,(R Z5182 u86 86),Z1464,Z1464⟩,⟨(R u112 Z2435 112),Z6358,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u120 Z3295 120),(R Z7758 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z747,Z4533,Z747,Z747⟩,⟨(R u65 Z1694 65),Z5357,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2689 u56 56),Z6803,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4929 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5720 u107 107),Z1973,Z1973⟩,⟨(R u120 Z2904 120),Z7273,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z327,(R Z4141 u86 86),Z327,Z327⟩,⟨Z1305,(R Z5067 u86 86),Z1305,Z1305⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z6098 u64 64),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z3072,(R Z7577 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4310,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1504 32),Z5223,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2500 112),Z6470,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3353,(R Z7796 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4612 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5395,Z1771,Z1771⟩,⟨(R u53 Z2724 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1132,(R (R Z4970 u15 15) u107 107),Z1132,Z1132⟩,⟨Z2008,(R Z5794 u107 107),Z2008,Z2008⟩,⟨(R u57 Z2928 57),(R Z7382 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4178 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1374 91),(R Z5107 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2282 106),Z6170,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7657,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4412,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1562 32),Z5262,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,Z6546,Z2576,Z2576⟩,⟨Z3413,(R Z7837 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R Z911 u86 86),Z4648,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1827 4),Z5530,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6981 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5576,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z7035 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4060 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1187 32),(R Z5010 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5856,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2951 57),(R Z7457 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4243,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1413 32),(R (R Z5157 u86 86) u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6306,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3209 u110 110),(R Z7723 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z733,Z4507,Z733,Z733⟩,⟨(R u32 Z1618 32),Z5306,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2658,(R Z6710 u64 64),Z2658,Z2658⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4912 u15 15) u86 86) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1938,(R Z5678 u107 107),Z1938,Z1938⟩,⟨(R u120 Z2890 120),(R (R Z7171 u64 64) u74 74),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z281,(R Z4113 u15 15),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5048 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5994,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),Z7502,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z5191 u86 86),Z1472,Z1472⟩,⟨Z2443,Z6378,Z2443,Z2443⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7763 u110 110),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z751,Z4544,Z751,Z751⟩,⟨Z1706,(R Z5364 u107 107),Z1706,Z1706⟩,⟨(R u120 Z2698 120),(R Z6847 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1087,(R Z4935 u15 15),Z1087,Z1087⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u120 Z2908 120),Z7278,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z332,(R Z4148 u86 86),Z332,Z332⟩,⟨Z1314,(R Z5072 u86 86),Z1314,Z1314⟩,⟨Z2207,(R Z6110 u74 74),Z2207,Z2207⟩,⟨(R Z3077 u64 64),(R Z7617 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,Z4376,Z618,Z618⟩,⟨(R u32 Z1511 32),Z5229,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6492 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3372,(R (R Z7814 u64 64) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4616 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6914,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z4976 u15 15),Z1151,Z1151⟩,⟨Z2016,(R Z5809 u107 107),Z2016,Z2016⟩,⟨(R u121 Z2932 121),Z7423,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4183 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1379 91),(R Z5113 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2302,Z6194,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z639,Z4419,Z639,Z639⟩,⟨(R u91 Z1592 91),Z5267,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6561,Z2585,Z2585⟩,⟨Z3420,(R (R Z7845 u64 64) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R Z916 u86 86),Z4682,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1834 4),Z5537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6991 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4724,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),Z5584,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4078 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1205 u56 56),(R (R Z5024 u15 15) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2061 112),Z5866,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2974 121),Z7471,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4248,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1424 91),(R (R Z5164 u86 86) u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z6322,Z2412,Z2412⟩,⟨(R Z3234 u64 64),(R Z7737 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z737,Z4511,Z737,Z737⟩,⟨(R (R u32 Z1629 32) u64 64),Z5328,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2663,(R Z6734 u74 74),Z2663,Z2663⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4918 u15 15) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,Z5697,Z1949,Z1949⟩,⟨(R u120 Z2896 120),Z7241,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z304,(R Z4117 u15 15),Z304,Z304⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5055 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),Z6034,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3026 121),(R Z7521 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4302,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z5197,Z1495,Z1495⟩,⟨(R u112 Z2486 112),Z6409,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3323,(R Z7778 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨(R u106 Z1743 106),Z5370,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2705 120),(R Z6868 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1095,(R Z4941 u15 15),Z1095,Z1095⟩,⟨Z1986,Z5731,Z1986,Z1986⟩,⟨(R u57 Z2914 57),(R Z7287 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4160 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u74 74),(R Z5080 u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2242,(R Z6126 u74 74),Z2242,Z2242⟩,⟨Z3095,(R Z7631 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4388 u107 107),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z5234,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6510,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,(R Z7822 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z875,Z4629,Z875,Z875⟩,⟨Z1803,Z5415,Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6935,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3625⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R Z4993 u15 15) u107 107),Z1158,Z1158⟩,⟨Z2024,(R Z5816 u107 107),Z2024,Z2024⟩,⟨(R u121 Z2937 121),Z7431,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4198,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1387 91),(R Z5130 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨Z3158,(R (R Z7684 u64 64) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z651,(R Z4478 u107 107),Z651,Z651⟩,⟨(R u91 Z1596 91),(R Z5282 u107 107),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2607,Z6630,Z2607,Z2607⟩,⟨Z3427,(R Z7852 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z941 u27 27),Z4686,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),(R Z5551 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z7008 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),Z4697,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),Z5561,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7021 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3907,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R Z5000 u15 15),Z1165,Z1165⟩,⟨Z2029,Z5829,Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z7438,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4218 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1392 91),(R Z5137 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,Z6254,Z2336,Z2336⟩,⟨(R Z3181 u64 64),Z7694,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4493,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1607 32),Z5289,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2613,(R Z6652 u64 64),Z2613,Z2613⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4731,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z5658,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7141 u74 74) u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4090 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5031 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z5958 u74 74),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2979 121),(R Z7482 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4266,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1447,(R Z5178 u86 86),Z1447,Z1447⟩,⟨(R u112 Z2429 112),Z6342,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3259,Z7751,Z3259,Z3259⟩⟩,⟨⟨Z743,Z4524,Z743,Z743⟩,⟨Z1680,Z5339,Z1680,Z1680⟩,⟨Z2675,Z6798,Z2675,Z2675⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4925 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5706,Z1969,Z1969⟩,⟨(R u120 Z2901 120),(R Z7256 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z317,(R Z4126 u86 86),Z317,Z317⟩,⟨Z1299,(R Z5062 u86 86),Z1299,Z1299⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6061,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7556 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4307,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5205,Z1500,Z1500⟩,⟨(R u112 Z2497 112),Z6450,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3341,(R Z7791 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4602 u107 107),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1761,(R Z5389 u107 107),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6886 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,(R Z4951 u15 15),Z1101,Z1101⟩,⟨Z2002,Z5752,Z2002,Z2002⟩,⟨(R u57 Z2921 57),(R Z7361 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4169 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1370 91),(R Z5103 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z6154 u74 74) u110 110),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3100,Z7643,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z629 78),Z4402,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6541,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,(R Z7831 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z888,Z4642,Z888,Z888⟩,⟨(R Z1817 u107 107),Z5524,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2742 117),Z6965,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z4702,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5572,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7028,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4054 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1181,(R Z5006 u15 15),Z1181,Z1181⟩,⟨(R Z2053 u56 56),Z5836,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7449 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1407 32),(R Z5145 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2346 u110 110),Z6294,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3206,(R Z7711 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4504,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u32 Z1612 32),Z5301,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R Z6670 u64 64),Z2639,Z2639⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4907 u15 15) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,(R Z5674 u107 107),Z1933,Z1933⟩,⟨(R u117 Z2846 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4100 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1256 u27 27),(R Z5044 u15 15),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z2999,(R Z7488 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4280 u107 107),Z546,Z546⟩,⟨Z1469,(R Z5185 u86 86),Z1469,Z1469⟩,⟨(R u112 Z2436 112),Z6361,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7759 u110 110),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z748,Z4534,Z748,Z748⟩,⟨(R u65 Z1698 65),Z5360,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,(R Z6805 u64 64),Z2690,Z2690⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4931 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1974 u110 110),(R Z5722 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2905 120),Z7275,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z328,(R Z4142 u86 86),Z328,Z328⟩,⟨Z1310,(R Z5068 u86 86),Z1310,Z1310⟩,⟨Z2194,(R Z6100 u64 64),Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R Z7587 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4311,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6486,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3355,(R Z7802 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),(R Z4613 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,Z5396,Z1776,Z1776⟩,⟨(R u53 Z2725 53),Z6902,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z4971 u15 15),Z1135,Z1135⟩,⟨Z2010,(R Z5795 u107 107),Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7387 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4180 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R Z5109 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7659 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4414,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,Z5263,Z1568,Z1568⟩,⟨Z2581,Z6549,Z2581,Z2581⟩,⟨Z3415,(R (R Z7839 u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R Z913 u86 86),Z4673,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1828 4),Z5531,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z6986,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4707,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z5578,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z7036 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4066 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1190 32),(R Z5011 u15 15),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2058 112),Z5860,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),Z7458,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4245,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1418 u27 27),(R (R Z5159 u86 86) u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6309,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3211,(R (R Z7729 u64 64) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z734,Z4508,Z734,Z734⟩,⟨(R u32 Z1620 32),Z5310,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,(R Z6712 u64 64),Z2659,Z2659⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4913 u15 15) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,(R Z5679 u107 107),Z1939,Z1939⟩,⟨(R u120 Z2891 120),Z7195,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z291,(R Z4114 u15 15),Z291,Z291⟩,⟨(R u121 Z1271 121),(R Z5049 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6002,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),Z7503,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R Z5192 u86 86),Z1475,Z1475⟩,⟨Z2447,(R Z6386 u110 110),Z2447,Z2447⟩,⟨(R u120 (R u112 Z3307 112) 120),(R (R Z7765 u64 64) u110 110),(R u120 (R u112 Z3307 112) 120),(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨Z752,Z4546,Z752,Z752⟩,⟨Z1712,Z5365,Z1712,Z1712⟩,⟨(R u120 Z2699 120),(R Z6852 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3841,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,(R Z4936 u15 15),Z1088,Z1088⟩,⟨Z1981,Z5727,Z1981,Z1981⟩,⟨(R u120 Z2909 120),Z7280,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z334,(R (R Z4154 u86 86) u107 107),Z334,Z334⟩,⟨Z1325,(R Z5074 u86 86),Z1325,Z1325⟩,⟨Z2210,(R Z6114 u74 74),Z2210,Z2210⟩,⟨(R Z3078 u64 64),(R Z7622 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z619,Z4378,Z619,Z619⟩,⟨(R u32 Z1513 32),Z5230,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2505 112),Z6493,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3373,(R Z7816 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4618 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5409,Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z6916 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z4977 u15 15),Z1153,Z1153⟩,⟨Z2018,(R Z5810 u107 107),Z2018,Z2018⟩,⟨(R u121 Z2933 121),Z7424,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4186 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1381 91),(R Z5114 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2304,Z6206,Z2304,Z2304⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z641,Z4420,Z641,Z641⟩,⟨Z1593,(R Z5277 u107 107),Z1593,Z1593⟩,⟨Z2598,(R Z6565 u64 64),Z2598,Z2598⟩,⟨Z3422,(R Z7849 u110 110),Z3422,Z3422⟩⟩,⟨⟨Z917,Z4683,Z917,Z917⟩,⟨(R u4 Z1836 4),Z5539,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7000 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4726,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z5585,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4080 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u120 Z1215 120),(R (R Z5026 u15 15) u107 107),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5867,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7472,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4250,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1429 91),(R Z5166 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨(R Z3235 u64 64),Z7738,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z738,Z4512,Z738,Z738⟩,⟨(R (R u32 Z1630 32) u64 64),Z5329,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2665,(R Z6745 u74 74),Z2665,Z2665⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z4919 u15 15) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1954,Z5699,Z1954,Z1954⟩,⟨(R u120 Z2897 120),Z7242,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z309,(R Z4118 u15 15),Z309,Z309⟩,⟨(R u121 Z1279 121),(R Z5056 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2164 106),Z6038,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3027 121),(R Z7530 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4303,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,(R Z5199 u107 107),Z1496,Z1496⟩,⟨(R u112 Z2487 112),Z6422,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3331,Z7780,Z3331,Z3331⟩⟩,⟨⟨Z756,(R Z4590 u107 107),Z756,Z756⟩,⟨(R u106 Z1746 106),Z5371,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2706,(R Z6873 u64 64),Z2706,Z2706⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3860,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,(R (R Z4943 u15 15) u107 107),Z1097,Z1097⟩,⟨Z1990,Z5741,Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R (R Z7289 u64 64) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4165 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1338 u74 74),(R Z5082 u86 86),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2250,(R Z6129 u74 74),Z2250,Z2250⟩,⟨Z3096,Z7633,Z3096,Z3096⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4390,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1533,(R Z5249 u107 107),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,Z7824,Z3382,Z3382⟩⟩,⟨⟨Z877,Z4630,Z877,Z877⟩,⟨(R Z1813 u107 107),Z5416,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2738 117),Z6940,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R Z4994 u15 15),Z1160,Z1160⟩,⟨Z2025,Z5823,Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R Z7433 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4200,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1388 91),(R Z5132 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2320,Z6238,Z2320,Z2320⟩,⟨Z3177,(R Z7686 u64 64),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z680 78),(R Z4480 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1597 91),(R Z5283 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2608,Z6641,Z2608,Z2608⟩,Z3441⟩,⟨⟨(R Z942 u27 27),Z4688,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5554 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z7015 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),Z4698,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7023 u110 110),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3954,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,(R Z5001 u15 15),Z1177,Z1177⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z7441,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4222,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1393 91),(R (R Z5139 u86 86) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2342 u110 110),Z6266,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7696 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4494,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u32 Z1608 32),Z5290,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z5660,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R (R Z7144 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4091 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5033 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2071 112),Z5962,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7483 u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4270,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1450,(R Z5180 u86 86),Z1450,Z1450⟩,⟨(R u112 Z2430 112),(R Z6346 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3263,(R Z7753 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z744,Z4530,Z744,Z744⟩,⟨(R u65 Z1689 65),Z5352,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6800,Z2680,Z2680⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4926 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1971 u110 110),Z5707,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2902 120),(R Z7261 u110 110),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z321,(R Z4128 u86 86),Z321,Z321⟩,⟨Z1300,(R (R Z5064 u86 86) u107 107),Z1300,Z1300⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6074,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3052,(R Z7565 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4308,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),Z5206,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2498 112),Z6453,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3351,(R (R Z7793 u64 64) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4604 u107 107),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1765,Z5391,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6898 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1102,(R Z4967 u15 15),Z1102,Z1102⟩,⟨Z2003,(R Z5790 u107 107),Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R Z7369 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4170 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1372 91),(R Z5104 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6162 u74 74),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3101,Z7649,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1555 32),(R Z5259 u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6542,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,(R Z7832 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z899,Z4644,Z899,Z899⟩,⟨(R u4 Z1822 4),Z5527,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z6970 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨Z1871,Z5574,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7030 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4055 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R Z5007 u15 15),Z1182,Z1182⟩,⟨(R (R Z2054 u48 48) u56 56),Z5837,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2948 57),Z7450,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,(R Z5146 u86 86),Z1409,Z1409⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨(R Z3207 u110 110),Z7718,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4505,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u32 Z1614 32),Z5302,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2647,(R Z6705 u64 64),Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z4909 u15 15) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,(R Z5675 u107 107),Z1935,Z1935⟩,⟨(R u117 Z2847 117),(R Z7160 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4104 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5045 u15 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7500 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5186 u86 86),Z1470,Z1470⟩,⟨(R u112 Z2437 112),Z6362,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u120 Z3301 120),Z7760,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z749,Z4536,Z749,Z749⟩,⟨(R u65 Z1700 65),Z5361,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2693 120),(R Z6828 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,(R Z4932 u15 15),Z1077,Z1077⟩,⟨(R Z1975 u110 110),(R Z5723 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2906 120),Z7276,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z329,(R Z4144 u86 86),Z329,Z329⟩,⟨Z1311,(R Z5070 u86 86),Z1311,Z1311⟩,⟨Z2196,(R Z6102 u74 74),Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R Z7596 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z595 u74 74),Z4312,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1507,(R Z5226 u107 107),Z1507,Z1507⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6489 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3357,(R Z7807 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z4614 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z5405,Z1777,Z1777⟩,⟨(R u53 Z2726 53),Z6906,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,(R Z4973 u15 15),Z1141,Z1141⟩,⟨Z2012,(R Z5806 u107 107),Z2012,Z2012⟩,⟨(R u121 Z2930 121),(R Z7396 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4181 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1376 91),(R Z5110 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2297,Z6178,Z2297,Z2297⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7663 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4416,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1590 91),Z5265,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z6554 u110 110),Z2582,Z2582⟩,⟨Z3417,(R Z7841 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z914,Z4674,Z914,Z914⟩,⟨(R u4 Z1831 4),(R Z5533 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6987,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4708,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z5579,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),(R Z7075 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4068 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1193 32),(R (R Z5021 u15 15) u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u120 Z2059 120),Z5861,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2955 57),(R Z7460 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4246,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1422 91),(R (R Z5162 u86 86) u107 107),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6310,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3232 u64 64),(R Z7731 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z735,Z4509,Z735,Z735⟩,⟨(R u32 Z1623 32),Z5311,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,Z6716,Z2660,Z2660⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z4915 u15 15) u86 86),Z1023,Z1023⟩,⟨Z1942,Z5685,Z1942,Z1942⟩,⟨(R u120 Z2893 120),Z7196,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4115 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5050 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6006,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),(R Z7511 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4293,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1478,Z5194,Z1478,Z1478⟩,⟨(R Z2453 u107 107),Z6394,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3317,(R Z7767 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z753,Z4548,Z753,Z753⟩,⟨(R Z1734 u42 42),Z5367,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2703 120),(R Z6862 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3559⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1090,(R Z4938 u15 15),Z1090,Z1090⟩,⟨Z1982,Z5729,Z1982,Z1982⟩,⟨(R u120 Z2910 120),(R Z7282 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4156 u86 86) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u74 74),(R Z5076 u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2212,(R Z6118 u74 74),Z2212,Z2212⟩,⟨Z3088,(R Z7627 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4380,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1515 32),Z5232,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6494,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3375,(R Z7819 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z859,(R Z4620 u107 107),Z859,Z859⟩,⟨Z1794,Z5410,Z1794,Z1794⟩,⟨(R u53 Z2735 53),Z6921,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z4978 u15 15),Z1155,Z1155⟩,⟨Z2021,(R Z5814 u107 107),Z2021,Z2021⟩,⟨(R u121 Z2934 121),Z7425,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4188 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),(R Z5127 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2316,Z6210,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z644,Z4470,Z644,Z644⟩,⟨Z1594,(R Z5279 u107 107),Z1594,Z1594⟩,⟨Z2601,(R Z6568 u64 64),Z2601,Z2601⟩,⟨Z3424,(R (R Z7850 u64 64) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R Z938 u27 27),Z4684,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z5540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z4727,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z5586,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7127 u64 64) u74 74),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4086 u15 15) u107 107),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u120 Z1218 120),(R (R Z5027 u15 15) u107 107),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u112 Z2065 112),Z5868,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2976 121),(R Z7473 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z493,Z4252,Z493,Z493⟩,⟨(R u91 Z1430 91),(R Z5169 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3237,(R Z7740 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z740,(R Z4518 u107 107),Z740,Z740⟩,⟨(R (R u32 Z1631 32) u64 64),Z5332,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2666,(R Z6763 u64 64),Z2666,Z2666⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4920 u15 15) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R u120 Z2898 120),Z7250,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z310,(R Z4119 u15 15),Z310,Z310⟩,⟨(R u121 Z1280 121),(R Z5057 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2176 106),Z6042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7540,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4304,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5200,Z1497,Z1497⟩,⟨(R u112 Z2488 112),Z6426,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3335,(R Z7781 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z757,(R Z4592 u107 107),Z757,Z757⟩,⟨(R u106 Z1749 106),Z5372,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2709 120),(R Z6877 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R Z4944 u15 15),Z1098,Z1098⟩,⟨Z1995,Z5745,Z1995,Z1995⟩,⟨(R u57 Z2917 57),(R Z7342 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4166 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1339 u74 74),(R Z5085 u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2252,(R Z6130 u74 74),Z2252,Z2252⟩,⟨Z3097,Z7634,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z626 78),Z4392,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1536 78),Z5250,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,(R Z7826 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z882,Z4632,Z882,Z882⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z6943,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R Z4996 u15 15),Z1161,Z1161⟩,⟨Z2026,Z5825,Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,Z4206,Z384,Z384⟩,⟨(R u91 Z1389 91),(R Z5133 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,Z6242,Z2321,Z2321⟩,⟨Z3178,(R Z7687 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z681 78),Z4482,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1598 91),(R Z5284 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2609,Z6642,Z2609,Z2609⟩,Z3443⟩,⟨⟨(R Z943 u27 27),Z4690,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5556 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z7018 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),Z4700,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5564,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7024,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3966,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z5003 u15 15) u107 107),Z1178,Z1178⟩,⟨(R (R Z2051 u48 48) u56 56),Z5831,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2945 121),(R Z7443 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4230,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z5140 u86 86),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6270,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3183,Z7702,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4496,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u32 Z1609 32),Z5291,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2634,Z6662,Z2634,Z2634⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z4904 u15 15) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨(R u117 Z2844 117),(R Z7155 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4092 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5034 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5966,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2981 121),(R (R Z7485 u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4272,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1459,(R Z5181 u86 86),Z1459,Z1459⟩,⟨(R u112 Z2431 112),Z6350,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u120 Z3292 120),(R Z7755 u110 110),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z746,Z4532,Z746,Z746⟩,⟨(R u65 Z1692 65),(R Z5354 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R Z6802 u110 110),Z2681,Z2681⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4928 u15 15) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),(R Z5719 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2903 120),(R Z7264 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z322,(R Z4134 u86 86),Z322,Z322⟩,⟨Z1302,(R Z5065 u86 86),Z1302,Z1302⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6078,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z3061,(R Z7566 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z589 68),Z4309,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1502 32),Z5207,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2499 112),Z6466,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3352,(R Z7795 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4610 u107 107),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1770,Z5394,Z1770,Z1770⟩,⟨(R u53 Z2723 53),(R Z6899 u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R Z4968 u15 15),Z1129,Z1129⟩,⟨Z2005,(R Z5793 u107 107),Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z7381,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4172 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1373 91),(R (R Z5106 u86 86) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z6166 u64 64) u74 74),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3102,(R Z7651 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z632 78),Z4410,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1557 32),Z5260,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,Z6545,Z2560,Z2560⟩,⟨Z3412,Z7834,Z3412,Z3412⟩⟩,⟨⟨Z905,Z4646,Z905,Z905⟩,⟨(R u4 Z1825 4),Z5529,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z6976,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5575,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,(R Z7031 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),(R Z4056 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1184 32),(R Z5009 u15 15),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5855,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2950 57),(R Z7452 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1412 32),(R Z5147 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2356,Z6302,Z2356,Z2356⟩,⟨(R Z3208 u110 110),(R Z7722 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z732,Z4506,Z732,Z732⟩,⟨(R u32 Z1617 32),Z5305,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,(R Z6708 u64 64),Z2649,Z2649⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R u68 Z1013 68),(R (R Z4910 u15 15) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5677 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4112 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R Z5046 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z5989,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),Z7501,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4284,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5190 u86 86),Z1471,Z1471⟩,⟨Z2442,Z6374,Z2442,Z2442⟩,⟨(R u112 Z3302 112),(R Z7762 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z750,Z4542,Z750,Z750⟩,⟨(R u65 Z1703 65),Z5362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2697 120),(R Z6838 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R Z4934 u15 15),Z1081,Z1081⟩,⟨(R Z1976 u110 110),(R Z5724 u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2907 120),(R Z7277 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z330,(R Z4146 u86 86),Z330,Z330⟩,⟨Z1313,(R Z5071 u86 86),Z1313,Z1313⟩,⟨Z2198,(R Z6106 u74 74),Z2198,Z2198⟩,⟨(R Z3075 u64 64),Z7615,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨Z1509,Z5227,Z1509,Z1509⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6490 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3359,(R Z7811 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4615 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5406,Z1779,Z1779⟩,⟨(R u53 Z2728 53),Z6912,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z4974 u15 15),Z1146,Z1146⟩,⟨Z2014,(R Z5808 u107 107),Z2014,Z2014⟩,⟨(R u121 Z2931 121),(R Z7422 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4182 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1377 91),(R Z5112 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2299,Z6193,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z637,Z4418,Z637,Z637⟩,⟨(R u91 Z1591 91),Z5266,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R Z6556 u110 110),Z2584,Z2584⟩,⟨Z3418,(R Z7842 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z915 u86 86),Z4676,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1833 4),Z5534,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z6988 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4722,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z5580,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),(R Z7076 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4076 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1196 32),(R (R Z5023 u15 15) u107 107),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2060,Z5862,Z2060,Z2060⟩,⟨(R u121 Z2973 121),(R Z7467 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4247,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1423 91),(R (R Z5163 u86 86) u107 107),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R Z3233 u64 64),(R Z7732 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z736,Z4510,Z736,Z736⟩,⟨(R (R u32 Z1628 32) u64 64),Z5312,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,Z6725,Z2661,Z2661⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4916 u15 15) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z5686,Z1945,Z1945⟩,⟨(R u120 Z2895 120),(R Z7237 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4116 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5054 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),(R Z6030 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R Z7518 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,Z5196,Z1481,Z1481⟩,⟨(R u112 Z2485 112),Z6402,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3319,(R Z7768 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z754,Z4550,Z754,Z754⟩,⟨(R Z1736 u42 42),Z5368,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2704 120),Z6866,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3858,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1093,(R Z4940 u15 15),Z1093,Z1093⟩,⟨Z1984,Z5730,Z1984,Z1984⟩,⟨(R u120 Z2911 120),(R Z7286 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4158 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,(R Z5077 u86 86),Z1336,Z1336⟩,⟨Z2215,(R Z6122 u74 74),Z2215,Z2215⟩,⟨Z3093,(R (R Z7629 u64 64) u110 110),Z3093,Z3093⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4386 u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6506,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z7820,Z3376,Z3376⟩⟩,⟨⟨Z864,Z4626,Z864,Z864⟩,⟨Z1797,Z5411,Z1797,Z1797⟩,⟨(R u53 Z2736 53),Z6934,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,(R Z4991 u15 15),Z1157,Z1157⟩,⟨Z2023,(R Z5815 u107 107),Z2023,Z2023⟩,⟨(R u121 Z2936 121),Z7428,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4190,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1386 91),(R (R Z5129 u86 86) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2318,Z6226,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7682 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z645,Z4472,Z645,Z645⟩,⟨Z1595,(R Z5280 u107 107),Z1595,Z1595⟩,⟨Z2602,Z6578,Z2602,Z2602⟩,⟨Z3425,(R (R Z7851 u64 64) u110 110),Z3425,Z3425⟩⟩,⟨⟨Z940,Z4685,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5541,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z7005 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z4728,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),(R Z5654 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7129 u74 74),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z225,(R (R Z4088 u15 15) u107 107),Z225,Z225⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5028 u15 15) u107 107),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u120 Z2066 120),Z5872,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2977 121),Z7476,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4258,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1436,(R Z5170 u86 86),Z1436,Z1436⟩,⟨Z2418,(R Z6334 u110 110),Z2418,Z2418⟩,⟨Z3256,(R Z7747 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z741,(R Z4520 u107 107),Z741,Z741⟩,⟨(R (R u32 Z1632 32) u64 64),Z5337,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨Z1044,(R Z4921 u15 15),Z1044,Z1044⟩,⟨Z1963,Z5701,Z1963,Z1963⟩,⟨(R u120 Z2899 120),Z7252,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z315,(R Z4120 u15 15),Z315,Z315⟩,⟨Z1288,(R Z5059 u86 86),Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u110 110),Z6046,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z3036 121),Z7543,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4305,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5202,Z1498,Z1498⟩,⟨(R u112 Z2489 112),Z6442,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3337,(R Z7786 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4598 u107 107),Z758,Z758⟩,⟨(R u106 Z1752 106),(R Z5387 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2710 120),(R (R Z6880 u64 64) u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3862,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1099,(R Z4949 u15 15),Z1099,Z1099⟩,⟨Z1998,Z5750,Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z7352 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4167 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1340 u74 74),(R Z5086 u86 86),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6142 u74 74),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3098,Z7640,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z627 78),Z4398,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1545 78),Z5255,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6533,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z7827 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z885,Z4638,Z885,Z885⟩,⟨(R Z1815 u107 107),Z5521,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2740 117),(R Z6945 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R Z4997 u15 15),Z1163,Z1163⟩,⟨Z2027,Z5826,Z2027,Z2027⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4210,Z387,Z387⟩,⟨(R u91 Z1390 91),(R Z5135 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,Z6250,Z2332,Z2332⟩,⟨(R Z3179 u64 64),Z7688,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4484,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1599,Z5286,Z1599,Z1599⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,Z3446⟩,⟨⟨(R u91 Z948 91),Z4691,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),(R Z5557 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7019,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30071 ok30071)
