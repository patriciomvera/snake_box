import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s24125 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178845) (lf 90117) (lf 90117)) (node (lf 1297054836638023696) (lf 9298122870339612098590) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1679437) (lf 124806918537272) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 1153049060304551992) (lf 2056363) (lf 2056363))) (node (node (lf 1384581) (lf 1080950781048127518) (lf 1384581) (lf 1384581)) (node (lf 1400995) (lf 7896125300132025040954) (lf 1400995) (lf 1400995)) (node (lf 14430134467) (lf 1153022669072302092) (lf 14430134467) (lf 14430134467)) (lf 2007251)) (node (node (lf 1204243) (lf 963882479503720524) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9372081023002843512934) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020317460381850) (lf 6494001592850987663380) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9445854497302006923448)) (node (node (lf 50031738707979) (lf 1117018060974129252) (lf 50031738707979) (lf 50031738707979)) (node (lf 401441) (lf 137998776369174) (lf 401441) (lf 401441)) (node (lf 108203214782563847118798886) (lf 8191075029336124031002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293461))) (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 9298275992726942973982) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14966988999) (lf 124807723843652) (lf 14966988999) (lf 14966988999)) (node (lf 1941733) (lf 140750642446404) (lf 1941733) (lf 1941733))) (node (node (lf 10403029131) (lf 981880385204600878) (lf 10403029131) (lf 10403029131)) (node (lf 15906250893) (lf 8486529196882861523002) (lf 15906250893) (lf 15906250893)) (node (lf 134154915709076) (lf 7674521152677973508110) (lf 134154915709076) (lf 134154915709076)) (lf 8121131061)) (node (node (lf 10182836929063844724740) (lf 1135019265209892940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 1022431474018287628) (lf 12416606359) (lf 12416606359)) (node (lf 2089183) (lf 8191291198819703324692) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548)) (node (node (lf 10805797005) (lf 1135039055815114757) (lf 10805797005) (lf 10805797005)) (node (lf 15369609413) (lf 1022407286104293408) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243881) (lf 8560081971703559094304) (lf 62129454243881) (lf 62129454243881)) (lf 3178789))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 9371864819434403758126) (lf 15503532199) (lf 15503532199)) (node (lf 62127843418185) (lf 140754334384208) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1153049061915164752) (lf 17114718383) (lf 17114718383))) (node (node (lf 1679501) (lf 981883680853491717) (lf 1679501) (lf 1679501)) (node (lf 131403519221927) (lf 9371927886321861476428) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191327264458147414166) (lf 1153012773601722382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479)) (node (node (lf 10671562903) (lf 1135024762768031830) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 124807187382286) (lf 12416622761) (lf 12416622761)) (node (lf 14564335777) (lf 7674566193072293806102) (lf 14564335777) (lf 14564335777)) (lf 17249018097)) (node (node (lf 18144022454295) (lf 1144052852877934716) (lf 18144022454295) (lf 18144022454295)) (node (lf 1646665) (lf 1022418281489170468) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1044923081460252704) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 335877) (lf 112159246352389) (lf 335877) (lf 335877)) (node (lf 11342766245) (lf 9371783757939645825076) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579145) (lf 6493893502061884063756) (lf 132505178579145) (lf 132505178579145)) (lf 132506789224625)) (node (node (lf 3288473613) (lf 963872583899070522) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 9298276023513268551766) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043033) (lf 1153043559927758862) (lf 136903762043033) (lf 136903762043033)) (lf 13872496543863466164312)) (node (node (lf 5972959257) (lf 1135026961187028997) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 1022431474555158548) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 7674737329858134196246) (lf 57731139018789) (lf 57731139018789)) (lf 3326217)) (node (node (lf 6375596055) (lf 8855274911780210950174) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 1044959919260631078) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1044926379995136038) (lf 909387) (lf 909387)) (lf 3178833)))) (node (node (node (node (lf 90119) (lf 3342685) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 8855419026968287068190) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 124807724630084) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 972891881338503248) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 1144001175226662917) (lf 1646737) (lf 1646737)) (node (lf 12550791339) (lf 8855355991966666555450) (lf 12550791339) (lf 12550791339)) (node (lf 14564352197) (lf 8191291194421656813580) (lf 14564352197) (lf 14564352197)) (lf 2023635)) (node (node (lf 5570207763) (lf 1026932871938015237) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741415444) (lf 1022395190134030348) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 191323345494092) (lf 792714904452071444) (lf 191323345494092) (lf 191323345494092)) (lf 1040507)) (node (node (lf 10404369013426501148682) (lf 1144039658604183652) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13356277955) (lf 1022405086678351898) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 8560226083593100328986) (lf 131407143297191) (lf 131407143297191)) (lf 3227927))) (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 9150395804158429397038) (lf 15369281699) (lf 15369281699)) (node (lf 14966939847) (lf 140754334285892) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 8560226107782356140102) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 1080959577006932014) (lf 11476885643) (lf 11476885643)) (node (lf 846773498378748044) (lf 9298194943326812946490) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 48934106488855) (lf 6789095451536813932558) (lf 48934106488855) (lf 48934106488855)) (lf 16712114405)) (node (node (lf 12147925139) (lf 1144026464598868044) (lf 12147925139) (lf 12147925139)) (node (lf 16577257623) (lf 1022439170599796748) (lf 16577257623) (lf 16577257623)) (node (lf 17114587355) (lf 1044916484390486036) (lf 17114587355) (lf 17114587355)) (lf 2089087)) (node (node (lf 12684845197) (lf 1144046255673950320) (lf 12684845197) (lf 12684845197)) (node (lf 12027664485213765386246) (lf 124807187529760) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 1153022670414479392) (lf 62129454227497) (lf 62129454227497)) (lf 3309861))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 8486285992611741450374) (lf 9371927869829187059758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716465226405969936) (lf 140752723837016) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 1153043564893814872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96216999387275) (lf 1035926877187244037) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 9371972922318135263308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 846777894545326094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114800375)) (node (node (lf 14429642899) (lf 1026940568519524357) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1044959917650018318) (lf 16711622809) (lf 16711622809)) (node (lf 122060287901856) (lf 1153009475603660822) (lf 122060287901856) (lf 122060287901856)) (lf 3227907)) (node (node (lf 18144022421519) (lf 9371729702649489375262) (lf 18144022421519) (lf 18144022421519)) (node (lf 7047028807) (lf 1022435873675477028) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 1153018272636338212) (lf 136904835899561) (lf 136904835899561)) (lf 3195205))) (node (node (node (lf 598033) (lf 138547525812229) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 9150548929844295155764) (lf 11879653541) (lf 11879653541)) (node (lf 16174948553) (lf 7674512144379207122956) (lf 16174948553) (lf 16174948553)) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 1035930177802911802) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 9371972930014716657754) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 7969669061156398088212) (lf 16711885001) (lf 16711885001)) (lf 136905775456473)) (node (node (lf 12416393367) (lf 1144034161046044762) (lf 12416393367) (lf 12416393367)) (node (lf 483375) (lf 140754333892628) (lf 483375) (lf 483375)) (node (lf 107598678076771388835266596) (lf 8560226081394077073430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260685)) (node (node (lf 87421577519247) (lf 7896125284738862252062) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638143177) (lf 124807187660848) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1153029268558086192) (lf 1958125) (lf 1958125)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 8486529181489698734110) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 15235252316) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 140751985410136) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 810743599364210734) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879669925) (lf 8486466146488078221370) (lf 11879669925) (lf 11879669925)) (node (lf 14564237461) (lf 140746884349964) (lf 14564237461) (lf 14564237461)) (lf 2056371)) (node (node (lf 10403111059) (lf 1035940073541779532) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022405085738827788) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451359) (lf 972880883537870868) (lf 69825364451359) (lf 69825364451359)) (lf 2089211)) (node (node (lf 14698143899) (lf 1080990361923141639) (lf 14698143899) (lf 14698143899)) (node (lf 11953832472922519257092) (lf 1022418280818081818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 1153049058291286042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195163))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 8043618181331607306286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845455) (lf 1044959921408114758) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 140750776664134) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 1135002772535476270) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062952877562298508) (lf 9372026955618059157562) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 122610110881991) (lf 6493974567954688507918) (lf 122610110881991) (lf 122610110881991)) (lf 2072821)) (node (node (lf 1253525) (lf 1026938371845161046) (lf 1253525) (lf 1253525)) (node (lf 135251876954262) (lf 1022398488803180558) (lf 135251876954262) (lf 135251876954262)) (node (lf 17114587295) (lf 1153049057888632852) (lf 17114587295) (lf 17114587295)) (lf 1153061709118619886)) (node (node (lf 12684796045) (lf 1135043454465704056) (lf 12684796045) (lf 12684796045)) (node (lf 13490512067) (lf 1022435873407041568) (lf 13490512067) (lf 13490512067)) (node (lf 108807751488355205353373736) (lf 7674737335355692335136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326247))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 9150666020136072118318) (lf 3825541159) (lf 3825541159)) (node (lf 1712333) (lf 17180680284) (lf 1712333) (lf 1712333)) (lf 13577312605488242360368)) (node (node (lf 11745353871) (lf 1116991671687872519) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 9372026965513663807564) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495359512) (lf 1153029266276384782) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783975)) (node (node (lf 1677910037) (lf 1035947769988956250) (lf 1677910037) (lf 1677910037)) (node (lf 1126003273486450858) (lf 1022405086275698708) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140751985574048) (lf 8191147084731138834454) (lf 140751985574048) (lf 140751985574048)) (lf 3514795)) (node (node (lf 52229017165839) (lf 8855247890182446678046) (lf 52229017165839) (lf 52229017165839)) (node (lf 5973352521) (lf 140752723410980) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 8191291207615796346916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 79791760605869320014184452) (lf 918821190502694917) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 9150611980239078457396) (lf 15637815465) (lf 15637815465)) (node (lf 5839151171) (lf 8559964867118130970636) (lf 5839151171) (lf 5839151171)) (lf 974965)) (node (node (lf 14026940559) (lf 1116994971095728186) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 9372081016405773746266) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961290) (lf 6493974571253223391252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956185305)) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 1040431) (lf 1022408384944848918) (lf 1040431) (lf 1040431)) (node (lf 9003074085041039229124) (lf 999881586957320214) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211535)) (node (node (lf 720663361889681550) (lf 8855355976573503766558) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13758980291) (lf 124806381666352) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1044931877553274928) (lf 1941675) (lf 1941675)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 9371981904228622581790) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027697804) (lf 17181925564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177933) (lf 140752388063326) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812062219) (lf 918829990421299246) (lf 1812062219) (lf 1812062219)) (node (lf 12685025445) (lf 8486484160886587736122) (lf 12685025445) (lf 12685025445)) (node (lf 118761350267028) (lf 1153002877996924942) (lf 118761350267028) (lf 118761350267028)) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 1117004865827602437) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1022418279878557708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587355) (lf 1153029266679037972) (lf 17114587355) (lf 17114587355)) (lf 14020088513050675347548)) (node (node (lf 14698111115) (lf 1135033558995271782) (lf 14698111115) (lf 14698111115)) (node (lf 13758931139) (lf 1022435873004388378) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498697) (lf 6494001599448057430048) (lf 57731273498697) (lf 57731273498697)) (lf 3211553))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 10847144904496058220550) (lf 9150422825756193669166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1071978771065159822) (lf 124808529150032) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 1044949469739319376) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 837768495663366196) (lf 1155211) (lf 1155211)) (node (lf 3154436111) (lf 8855401037858544992332) (lf 3154436111) (lf 3154436111)) (node (lf 118211661586583) (lf 720654011879129102) (lf 118211661586583) (lf 118211661586583)) (lf 2007221)) (node (node (lf 10256524826167014998022) (lf 1080981567373705302) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120639541) (lf 1022407284896333838) (lf 8120639541) (lf 8120639541)) (node (lf 17248805073) (lf 8559982887014198624278) (lf 17248805073) (lf 17248805073)) (lf 17249067257)) (node (node (lf 103364831690892) (lf 1144050653250650119) (lf 103364831690892) (lf 103364831690892)) (node (lf 14430036163) (lf 1044959918857977888) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803303) (lf 1153035864554209312) (lf 136905372803303) (lf 136905372803303)) (lf 3522869))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 7046766629) (lf 9372080992216517935150) (lf 7046766629) (lf 7046766629)) (node (lf 1974481) (lf 140752723886174) (lf 1974481) (lf 1974481)) (lf 132507057856689)) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 9298140915524447191126) (lf 11879702697) (lf 11879702697)) (node (lf 16711885015) (lf 8560262105793049591822) (lf 16711885015) (lf 16711885015)) (lf 2023655)) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 1022418280415428628) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 1153022669743390742) (lf 1892579) (lf 1892579)) (lf 3211529)) (node (node (lf 2080595983) (lf 7896044219945569435678) (lf 2080595983) (lf 2080595983)) (node (lf 14027399367) (lf 1022425978204897318) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 1153022670817132582) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663))) (node (node (node (lf 1384583) (lf 981871589111578654) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 9372026952319524274228) (lf 3959775267) (lf 3959775267)) (node (lf 1794259) (lf 7674638245168773726220) (lf 1794259) (lf 1794259)) (lf 111830139851395718072385586)) (node (node (lf 11879587985) (lf 1144016568860000314) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 9372063007504822370404) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 7305649324896429572116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445854497302812360920)) (node (node (lf 1269787) (lf 1080989262411497479) (lf 1269787) (lf 1269787)) (node (lf 8523309087) (lf 1022425977131155478) (lf 8523309087) (lf 8523309087)) (node (lf 9003074083391570215076) (lf 1153049058022850582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178773)) (node (node (lf 999887088878010510) (lf 8043744273325080887326) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1794251) (lf 124807187726392) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 140750106329144) (lf 1958059) (lf 1958059)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 1319071) (lf 9371909846634584522782) (lf 1319071) (lf 1319071)) (node (lf 51132727140421) (lf 1044959920468590648) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 140750643232836) (lf 1663147) (lf 1663147))) (node (node (lf 1646725) (lf 1116979578067157022) (lf 1646725) (lf 1646725)) (node (lf 1532075) (lf 8043699252721969889338) (lf 1532075) (lf 1532075)) (node (lf 14430134419) (lf 140750105968652) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 1543675923) (lf 981896874993221637) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 9372063014101892137072) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956382669815962) (lf 7305703368091958116372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854496202495295672)) (node (node (lf 10404224882845061103626) (lf 1135032458745249797) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3825606689) (lf 1022439171270885398) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563297027211302) (lf 8560027925209495666714) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326229))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 10773348927599102173188) (lf 9372062969021915398174) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027382927) (lf 1022439174357893188) (lf 14027382927) (lf 14027382927)) (node (lf 2072813) (lf 1153049061109858372) (lf 2072813) (lf 2072813))) (node (node (lf 10403045515) (lf 981880385338818606) (lf 10403045515) (lf 10403045515)) (node (lf 12684927117) (lf 9371972912422530613306) (lf 12684927117) (lf 12684927117)) (node (lf 1761367) (lf 675618015605342222) (lf 1761367) (lf 1761367)) (lf 8389566565)) (node (node (lf 1243022085866012676) (lf 1135019265344110668) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416508055) (lf 1022435872064864268) (lf 12416508055) (lf 12416508055)) (node (lf 1826975) (lf 8560226080294565445652) (lf 1826975) (lf 1826975)) (lf 1153060609606975724)) (node (node (lf 12684894363) (lf 1135039056419192944) (lf 12684894363) (lf 12684894363)) (node (lf 8412634141899923931268) (lf 1022408385615937568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 1153018272367902752) (lf 66527500754985) (lf 66527500754985)) (lf 3195173))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 9150548926545760272430) (lf 11745419427) (lf 11745419427)) (node (lf 62127843418129) (lf 138003205554264) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 999917870841036888) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 981883683873701940) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 8486529206778466173004) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 7674638246268285353998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800679)) (node (node (lf 118208171548823) (lf 1135024762902249558) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 1022425976594284558) (lf 12416622745) (lf 12416622745)) (node (lf 17248755873) (lf 7969714098252183502870) (lf 17248755873) (lf 17248755873)) (lf 1157564759124410608)) (node (node (lf 18144022454287) (lf 6862972508620426952734) (lf 18144022454287) (lf 18144022454287)) (node (lf 4899528773) (lf 124807187562532) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 140748226527264) (lf 132506789388489) (lf 132506789388489)) (lf 3522881))) (node (node (node (lf 598021) (lf 119855827861509) (lf 598021) (lf 598021)) (node (lf 11879653543) (lf 7896125296833490157620) (lf 11879653543) (lf 11879653543)) (node (lf 16174948557) (lf 1152999579327774732) (lf 16174948557) (lf 16174948557)) (lf 141303419117745)) (node (node (lf 5435957261) (lf 981886979388424197) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 9372062999808240975958) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777865) (lf 1153049057485979662) (lf 1777865) (lf 1777865)) (lf 13872496543863466164280)) (node (node (lf 5973155865) (lf 1135026961791287386) (lf 5973155865) (lf 5973155865)) (node (lf 1548469) (lf 124804502618132) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280644) (lf 8560181045397803286550) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178765)) (node (node (lf 88521357615255) (lf 9150422816960100646942) (lf 88521357615255) (lf 88521357615255)) (node (lf 15638012101) (lf 140752723427366) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 140748629180454) (lf 909355) (lf 909355)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 9150566932148176764958) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 124807858847814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 999913479102775376) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 1144001175697211422) (lf 1384601) (lf 1384601)) (node (lf 11745452171) (lf 9150503897146556252218) (lf 11745452171) (lf 11745452171)) (node (lf 14564352149) (lf 8560226075896518934540) (lf 14564352149) (lf 14564352149)) (lf 2023603)) (node (node (lf 1812127763) (lf 1026932874152804428) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1022398488668962828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 8560081965106489327636) (lf 1826911) (lf 1826911)) (lf 1007707)) (node (node (lf 10671579283) (lf 1144039658738401380) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 1022407285701640218) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1153035864151556122) (lf 135805189808295) (lf 135805189808295)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 12148088997) (lf 9371756733043346669614) (lf 12148088997) (lf 12148088997)) (node (lf 13624729743) (lf 1022431477910601798) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 1153035867104346182) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 1116988374025961518) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877965000868) (lf 9371981919621785370682) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232641372183) (lf 7305604285601620901902) (lf 52232641372183) (lf 52232641372183)) (lf 2040053)) (node (node (lf 1220755) (lf 981902372551442437) (lf 1220755) (lf 1220755)) (node (lf 135252279705766) (lf 1044959917515800588) (lf 135252279705766) (lf 135252279705766)) (node (lf 14967070879) (lf 140747421220884) (lf 14967070879) (lf 14967070879)) (lf 14093884496544902529118)) (node (node (lf 10805747853) (lf 1144046255204073479) (lf 10805747853) (lf 10805747853)) (node (lf 12027736542807803314182) (lf 1022424878290599968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642313) (lf 936852087324147744) (lf 66528037642313) (lf 66528037642313)) (lf 3162407))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 8486529190285791756334) (lf 1384489) (lf 1384489)) (node (lf 1513271052884082704) (lf 140754334449752) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13577312605488510992432) (lf 140752387293276) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745239183) (lf 1035926879402246196) (lf 11745239183) (lf 11745239183)) (node (lf 1071953480082866318) (lf 8855473095452583051340) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1777753) (lf 8560117990604973473806) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 14429708439) (lf 1026940570734198874) (lf 14429708439) (lf 14429708439)) (node (lf 1116994424494424216) (lf 140752723230734) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140752388292768) (lf 7674584207470803320854) (lf 140752388292768) (lf 140752388292768)) (lf 3293443)) (node (node (lf 2214846487) (lf 6862999530218191224862) (lf 2214846487) (lf 2214846487)) (node (lf 5436416069) (lf 124805576359972) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 1153022670682914852) (lf 136905372803273) (lf 136905372803273)) (lf 3227973))) (node (node (node (lf 335897) (lf 139647037456389) (lf 335897) (lf 335897)) (node (lf 12416524453) (lf 9371909858729212428340) (lf 12416524453) (lf 12416524453)) (node (lf 16174948497) (lf 8559955859918876213260) (lf 16174948497) (lf 16174948497)) (lf 9445818464107209818288)) (node (node (lf 9731956877) (lf 1035930177937129530) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 9371981937213971415130) (lf 1482931) (lf 1482931)) (node (lf 16711884953) (lf 8559964871516177481748) (lf 16711884953) (lf 16711884953)) (lf 136905775456441)) (node (node (lf 14563877015) (lf 1144034160575987719) (lf 14563877015) (lf 14563877015)) (node (lf 483359) (lf 1022401787874983958) (lf 483359) (lf 483359)) (node (lf 134705812644005) (lf 1153035863883120662) (lf 134705812644005) (lf 134705812644005)) (lf 3293453)) (node (node (lf 122606218076311) (lf 8043699237328807100446) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663051) (lf 1022425978875985968) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 1153030368069730352) (lf 1941731) (lf 1941731)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8855464062964560855070) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 16845865052) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 122058407919708) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 837765197128482862) (lf 1138699) (lf 1138699)) (node (lf 11879669901) (lf 8855401027962940342330) (lf 11879669901) (lf 11879669901)) (node (lf 16443449493) (lf 8560289126291302236172) (lf 16443449493) (lf 16443449493)) (lf 1859795)) (node (node (lf 12013723795) (lf 1080976068271767557) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1022407284762116108) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 1044938477575929876) (lf 69825364418591) (lf 69825364418591)) (lf 2056411)) (node (node (lf 12550627475) (lf 1080990363466727526) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1022424877887946778) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 6493992592248802672672) (lf 1908841) (lf 1908841)) (lf 3244315))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8412553062806469427246) (lf 1368103) (lf 1368103)) (node (lf 1071978771065159878) (lf 140752723689542) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114734831) (lf 8560289158177139441734) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797105876965343236) (lf 1135002772669693998) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877964951692) (lf 9372062984415078187066) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122610110881943) (lf 6789122473134578204686) (lf 122610110881943) (lf 122610110881943)) (lf 16980549813)) (node (node (lf 12147957909) (lf 1035945570965700694) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 1022399588314824718) (lf 1515577) (lf 1515577)) (node (lf 14967054545) (lf 6789095455934860443670) (lf 14967054545) (lf 14967054545)) (lf 1153061709118619870)) (node (node (lf 846764701211852940) (lf 1135043454599921784) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14430052551) (lf 124805307924512) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404901) (lf 8560181050895361425440) (lf 132506789404901) (lf 132506789404901)) (lf 3309867))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 9298239972726016966702) (lf 7046766631) (lf 7046766631)) (node (lf 16174948557) (lf 17181728860) (lf 16174948557) (lf 16174948557)) (lf 13577312604388730732592)) (node (node (lf 6420178585566483398790) (lf 1116991672695062580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 9372062994310682837068) (lf 7583703087) (lf 7583703087)) (node (lf 12691900403601495359512) (lf 1153030365788028942) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783959)) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486385306) (lf 1022407285298987028) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 827491) (lf 1153018271696814102) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 6375612447) (lf 9150395795362336374814) (lf 6375612447) (lf 6375612447)) (node (lf 7047094345) (lf 140754334023716) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 8560226089090658467876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211591))) (node (node (node (lf 1106053) (lf 918821194462494750) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 5839151123) (lf 7674566187574735667212) (lf 5839151123) (lf 5839151123)) (lf 958547)) (node (node (lf 10805715085) (lf 1135009369000722437) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 9150621013826612281444) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 7674566191972782178324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956185273)) (node (node (lf 12416458905) (lf 1035953267681312868) (lf 12416458905) (lf 12416458905)) (node (lf 1040415) (lf 1022413882503069718) (lf 1040415) (lf 1040415)) (node (lf 9003074085041039229092) (lf 1044917583902113814) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303)) (node (node (lf 8191075032088930599054) (lf 9150503881753393463326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 140749300269104) (lf 1958115) (lf 1958115)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 9150666011339979096094) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1062962225558880396) (lf 1022425980218163268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974509) (lf 140753059151976) (lf 1974509) (lf 1974509))) (node (node (lf 2885902347) (lf 918829990555516974) (lf 2885902347) (lf 2885902347)) (node (lf 11879620749) (lf 8855419042361449857082) (lf 11879620749) (lf 11879620749)) (node (lf 134154915823764) (lf 6493929531958414721038) (lf 134154915823764) (lf 134154915823764)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 1117004866700378188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 124807187365900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827031) (lf 7674737328758622568468) (lf 1827031) (lf 1827031)) (lf 1711436586065756268)) (node (node (lf 14698373275) (lf 1144040757645852677) (lf 14698373275) (lf 14698373275)) (node (lf 15369543875) (lf 137999044804634) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 7305658338692754096160) (lf 57731273498665) (lf 57731273498665)) (lf 3244321))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 10847144907794660253702) (lf 9297996778346138517550) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1071978771065127054) (lf 1044959922079203408) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958119) (lf 140751447752784) (lf 1958119) (lf 1958119))) (node (node (lf 13758472331) (lf 918833285130780677) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510375) (lf 9150548943038434689100) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976533143) (lf 8560009904213916385294) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 84023517438318590189256710) (lf 1117010364258517078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119913) (lf 1022408384407977998) (lf 66524279119913) (lf 66524279119913)) (node (lf 14966988961) (lf 6493974572352735019030) (lf 14966988961) (lf 14966988961)) (lf 17249067249)) (node (node (lf 103364428988556) (lf 1144050653854679160) (lf 103364428988556) (lf 103364428988556)) (node (lf 15503777987) (lf 140752723378208) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404873) (lf 8560262115688654241824) (lf 132506789404873) (lf 132506789404873)) (lf 3277113))) (node (node (node (lf 204807) (lf 3441023) (lf 204807) (lf 204807)) (node (lf 3825606697) (lf 7527109350565335220276) (lf 3825606697) (lf 3825606697)) (node (lf 1712273) (lf 140753059471464) (lf 1712273) (lf 1712273)) (lf 141303419347121)) (node (node (lf 3288473615) (lf 1144013269854748679) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 9371927891819419615318) (lf 11879702673) (lf 11879702673)) (node (lf 14564384921) (lf 1153040261392826382) (lf 14564384921) (lf 14564384921)) (lf 2023639)) (node (node (lf 3825410069) (lf 1117012562409111557) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 124807187431444) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 936852086653059094) (lf 1859779) (lf 1859779)) (lf 3227913)) (node (node (lf 6375596059) (lf 8043618172535514284062) (lf 6375596059) (lf 6375596059)) (node (lf 14564270279) (lf 1022431475763118118) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 140750106181670) (lf 909421) (lf 909421)) (lf 3375437))) (node (node (node (lf 1646727) (lf 981871589245796382) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 9298276004821570879540) (lf 3959775243) (lf 3959775243)) (node (lf 1728707) (lf 7969786150348663422988) (lf 1728707) (lf 1728707)) (lf 2023669)) (node (node (lf 14027071633) (lf 1144016568994218042) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 9372081021903331885156) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868874) (lf 7674584206371291693076) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 9445854497302812360888)) (node (node (lf 50029859659795) (lf 1080989263955099748) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523210783) (lf 1022431474689376278) (lf 8523210783) (lf 8523210783)) (node (lf 1892455) (lf 6789122479731647971354) (lf 1892455) (lf 1892455)) (lf 3195157)) (node (node (lf 999886538786652302) (lf 8412679154799943008286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663115) (lf 1022425979412856888) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 1153029269094957112) (lf 1859787) (lf 1859787)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (node (lf 1319065) (lf 8412697169198452523038) (lf 1319065) (lf 1319065)) (node (lf 44535388872717) (lf 140752723574840) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 1044943977818423366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1253521) (lf 1134993975837704197) (lf 1253521) (lf 1253521)) (node (lf 1400971) (lf 8412634134196832010298) (lf 1400971) (lf 1400971)) (node (lf 14698569923) (lf 1153029266142167052) (lf 14698569923) (lf 14698569923)) (lf 2056439)) (node (node (lf 1812111379) (lf 981896877879017548) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 9372081028500401651824) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605901) (lf 7674638249566820237332) (lf 68725718605901) (lf 68725718605901)) (lf 2056315)) (node (node (lf 10404368998033136959498) (lf 1135032459349426276) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175925618933792) (lf 1044959918186889238) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777063) (lf 1153018271965249562) (lf 131407277777063) (lf 131407277777063)) (lf 3162391))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 11342749859) (lf 9372080983420424912926) (lf 11342749859) (lf 11342749859)) (node (lf 14966988943) (lf 1044959921273897028) (lf 14966988943) (lf 14966988943)) (node (lf 1941709) (lf 7969930297422576746566) (lf 1941709) (lf 1941709))) (node (node (lf 11476787339) (lf 1026916381478387758) (lf 11476787339) (lf 11476787339)) (node (lf 15906152589) (lf 8855473085556978401338) (lf 15906152589) (lf 15906152589)) (node (lf 52232775721031) (lf 8559964868217642598414) (lf 52232775721031) (lf 52232775721031)) (lf 8389566517)) (node (node (lf 1243022086067363844) (lf 1144026463994478597) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16577405079) (lf 124803965747212) (lf 16577405079) (lf 16577405079)) (node (lf 17114587295) (lf 1153035863748902932) (lf 17114587295) (lf 17114587295)) (lf 9445872513900345131196)) (node (node (lf 10403094669) (lf 1135039056553410672) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 846777895753285664) (lf 66528037642341) (lf 66528037642341)) (lf 3227941))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 9371909855430677545006) (lf 15503515811) (lf 15503515811)) (node (lf 1513271052884082760) (lf 1022439175700070488) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 1044953867785830488) (lf 1974385) (lf 1974385))) (node (node (lf 81604190059559036492267526) (lf 1026919677798285317) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 792729753094504590) (lf 8855464088253328293964) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076770979996205891734) (lf 8191147080333092323342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800663)) (node (node (lf 14429659287) (lf 1144031962022789206) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1022431474152505358) (lf 16711622837) (lf 16711622837)) (node (lf 17248690337) (lf 720658409925640214) (lf 17248690337) (lf 17248690337)) (lf 3162371)) (node (node (lf 2214846491) (lf 7527055295275178770462) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 1022425978070679588) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 1153043561135718432) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 204817) (lf 131950455947269) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 9150503893848021368884) (lf 12416524455) (lf 12416524455)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (lf 9445818464107210014928)) (node (node (lf 3288604689) (lf 981886982274367546) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9372081014206750490710) (lf 1466419) (lf 1466419)) (node (lf 2040025) (lf 6493929535256949604372) (lf 2040025) (lf 2040025)) (lf 13872496543863466033208)) (node (node (lf 10268893333) (lf 1135026961925505114) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 1044959918052671508) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1153030366324899862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149)) (node (node (lf 88521357582479) (lf 9297996769550045495326) (lf 88521357582479) (lf 88521357582479)) (node (lf 14564335817) (lf 140754334040102) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1153022671488221232) (lf 614443) (lf 614443)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 9298140884738121613342) (lf 2886000675) (lf 2886000675)) (node (lf 100344827885064449117683724) (lf 124808529936464) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 1044949475376562256) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646745) (lf 1144001175226662919) (lf 1646745) (lf 1646745)) (node (lf 12550758563) (lf 9298077849736501100602) (lf 12550758563) (lf 12550758563)) (node (lf 14161584277) (lf 1153035863212032012) (lf 14161584277) (lf 14161584277)) (lf 2056419)) (node (node (lf 10134659219) (lf 1035940071326973957) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1022399588180606988) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451415) (lf 1153018271562596372) (lf 69825364451415) (lf 69825364451415)) (lf 1007675)) (node (node (lf 10671579275) (lf 1080990361923141637) (lf 10671579275) (lf 10671579275)) (node (lf 14161600707) (lf 1022408385213284378) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 8560262112390119358490) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 15369314469) (lf 7527109347266800336942) (lf 15369314469) (lf 15369314469)) (node (lf 14966939791) (lf 1022435875957178438) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 8560262136579375169606) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 1116988373152940039) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280492531852) (lf 9150666026733141884986) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 103367511432038939215151126) (lf 7674539167076483022862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712114357)) (node (node (lf 12147925139) (lf 981902375571374166) (lf 12147925139) (lf 12147925139)) (node (lf 135252279705750) (lf 140752723214348) (lf 135252279705750) (lf 135252279705750)) (node (lf 17114587351) (lf 8560289130689348747284) (lf 17114587351) (lf 17114587351)) (lf 141304358953183)) (node (node (lf 12684894357) (lf 1144046255808168048) (lf 12684894357) (lf 12684894357)) (node (lf 98531217821732469624815622) (lf 1022425977802244128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 1044938478381236256) (lf 66528037642281) (lf 66528037642281)) (lf 3227943))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 9371972905825460846638) (lf 2751782949) (lf 2751782949)) (node (lf 1513271052884049936) (lf 124809468690524) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 111225344864161882050265136) (lf 140753058463836) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 96217938911371) (lf 1080962875676033076) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082833550) (lf 9150621000632472748108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 66526426882073) (lf 1153022669206519822) (lf 66526426882073) (lf 66526426882073)) (lf 16712130775)) (node (node (lf 7895918115861830975622) (lf 1026940570868416602) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 140754333843470) (lf 1531963) (lf 1531963)) (node (lf 140752388227232) (lf 1153012774138593302) (lf 140752388227232) (lf 140752388227232)) (lf 3326211)) (node (node (lf 52229017165847) (lf 7527082316872943042590) (lf 52229017165847) (lf 52229017165847)) (node (lf 5973286981) (lf 1022439172210409508) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 140750106165284) (lf 136905372803241) (lf 136905372803241)) (lf 3260741))) (node (node (node (lf 598041) (lf 783713205641134110) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 9150566944242804670516) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (lf 9445818464106941382832)) (node (node (lf 10805715087) (lf 1080966172666970117) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 9372026973210245202010) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 136905775325369)) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 1040443) (lf 1022405086409916438) (lf 1040443) (lf 1040443)) (node (lf 128108474179749) (lf 8560262110191096102934) (lf 128108474179749) (lf 128108474179749)) (lf 3326221)) (node (node (lf 122606218076303) (lf 8412634118803669221406) (lf 122606218076303) (lf 122606218076303)) (node (lf 6107537483) (lf 1022431476434206768) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1153035865627951152) (lf 2056429) (lf 2056429)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9371972897029367824414) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697860) (lf 127558584074344) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177957) (lf 17181409372) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 837765192095219719) (lf 1006739467) (lf 1006739467)) (node (lf 11476967565) (lf 9150548933142830039098) (lf 11476967565) (lf 11476967565)) (node (lf 16443285653) (lf 1153043559793541132) (lf 16443285653) (lf 16443285653)) (lf 1859763)) (node (node (lf 14161207443) (lf 1080976069681348684) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1022408384273760268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1576329145188302878) (lf 140750106034196) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 2056379)) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 1022425977399590938) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 7674584212968361459744) (lf 62129454243941) (lf 62129454243941)) (lf 3277083))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 8486340039101441851438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 999913480043151502) (lf 140754334302278) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974511) (lf 1153049061244076102) (lf 1974511) (lf 1974511))) (node (node (lf 1207006482449645572) (lf 1144009971790233646) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1433647) (lf 9372080998813587701818) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 7305631307199385174030) (lf 119311441649815) (lf 119311441649815)) (lf 2007269)) (node (node (lf 1482901) (lf 1035945571099918422) (lf 1482901) (lf 1482901)) (node (lf 3825639465) (lf 1022401787338113038) (lf 3825639465) (lf 3825639465)) (node (lf 17248805081) (lf 7305604289999667413014) (lf 17248805081) (lf 17248805081)) (lf 1148555360443678942)) (node (node (lf 87971266199692) (lf 1144050653250650117) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503794375) (lf 137999447457824) (lf 15503794375) (lf 15503794375)) (node (lf 136904835916005) (lf 7969930276531855818784) (lf 136904835916005) (lf 136904835916005)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 9372026949020989390894) (lf 3288670245) (lf 3288670245)) (node (lf 1712329) (lf 17181925468) (lf 1712329) (lf 1712329)) (lf 132507192074417)) (node (node (lf 1187857) (lf 1135006071204577332) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 9372081008709192351820) (lf 7583703081) (lf 7583703081)) (node (lf 1549304248486395928) (lf 8560226076996030562318) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 2089207)) (node (node (lf 3825410071) (lf 1080983764853276677) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 1022408384810631188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 846777895082197014) (lf 843875) (lf 843875)) (lf 3383707)) (node (node (lf 17044242358287) (lf 9371756724247253647390) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047159881) (lf 1022413883576811558) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 1153035864822644772) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 1187975) (lf 963857190602063902) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 9150620987438333214772) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 8560009903114404757516) (lf 6107586579) (lf 6107586579)) (lf 974931)) (node (node (lf 11879456909) (lf 1135009369739460666) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 9371981942711529554020) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 8560009907512451268628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956054201)) (node (node (lf 14563942553) (lf 1080989262411497477) (lf 14563942553) (lf 14563942553)) (node (lf 3959808031) (lf 1022418280549646358) (lf 3959808031) (lf 3959808031)) (node (lf 8707908163813707907236) (lf 140747555438614) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260687)) (node (node (lf 999887088878043286) (lf 9298077834343338311710) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13758980235) (lf 140752723509296) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1153043562209460272) (lf 2056431) (lf 2056431)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 9298239963929923944478) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1062963875027648652) (lf 1022431477776384068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484325) (lf 8560226106682844512324) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033385995) (lf 963865986695086126) (lf 5033385995) (lf 5033385995)) (node (lf 15906250917) (lf 9150566947541339553850) (lf 15906250917) (lf 15906250917)) (node (lf 1098997070428668052) (lf 6789077437138304417806) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8389599349)) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1022424876948422668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587351) (lf 7969885233938512265236) (lf 17114587351) (lf 17114587351)) (lf 1711436586065756252)) (node (node (lf 8043618172539877081226) (lf 1144040758115811430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758963909) (lf 1022439171539320858) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 8560036935707285307424) (lf 66528037642343) (lf 66528037642343)) (lf 3277089))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 9371783754641110941742) (lf 11342766243) (lf 11342766243)) (node (lf 1071978770662473870) (lf 1130531063778312272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 8560289163674697580624) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187981) (lf 918833289090400308) (lf 1187981) (lf 1187981)) (node (lf 97318524510351) (lf 9298122895628379537484) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 1153009475066789902) (lf 135804116066455) (lf 135804116066455)) (lf 8523817079)) (node (node (lf 10256777027746147745798) (lf 1117010364392734806) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639529) (lf 1022413881966198798) (lf 8120639529) (lf 8120639529)) (node (lf 17248805025) (lf 6789122477532624715798) (lf 17248805025) (lf 17248805025)) (lf 17249050873)) (node (node (lf 103364831641740) (lf 1144052852273938437) (lf 103364831641740) (lf 103364831641740)) (node (lf 15503909063) (lf 140754333990944) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915977) (lf 1153040262600785952) (lf 136904835915977) (lf 136904835915977)) (lf 3309881))) (node (node (node (lf 335879) (lf 3473791) (lf 335879) (lf 335879)) (node (lf 7046832169) (lf 8486340042399976734772) (lf 7046832169) (lf 7046832169)) (node (lf 16174948497) (lf 140754334580840) (lf 16174948497) (lf 16174948497)) (lf 141303419314385)) (node (node (lf 5435957263) (lf 1144013270459334708) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 9150611998930776129622) (lf 16174686383) (lf 16174686383)) (node (lf 14564384969) (lf 999877188910809102) (lf 14564384969) (lf 14564384969)) (lf 2039929)) (node (node (lf 5972893717) (lf 1117012563281772634) (lf 5972893717) (lf 5972893717)) (node (lf 1548475) (lf 1022424877485293588) (lf 1548475) (lf 1548475)) (node (lf 1859747) (lf 1044938477710147606) (lf 1859747) (lf 1859747)) (lf 3260681)) (node (node (lf 2080563215) (lf 8412553054010376405022) (lf 2080563215) (lf 2080563215)) (node (lf 15638012103) (lf 1022435873809694758) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 8560226090190170095654) (lf 893003) (lf 893003)) (lf 3440973))) (node (node (node (lf 1187973) (lf 1035914782559158277) (lf 1187973) (lf 1187973)) (node (lf 10994520702000933650442) (lf 9372062981116543303732) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728659) (lf 8560081960708442816524) (lf 1728659) (lf 1728659)) (lf 2056437)) (node (node (lf 14027202705) (lf 963882476215304197) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 9372026979807314968678) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 7969732111551181389844) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445854497302812229816)) (node (node (lf 50029859659787) (lf 1117018059967332357) (lf 50029859659787) (lf 50029859659787)) (node (lf 466993) (lf 1022435872735952918) (lf 466993) (lf 466993)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 3227925)) (node (node (lf 1318945) (lf 8855401012569777553438) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 1022431476971077688) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 1153030368606601272) (lf 1859755) (lf 1859755)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 1319057) (lf 8486484145493424947230) (lf 1319057) (lf 1319057)) (node (lf 51132727140365) (lf 140754334187576) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 140750777450566) (lf 1941613) (lf 1941613))) (node (node (lf 1384593) (lf 1134993976576671774) (lf 1384593) (lf 1384593)) (node (lf 11745452195) (lf 8486421110491804434490) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 7969930265536739541004) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 3422724115) (lf 981896878013235276) (lf 3422724115) (lf 3422724115)) (node (lf 11363716796102272647188) (lf 9372081032898448162936) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 191321265094732) (lf 7969786154746709934100) (lf 191321265094732) (lf 191321265094732)) (lf 1024123)) (node (node (lf 10404369013426501148690) (lf 1135032459483644004) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4765294659) (lf 140754333909014) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 140750106083354) (lf 128108608413863) (lf 128108608413863)) (lf 3211543))) (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 6862999539014284247086) (lf 12148056227) (lf 12148056227)) (node (lf 16040730767) (lf 140752723673156) (lf 16040730767) (lf 16040730767)) (node (lf 7584211047) (lf 8191291226307494019142) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 1035923578652311557) (lf 13624270987) (lf 13624270987)) (node (lf 15906349197) (lf 9150620990736868098106) (lf 15906349197) (lf 15906349197)) (node (lf 52232775720983) (lf 1153003977508569102) (lf 52232775720983) (lf 52232775720983)) (lf 7852564533)) (node (node (lf 10268876947) (lf 1144026464464650316) (lf 10268876947) (lf 10268876947)) (node (lf 12013854871) (lf 137998105280524) (lf 12013854871) (lf 12013854871)) (node (lf 14967070935) (lf 8560262109091584475156) (lf 14967070935) (lf 14967070935)) (lf 1139548161054703804)) (node (node (lf 12684845205) (lf 1144046255204073477) (lf 12684845205) (lf 12684845205)) (node (lf 56630687883331) (lf 1022418281220735008) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227529) (lf 8560118000500578123808) (lf 62129454227529) (lf 62129454227529)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 8855419035764380090414) (lf 15503581351) (lf 15503581351)) (node (lf 1513254010118275088) (lf 1044959922616074328) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 62129454063665) (lf 140751984623704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961376916589078724614) (lf 1026919677798285319) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071953480082866342) (lf 9150611993433217990732) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798002144061472918) (lf 1153018271159943182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 10671546515) (lf 1144031962157006934) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 1022435872199081998) (lf 16711622825) (lf 16711622825)) (node (lf 140752388292816) (lf 8560009908611962896406) (lf 140752388292816) (lf 140752388292816)) (lf 3195139)) (node (node (lf 52229017165851) (lf 8043564129339985739806) (lf 52229017165851) (lf 52229017165851)) (node (lf 5973286983) (lf 1022431475628900388) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 1153049058693939232) (lf 136904835899593) (lf 136904835899593)) (lf 3178821))) (node (node (node (lf 335889) (lf 136348502523909) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 9371864822732938641460) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579089) (lf 846758103201513484) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464107210014896)) (node (node (lf 5436088337) (lf 981886982408585274) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8486529214475047567450) (lf 3959857203) (lf 3959857203)) (node (lf 1777817) (lf 7674521155976508391444) (lf 1777817) (lf 1777817)) (lf 13872496542763149099064)) (node (node (lf 10805780631) (lf 1144034160575987717) (lf 10805780631) (lf 10805780631)) (node (lf 2072765) (lf 140752723279892) (lf 2072765) (lf 2072765)) (node (lf 107598382910851810972958756) (lf 7969930271034297679894) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3244301)) (node (node (lf 122606352326807) (lf 9371783745845017919518) (lf 122606352326807) (lf 122606352326807)) (node (lf 15638077641) (lf 1022418282294476848) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 140750106263600) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 9371927861033094037534) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 124809066807384) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 140751448539216) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 1144001175831429150) (lf 1646761) (lf 1646761)) (node (lf 12550758539) (lf 9371864826031473524794) (lf 12550758539) (lf 12550758539)) (node (lf 16443449541) (lf 8560262104693537964044) (lf 16443449541) (lf 16443449541)) (lf 2056403)) (node (node (lf 10403094675) (lf 1035940073407561804) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 1022401787203895308) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909938719) (lf 936852086518841364) (lf 52232909938719) (lf 52232909938719)) (lf 2072827)) (node (node (lf 12550660251) (lf 1080990363332509798) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 1022413882771505178) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 140747823874074) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 7896044228741662457902) (lf 15369412773) (lf 15369412773)) (node (lf 14966907023) (lf 1022439174492110918) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 999907975236386886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 1135002771930857477) (lf 1155085) (lf 1155085)) (node (lf 1062952877965000844) (lf 9298239979323086733370) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 119311441748119) (lf 1153006176531857422) (lf 119311441748119) (lf 119311441748119)) (lf 16980549861)) (node (node (lf 12147957909) (lf 1026938371710943318) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675349635222) (lf 140754333827084) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967038111) (lf 1153043560330412052) (lf 14967038111) (lf 14967038111)) (lf 9445881521099734106334)) (node (node (lf 12684894349) (lf 1135043453861691397) (lf 12684894349) (lf 12684894349)) (node (lf 12027736550504451858438) (lf 1022431475360464928) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751488355205487591464) (lf 140750106132512) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309863))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 9371981913024715604014) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 127558583386204) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13577312605488510795824)) (node (node (lf 11745222795) (lf 1116991671687872517) (lf 11745222795) (lf 11745222795)) (node (lf 1071952929991475342) (lf 9371981929517390020684) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549287205854838808) (lf 140750105985038) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2040055)) (node (node (lf 1253401) (lf 1035947767908483077) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1022401787740766228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153043564894748832) (lf 7969786155846221561878) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3416479)) (node (node (lf 2214846479) (lf 8043591150937750011934) (lf 2214846479) (lf 2214846479)) (node (lf 7047028805) (lf 1044959919126413348) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 7969930278730879074340) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 598057) (lf 837756401169678366) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 9371927873127721943092) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (lf 9445818463007429755056)) (node (node (lf 11879456911) (lf 1116994970222804997) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 9372063002007264231514) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 8559982885914686996500) (lf 52233044189211) (lf 52233044189211)) (lf 136905641238713)) (node (node (lf 12416393365) (lf 1035953265466703877) (lf 12416393365) (lf 12416393365)) (node (lf 385055) (lf 1022407285433204758) (lf 385055) (lf 385055)) (node (lf 130307497435301) (lf 1153040261929697302) (lf 130307497435301) (lf 130307497435301)) (lf 3162383)) (node (node (lf 122606218043535) (lf 8486421095098641645598) (lf 122606218043535) (lf 122606218043535)) (node (lf 1679563) (lf 1022435874480783408) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 1153040263674527792) (lf 1941707) (lf 1941707)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8855473070163815612446) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 17181728956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980517101) (lf 1044957171957956702) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 837765197262700590) (lf 1812045835) (lf 1812045835)) (node (lf 12684976269) (lf 9371909862027747311674) (lf 12684976269) (lf 12684976269)) (node (lf 134154915823812) (lf 1153049057351761932) (lf 134154915823812) (lf 134154915823812)) (lf 1728691)) (node (node (lf 12013756563) (lf 1080976069815566412) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1022413881831981068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827035) (lf 7305793440084505690132) (lf 1827035) (lf 1827035)) (lf 2072701)) (node (node (lf 12550627467) (lf 1135033558256893957) (lf 12550627467) (lf 12550627467)) (node (lf 13490495683) (lf 1022431474957811738) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755045) (lf 8560027928508030550048) (lf 66527500755045) (lf 66527500755045)) (lf 3178785))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 88859811084653856798556166) (lf 8855274920576303972398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071971074081079438) (lf 1022435876628267088) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 8560262142076933308496) (lf 16175194287) (lf 16175194287))) (node (node (lf 1207006482650996740) (lf 1144009971924451374) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 26941189316623) (lf 8486466156383682871372) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 7674566188674247294990) (lf 122609976631447) (lf 122609976631447)) (lf 16443547829)) (node (node (lf 1237015) (lf 1080981567239487574) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1022405085873045518) (lf 3825639449) (lf 3825639449)) (node (lf 14967054497) (lf 7674539171474529533974) (lf 14967054497) (lf 14967054497)) (lf 17249067261)) (node (node (lf 103364831690900) (lf 1144050653720461432) (lf 103364831690900) (lf 103364831690900)) (node (lf 127008023060679) (lf 1022439171941974048) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 8560226086891635212320) (lf 128108608659625) (lf 128108608659625)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 9372062977818008420398) (lf 3825541157) (lf 3825541157)) (node (lf 16174948553) (lf 1044959923018727518) (lf 16174948553) (lf 16174948553)) (lf 141303419363505)) (node (node (lf 1140973581) (lf 1144013269854748677) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 9150566962934502342742) (lf 7583703057) (lf 7583703057)) (node (lf 1777879) (lf 1153035863346249742) (lf 1777879) (lf 1777879)) (lf 16577781975)) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 1022413882368851988) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876195) (lf 8560117995003019984918) (lf 1876195) (lf 1876195)) (lf 3178761)) (node (node (lf 52228882915351) (lf 7527109338470707314718) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512069) (lf 1022424878693253158) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 1153018272770555942) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511))) (node (node (node (lf 1253511) (lf 963857190736281630) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 9371981916323250487348) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 8560027917512914272268) (lf 1761491) (lf 1761491)) (lf 679987)) (node (node (lf 14026940557) (lf 1144016568389681157) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 9372026978707803340900) (lf 1466515) (lf 1466515)) (node (lf 104576584816600607743361050) (lf 6493992585651732906004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136904835801273)) (node (node (lf 14564139161) (lf 1080989263820882020) (lf 14564139161) (lf 14564139161)) (node (lf 8523309103) (lf 1022424877619511318) (lf 8523309103) (lf 8523309103)) (node (lf 9003056068993060733092) (lf 1153043560464629782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326223)) (node (node (lf 999887088878043278) (lf 9371864810638310735902) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1663171) (lf 140754334122032) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 1153049059767681072) (lf 1958091) (lf 1958091)) (lf 3293529)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 9372026940224896368670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027415695) (lf 1022435875822960708) (lf 14027415695) (lf 14027415695)) (node (lf 15906676941) (lf 1153035866970128452) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 963865986829303854) (lf 9597722763) (lf 9597722763)) (node (lf 12685025421) (lf 9371927876426256826426) (lf 12685025421) (lf 12685025421)) (node (lf 134154513055892) (lf 7305586271203111387150) (lf 134154513055892) (lf 134154513055892)) (lf 8121131109)) (node (node (lf 1243006692703223812) (lf 1135019264605519877) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424645268) (lf 1022425976460066828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038111) (lf 7969930269934786052116) (lf 14967038111) (lf 14967038111)) (lf 1711436586065690716)) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 10805797013) (lf 10805797013)) (node (lf 15369576645) (lf 1044959918455324698) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243913) (lf 7674638256163890004000) (lf 62129454243913) (lf 62129454243913)) (lf 3326241))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 11745435815) (lf 7896125293534955274286) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 140752723771472) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 1153043564356943952) (lf 2089199) (lf 2089199))) (node (node (lf 13758505101) (lf 963869285364187188) (lf 13758505101) (lf 13758505101)) (node (lf 97318524477583) (lf 9371909871923351961676) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 1153011674090078222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495)) (node (node (lf 118207768879251) (lf 1135024762163740677) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 1022418280012775438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248755921) (lf 7305631311597431685142) (lf 17248755921) (lf 17248755921)) (lf 17249050865)) (node (node (lf 1302559) (lf 1144052852743716988) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 1022408385884373028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 999887084515459104) (lf 136904835915945) (lf 136904835915945)) (lf 3359035))) (node (node (node (lf 598023) (lf 98965106622469) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 9150422829054728552500) (lf 7046897705) (lf 7046897705)) (node (lf 14027432137) (lf 5903597691702104670220) (lf 14027432137) (lf 14027432137)) (lf 141303419314353)) (node (node (lf 2214731789) (lf 918836587625283642) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 9372026971011221946454) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 140747018567694) (lf 16711885015) (lf 16711885015)) (lf 66527500640313)) (node (node (lf 3825475609) (lf 1117012563415990362) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 1022425976996937748) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 140750106050582) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 52228882882575) (lf 8486340030305348829214) (lf 52228882882575) (lf 52228882882575)) (node (lf 14027399365) (lf 1022439172344627238) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 8560262118987189125158) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 1253509) (lf 1035914784774340638) (lf 1253509) (lf 1253509)) (node (lf 1433771) (lf 9372080995515052818484) (lf 1433771) (lf 1433771)) (node (lf 14698602707) (lf 1153018271025725452) (lf 14698602707) (lf 14698602707)) (lf 2007267)) (node (node (lf 7674638256168252850316) (lf 963882479369502796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579237) (lf 9372063008604333998182) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331803290) (lf 8560027921910960783380) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 9187586568371679461560)) (node (node (lf 50031738740763) (lf 1117018059967332359) (lf 50031738740763) (lf 50031738740763)) (node (lf 466977) (lf 124804636835862) (lf 466977) (lf 466977)) (node (lf 108203214782563847118798918) (lf 7674566195271317061658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277077)) (node (node (lf 2214846481) (lf 9150548917749667250206) (lf 2214846481) (lf 2214846481)) (node (lf 14698504331) (lf 1022435875017654328) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 140749837140024) (lf 2056395) (lf 2056395)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p24125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fee16e863705951fb6198832b022205a40a644a184aa086a24cc4990d021282391c2fb05f20fc2358c7110da218e439844f38e1e1c8a263c4c709e60d7452f44c789e6297c7658a7d098e17c42f685e91dfa1cc2303c83f0fd913ce76886070a161894532870d06da29f435884f3108e215c3fd852914da14c41f689d302fe13d2358c5050a3229b2303c6b10c0d1c66416881a8d63131c2f685e91df1131e263860794fa3b2c1b68a5e8a4f192c16882c6898f131c52f85ed0bd20dac4e985250ba113ce38686070e321a8c3108a70898f3c243588a7b14da3aa42f885ed098e05e473044c78d6229b4293852d14d211bc2f78f0914f61c1c26386070bd213cc3fd88571d7d3c267658a7d0e6e1c9275fc8471d7d1ac63588ecb0a5229f2783c6c30c5a1caa782c5fb0d261402781c6430c093c061448e6a9df716543254eed85120d4e38a83529dc309bc1a54eab88a610da754c5050c4a2992729c3ef082939461f1809090931c5442483551ca60be417d8ee08f1f210c3c74c599d4601c2424c7150c060a341478e508d63212435885f91dd92126358818f13a618fc1b98a7c8d631ac4144871510923aac4e946b194523bec53e862f1ce629b43588a7b1d52131c2938ec914ca316476947bd901a1ef2256c46f09593bee29387151df31b543974eef8c321992411c6290e551ac61b086b08bcf208c2f346b18a4e1ac276ec47909f539ce0cd8e729d9f1b4c397484990920dcc36a8a7c90930dcc1b78a7d1dde28a2293c52714da066c2938e7314d91d3e3a788489ce71c5473945279cca149a731c7151cc53b3630d846308313b2638583ed0c263b3a293c35d0a4d399e06884389c270e8420a47fd8e2e1d0a3aac70b0ffa1d5476e4d81831e399a293c7151b02149c53d4d819b02384c76681fd0e2e14143a18a6508c618642a480c11df206f2709c1fd098e1cec39b8efb14f63b241418e130a0a29940608eb7055e06f413482e308ca152477cc49108393b2638a85e90be23be26c0cec906ba131c6c089d31df60dbc5144eff8d061a5c24d4efd8d160d4277dc7150512190477cc3510d161cd277ac6251de93b2653e84c71d9236060c782031b013bde141835d1deb030415747558ff61cac3aa8671108e1c62779c8570ff53b362638ef314f61ff43858a7d1dba1fec3aa88471d52176c38f4ea9898e3b347544edd8e1613d427985e11db93bce39b8ecb14f93aa6263872b06e61b144e98ea914d13bc61de8e4e8e4b0d84358c7150e49149e35885269d0f3ba430248558c6a3a4a3fec70710aa21643aa874f108e1ff47434eef8c821cd2776c7151cc1399e38a8e669d6711ec23e8034898f0a0c2634ea985e63b02263ceef098e0fe453644c79d663bb453484c714fa142c38a8ea89ddf3acc7768a69098e29f428587151dde29b4754c50f13a61cd43458ea89ddf142c38a8eef1d66131c53e850b0e2a1a2439a4eb3898e3aca777c19b0a053bb62638a7d0da6142c38a863f0e693afe38c86a31d7e29c2760c6db02960cc2263c71505e60d5c76089d30a22066c53644c1898e1a242604eeb8c6a1812774c3fb07ee00d22c1c5550b053b9e26b85489da70fbc76948218ab2157412447ff8eaa20842f347518ea21ffa772c4e701213b8e42587fc9dc30ffc1fe803487e30fd41f880349cff39fc3fe4edf8b2a160276ec6750e553b6e2ad855d00693b3639586c31d993b6642787df905a1f7a766ca7506e23b3276bc8491096209a76ac47709893b4e3128e929da3188c53d4ecf90b21d3c3fe88550eaa211c28287190ce613c2766c24714513b2e7618ec986e6274a763c2f30e2a0a247544ec58aae1abc30e85729d870a0c760c2f30e2a3aa275fc5570c423a4a75ec6db02960cb2752cea510a93aee3aa88470e35132634b84c8903320fc40c4eb986ba0d4275bc0c105613ad626b84be9d6718fc53e4eb18c163abe383871a8e571c2439547238d621c8a756c1b109353aae1798ea9831e0d5a753c7fb1d4b215c4234ea3904a1d722c2c2f70d32045419642c180aa16141608248863f010c130820f04610c5618a8683063d3a863bd8189908a1e620c3c189001a061a74fc2ed06a13a7636d814c9c9f1b647274e9b8d161a5c25f4e999d3236ec1e98db49d330f541e88db69d2f01040b780909d2b1ae418c4e938e2a0a0c3024d9d849e09746ce4e9180aa09940484e8f87e618126e3c05707ba02426dccdc70c8e36e2746c3e70de619742eb4e8b908a1e8a000c00f0002086a3e8c8430fa1117e22f80909d13080c292854a9d0f13cc27a86730bba1c82742c3e7012139c623c87130a2e39c2741c64308793a0642b87be9cff1d3c42c41fb829607ea73ec14b098514ae389852a9cf71ac43118e798e1e0d9c393452b832214ac7394e778aae15c273ac6db0d3139ce23c84fc8f8704d40db47538ea61f0a293c6230e4d11fe389847f0a4e39c61fc84fa9cdf155c1d085789cdb1c5414183549cd71c5417983508e4b188c35887249cd31c243fd87fd0eaa1d3c42388590e32176c3954e6785060d4a732c71502f2398e1418e6186ba0bcc1aa4e5f87f211fc2814e5d8d3a184c38d4e5b8d420ce43724e5990ae215272bc1350631395635887269ca7140434b83549ca3140424284870069393e2ac863d048e16422e8c6d50e69173e2e7808f0ba1) (q (ReplayFast.packedGroup 6 0x1f043f447d98f821f6213ec80d04f9200e406881e8f5f20343d747a9901a1ea23a3c8450e8d1f2642288028f6721143e44791908a1e42053c843014d1eae421880a8ec3210c3d54679906a19e23afc82f0cf109f63d9827c80e31d8403847598ebe01c23abc75900e11d363ab8070802f1d3400b474b8e96005a3a4c749002d1d1e3a380169dbf189c2aa8ede869f1c341a747218e0e1c8238fc7070e3d39763838e5c89eb1c2c27a44f98e1613e2278c70b09e113de38584f68acb154c2b245678aa6159a2b4c5530ad12ef63888bbc9e63114c79d4ef78c323cc2767c6251ded3aee30c8eba8ff709fc3fd4e9d8e223b3a72ac0531d390b0613182c08e1f1c3c72a4e5f8e26397a74fc7151d3d3a361398e8c8493015412443bf80ae0efa399c7110e651cc638887308e5f1c4439747358e221cd22e8c7110ba113fe38984fe89fb1c4c27e43578e2a0d5a281c7130a0513ee38984fa8a031c4c2804edd8e263b7210ac55d042916462ac8590829b014c0a640d380a2034a2b9c5570ae515de2ab85768b1f15642c7458d8ab21632118c04304610e8e02283a286a31c541a843558e2a0d522bac5570ae915e62ab85788e4f1c3c3934f338e0e3d0a782c0431e6515c630a85709853186c61448218e263c123a2c0551041029e3a28016814b034c05280a70c093d361df855b071a1a62240c481090600d27a5c5fd0bf602b476d4f498c5a16027a3c67f0d0e1be27a2c6a90b821be27a1c70b0e122bc27a0c05709813cfe2ae85fd04620ab273ec51f1cf93cde1a48f369e7b1b3435584d90df91c0e141835d03420aba380c7010cf61c0a79dc63507de10e279cc6ab08f21a6279bc34701213cd636785cd068e1bea799c079004a08c2798c6351e5f114c33547bf8e0e1efa784c041008a3c22792c6a30c1e3aba042cc2901093c2627284989d7700fc0228eb988c61072730c03f00860ac2700c63508b210ea0c1c78f03051c76383871c9b9718d422c866a810b02143678bbd1b9638041b8836d1125380645a836911f1372e17982831d71312e286872a8f7f3aec3df4c3585ce0c0a348c03f00861a42614c03f00860b7413f82ac980f09345f04be5985201c25e9c071185202da348c2830d212ef63198730970f38046e585611bf52da631a84590cc9207623c849e902b139437c45718aae15c23cfc2f3065515c635485c10ae11a461ae82b0810b021402080450d1e19f4348476f89b212fa3adc82d10291a46272849c8d0b0124421876f018d16e6316857e89c320dc3ad807088bb1fa410087c10f3d05c640e8070810b19f43428f0917ca17342fa845d0cd63c9479485b90c8a31045de8c4b0dee021404884e102d605c45b48e61186a0f1401c8b870096301c0af8c4101ce17d433582dd0d2208247978bd304ae0c042d8c0710b62086a797c29918311c6e351860f0aa60c6c10b871b0ac93cb6409883f109939861df803305ba1a46348868504920cba042c0851cc1312e620867d0d0a3ca45de80e70dba312c1e88161089a1f943f9c8370fe61352795c16901213ca67858ecb0df93c9e3f7878590861e12765c1731d953c962fa85ff1e1b0144418c057086d1e8e42588310cf11d763ae80708ef7080478687888e0b1fc4233c8450ef51176784846717ca11743d185930e093c8e17383049e4301c40588c299e1e1d62382c6a30c1e154c382868f0cfa125c1c785630e37204c41f884d0e351e8e33086f70f4603ec6038c2917ed1e8e37b86610b9a301c5fb87a3012205d4614c38317791e8e02a80530d0a1a441974765820604ea22ecbe50b9a3c2434886850bea19f43d1866b1e421bf4614845d09d602420c4c1890ec93c862fa87a30cd62f942e68f090c023c841a4809101e20b2c38887151e262ad41b88a3a9e270db47894f218d221a1478fc05300aa0cc278ec6a7106720fc41986789e3720dc3f94f198f2e3c5e421876e9e2b1fcc786c8370f351e8e5f28f090d0a19f478686fd0692173433087a29e270da452c4f118fc63c3e42287649e1b2f9437b866109d63982785c1751d9703e40484c2980a601541974be588ce3c242fa86670cca2f94021804518ba2f4c2b08c2897cb03f433e86850df609bc76580911d2217d434686850b1e015c388871517ca23ac1b6899e97cb31745f2857d18693c2634285f50cfa172c3328efd87ca1be277cc0fb01213b4605e82ae88cf119c60c4ecb8d0a19f437c81770df5119e33e868508ce139437e4e618cfa1a1437d85cb0b9a1e8e2ff85f505c202446e38051086d16c6745875888cf16c437b85cb04e639843d184669d7f1a3c33e849a8ebb1d7408f88250efd3a8e26a8b2f80e23a8c3fa44678bea19ac34786010cfa125c24d830f02de01140d882ad046200cc01283a308ce02423d1c5b10dee1a3c33e8ead1cc216c43308c410bfe2cbc20c87a2903b20743ad4c5587a2058426a844f114b1fcc40ec8370fc91e8e3d1840718a91e8e3888715150a0db456445b19cc21c4434285f50cfa191436e86670cca1be413780fd07ca05dc7548c5d05ba0a7c14c8b2f17a600dc12c8ebf0b62207442287a3043a082c5f28e9106e2229275fc3c9079e30d46148057008a02423d2c8370f493aa64c4898b0121398634685f50cfa170433382990ae529c6078809094d31174048454f8a46153a40dc1770121) (ReplayFast.packedGroup 6 0x59c0a64ea79d4e13da81ec72120773d5c37050398afe1b841d284cb097d40de3f58846a06b213c406864898971b146254f9d8d9e3e72819c5a50dc13e7638a8f9c9f730a041428fb89cdf1ad473750318a5e052c260501da03a1b82817c6e3101620a274ec6331d3940b619c82e70f4620ec371472f8a321cba815c68908f61be4814c3e30745409e38886d505d61a62812c3a10ae1408e2c9883ea0431cdc2794e5388a2394a18bc85d10b61d6c40585650dc6085c18b48119022209a7e1cfc310b5407e2d28562a03b204441d501b85e204a418c4fe585660abc1138fe4a03311e47c050178b2a158a3aac1790ea9405634486fe9ef30a0c7bc45e58c421792809c5cd010a0242808c2b904691bb637b86ed0646163a805c11502261a627c9c3ef0c863e4a22ed00b0e9910760818120882f10742f7841685f3039c22e8446851b0be414683549ff30f0c1c3811f1ff20e4211bc57d046d403e3108572a01b039c3f28446875f15f411b83af0f631f643d8500b8f0a1d8409c8235037e0ad406950098be2180c20c50078fb21e32802c387072110ee08e849c886b10d421d500387221f3e3e7876c8ee31dc4800cf0f01613ffe171826f04e21c027fec67b0d12126a7fdc5e90bee10627c9c6251f253fe63e787829fef05747e847338daa1cca7fac1af05591a1604c86849fe7182c7f8c6a51d5d132636d814b09923b027f7c6d90c7a091c2c74fed8bde180c15546b38d661c9a7f5c27307d21bdc2ec4fe98dbe0cfa10fc20b00ca019c3d787bd0f5208e419f8597043d123e244848f0d31045e08b86989fcf040c08f4fe5850a00d27f1c09301613f862b582309fbf15b42ec476b80da01a4037821b0f521e043b58fdd824200340584fd780da01a400780131fad3f6e19283210d313f6619386989faf02c47eacfa7023d3f4e105821c9fa3041408f4fcf8eca1e1c233811e9f9b01b4037821f024a1ea43c04793812a1e4a7dcc2f100691dce7dc87728f27031c7e687708f13042c0c2813b0f121e4a7e6cf0f01653f2e0c2878f0ec53f2634a8687065d3f1e13482309ca301147284fc587de3a927e1c80b0dc53dc62868f709f833cb42b14fbf821604e26cfc0db01b2367a7dec16f061e0d2a7ddc099018d32c607380dd19613ee63c48138889709fc1644445888a01a42254fb78db216427dac3d1187505c601d824d02e13ece10582389f6330b45ee857d188d120624084c2907b0f5c41e4faf9016216a7d6c20b043539d638a82f31ce93e961798fa48e970484233878684fb09f43a54fab8f6a0c127d4c25918b13e9e3b4877e9f4b0a241ab4fa3848e0cc27d0c6130e3d3e7e088814c86a30bcc1a84f3f868a3cfa1a8c28306ba0d427cec2f30d313e6e35c86989f3318ec36b83bd0b193cfe1758f3e9f2f1afc41944f589ea0d3a7cac27f05953e4e13f86049f23037c05b48158d9220527c7c22f06393a7e1ad8e9e9d2b04d474a4f498d6e3d227c6c09f00693e2e36585909f1308bc18a4bd38c262f4a2f2c22f0ae513d62f284f4851f0a3c1a94f878d4a1c727c2c2d11d9d3e0e30182ae9f031ae409a849a9eff126c24c86b507453df623b849a9ef73a9c27a4f79845e204a736c35d1cd93dde1178f758c4215e2424c19b109111261f98ea482e305c42244f73815e103a7b8c6bd0d3a39a27b7c60f0d461c827b6c2831d3d3dae11382aa9d6b1b5c1de84771d693b761f98edc8c731b4431c872e9d4b189406084189cd339a427885dd0bc21c84752872a9ed3176c3954dfd9cb213c42f0872a9ab337f42548d589ecf132c3704f659d4a3aba7b1c2070aa13d8623b849681930a2c06482ca9ebf0e8c24b4f5d9dc613c2038c3910f9e01c27adc7eb10710c5e19983169eb3028c06944e98d5613a437e4f578e9e20ea7aac2730ba53d4e34f85970dc53d461ad83549e9f2f4c27a4f49845e0c5a7a1c3f91db93cfe35683189e770e8423b84d70d6a125a79cc45107de384e30f8e129d9713943804eb78c261c8241fc61f107d39f634e8c558c26141442b8bd39d4e1c8242bc46f0a0a212e1f684f08e6318fc3984845997a072c653484384e2174a41fc6b5074239da21ac5f7086920f61c483be906f165c3704835806e2f4a38dc7070e35029602880a4905f155c79f47ed9e3e1fb2416c0e718a920ae2aa8f48904b1b6c73e481f8e263ce23b2c04b0ec916e62aa85b8902f09bc76544a180761282409c6251d6d000612a80008ac7154c2b1457f8aaa15fa110c03b0441087601d821c843f00ec10f421b8076086a1c9c03d07250e4601e8390872b00f41ca40b5806e02d2058c037016102ce01b80b2816f00dc05b413d809604f209dc04b027504e60258138824300e409040c580920312063c049018d08de02682368473013411c4235809a08d2092c0390249088e01d82228477013411d41238072048a08fc039023d0eae02783aa875b013c1d643a9809e0ea21d7c04f075d16062aa85809023212c408475f90ae1d7a3f5c857102d1f9e42b87ea8f9b20943e647a7904a1e9a3b4c8250ed11dd641287748fab20943f347cb904a1f523a4c8370e911f1641b87ca8f5b20dc3d64789906e1e223bec8370ef91ee63e287b88bcf20b42f3480d905a20aa405c83f10791ed641f87b4901320fc40947c18f8220223e7c7c10f9d1fe63e087f88fd3))) (q (ReplayFast.packedGroup 6 0x45e08c8116a183101c85fc095217d39be30f8e6ea17f035c0594295852a181285ec20b04692d365a680b2a1770f6c048507d98b2400e3ce820085671014801907c85530aa42f882b2a1731f441d450b7a00e0eb285ac78b0f960ea2859c56d0ba91f363e684cea0eb41d41ca50b187ba0efa2b5c6b90ad542be33d8325063141f6071907ca15b025c05950ab82b20734850452d8da614b4839477b82a607043bd813aa15309cc04850a788f21402800c15120011e4e06b8792a14b078c7cf50a3812a035c063500ba0160532800c11f0ef21e1480050a18206417a84fc1e920f5008e78787b300451dde3bb8f170fd21e5c223806d0401223e23c84fc9117223c4458090a13b12ac830509b84e60d2a84cc48b09263f6a011c40907220044059401b8036008c048401980320084048508b878a111a0f5c1eb2115425e20480b287170e2c1d14071809e0e1c038509580de3f5c10e87a50f4e1d9c3bf80b1001a047a849c2730ba942460e689b8a11f20f42c7c63b0b1d42360ac8fd0a11712cc83d508989c2002c08f50878ada0e8a842c2b90189420e0ea82b7018942060ea8fba8ebb00e43ae507f807205741e8875c87570e1c2be83aaa0fb1014059507b82d63e7a83cc03f01e6024283bc41f084e181283ac7b30fa541ce31f873485871a7475742bd857a0b0c3024ff9820a3fe2838c1eb1f3d41be254813a8117022c04685870bad3f7e1f18fde9e2b080478a84ce8ad715ac18f47a982d612cc0a6421b84161ea410d4759809a0f242be87590f5e08e27d4c03b02ae012c1ea8fa8a0db054c08581c10ef604e2835c10520d3057408f8705099d419e25b811502994196139826b0ae5418e23b84d90d561272830c1510206075c7e7505f84023a8408f4e8581fa3a125fcc09901892fa65f4838317f141760518edaa0af17f482b505b868a13a27e4c05300aa3f225e1cbc317f1416606c8b44a0af0ac482782aea0ab191c5d74e798c4619fc73c504d82a240060818138959b16545664c25a00230941e58c3a980f41346038bcea0a703ac04f80d2a0a3025c058504f8aae15747e34bc396b60c045e1504d84b2094c5df500187a60f3c60e45b1807609641e9804d041616c2590c0df01ce2c827eec4e10eae1d9c2338fdc9fd317cc2fd843297e70c442744be197aa2fcc1278be097ab09741298bd489630f6c2584b8381be025c5c14fd9a0021e62793c08d011e0d2a77ec4ef16fd312609d8f27099d311606b8c58970702c45a6c18904012cbe2ab855904e61754046834a89d3155c2ae84e89373054c09d497f809e012c5bc48d182d2231e3438693098a108426148ad98b6312436f8c049007155c2ae826d04611c9e03e808701ee03f441746ed8aae15647aa8843097917964018758896315642ad84b1077d162e1ef83a28b130b7c139866686530104194458598060e0c5f945318d0e19fc1f38efc89d309ac11844d1974e2e841808b50897b2eec602838317e912e66178c4509522e0a1c6c2dd0ccd0ca608780a11db50c9e1b386af0e4d06660cc819500690c2e31f85310ba1017e35b85e480b7012c02d8ca680bb2cbc267405b809e01346698cc100ba161c2c4858b00be016c37c86ed0df5016e5a58b4d009a33040278cd300ba162c02f858700b60c2c66d8327091e12f2185c04d19820c8c666805d0d6222b202dc05b009a33041918ccd16962d340278cd300ba162c02f858719c60c7c65f830b19b60e3436f88d1060232642468fd886170134660805b063e32fc5a58b4d009e334c02e858b00be161c67183270d32123c245830a80bf013c669804d198201742c38ce30b16016c5a68b4b0d061ad4191831f199a32fc02f8cdb091e124c185ccd1209a326202ec05b009a33040278cd300a62d345a58329064e0c8c666805d096a12e479e8cdb0d6a0c7c1858cbf00be338a02ecccd009a33040278cd3107a334426886ab0d6a0c7c65f830b19c6017c2b08cdb118e124c02e430b84ce0c2a268c04f19a620f4666804d19822d347a683db07ba13a466d838d063e12f63108e76871b338c6688cbf0aee25fa185c3dd0ba9017e35a86ab12fe1b7c66888d1092a01761808c9880b70134660804f19a62d345a586b900b60c9c25c405b8d720134660804f19a62d345a5805b00ba05a40b5838d199a336c2c386df19c5017602d805d0d720134660804f19a6014c5a68b4b06520c9c19185851e9a1a64666814d0b0e1624120824519c61b7c66d848b0636148c02180911dd2116c21c405b80b6017435c804d1982013c6698053169a0ca41938f4d048e1ac425e405b80ba1ae417e804d1982013c669800b00b62d345a586dd0616326409087830ff226e40278cd300b6017c25184b509a2336a185c6b913721ae425c830b1e79017609a804f19a60f7467183db19b60bf40268cc10016016c02e8c9902421e043de83231fd233324bfc6df0ac225fa3e6c7cd0fe941361808561118d26e60298329064e0c8c37d85871e9922b60268cc1009e334c2c3824719c61b7c25ec9b906e222b225cc4b9097a1a62825ccc7070633321c6c08d077e0e341948fd8a09339547ec50478af209b473b50458c4a0ac280fc69f203d410e0768f589f3711bc27c43178c1e165c18b47958eea1e527b2c4771f3519be7b2872a8cdb19bc2f4866ca08318642318664a07f) (q (ReplayFast.packedGroup 6 0x467e16e90ec9f1304d47c4519d87120e8a1c6c61b0c6e0e328cdc1d50f11466631a8436a32f18a432445b38c6216ca8cac6b5107e0e842c98f67092d3a1e31a8e869893055c62441338d72125c24d839d0265464e24d849f09c60e8a8c8c20f21e1463e1d1849ea31b1c3431782770bcd407e80f9033071e132c24b50338d3e40ca8c5c4590a4615328c4c3e1093d446630c846307d20f8488c9040826704cc0485187871e127a8c2c4d70a36151a8bdc64322f52b662898ad8a30711dc26b8f808bc3178427c51818c860b1a8bfc4d70a9545f630182c8a2f70344164513588b2145c89a85bb8346153214ec5ef0bee199a148c291053a18121dbc5bb0dae18c41db858c87eb02ec1fa8418a2f316742dc51778c161c828bac26f1d2d3eae7d5884ca03b169480e901ea2e716742bf51718d7a208a73fce7f189545be3148c4aa2db15642e78c5a85ff159417f86e2a2d70bfc2b246b386ca1aca8b4ce670c060b2a8b3c0d103f1434631790d0a2cb185473b51638c360ab28b0c61b055d160e3168582a2bf06dc0de80a103394576179819b1cd9440e17a9102a2b7384470d86df1bf145660218041063944260b29108a2af0d6c78050ff8c6e43fa8aac0bf083116ce2d98668a2a7186422991229f8b114c7e2515186c60bb414190d91026089c0c9436186c23c02097c2eb025e0d0c18c511785a6445a8a7c045008615e20d9c1fd03651b4e36984be8893118c22450d5845243528a6c36b06d227228a5c3f30831120e0a4848302353e5e2aa8f96a29317ec34c514787aa134a8a2c4510a91446e291911a970705845c146ad8d9e1ab41a286fea02b1a0480a4f5185da3d4288dc4512235450e365858c84731eb411c459180aa015c2c851418c060ab288ec627223944fe3208a28a27b066c2324f119e22111a424c35d109144ee313859d0d7e1602063c0c71e333c641004b4d812e037c5a64ea19d42080289cc59d0d7e1b8a89bca2f1f3228d2882c555220944d61fc90a6a267132c2a4506586c603048048ef49e93439c33446b786c61adc391805f045e3e3c7a4906507c60aa405e8e96a2070bdc01a44878c860fe428b8487050e440a898cfef15d544be36086e2a253190c21951058d8e20ca822c0c122524112177c2ef220944b6270900ca25702e40dc512986c60814097911ea08b18942fc8ffb208a3984115845ea0e71484839510585024412893c043007e0aa2320c6410ba14496228912387de1062890c03103393e3e35b8f8e9d1f18647474dbf834a0ac26a2c227056132e665c8d4503be36fa88fc0c103793db61ac8f6ca23b167432548118c12169480f88110c95446e1f78e66a23317dc20a51178c56192a88aca23067227527d1c6d91f45440e88184faa227167457a511180a601440fc510fa08e175c73b41f78a4603440fb4e678c86399a7aecc4b08de14347ae8858a21b186c3354f6b85023daa885c16902994426086814ca20f030410181b8a1ab0a1c12182149ef718ac86a44ff8c36118c06088130832089c1f84487890a066427e84ff090e0ffc01a4245848a0852242c48507fa13ea7b7c3ed0a0a3dec7b75105844e0852881c6930c0911961768e6c88bf119422f51018c6a145c21c45278c7a3fbc12385930a4d43fe13f861b0c093bee1698efaa1d711447e248558c360fe442a4fc78c4a41147e382ae9e9f0fb42828f4ea05f40bc32550138e0215043364a6988d229a22ffc5cb202502ae2ff80aa8f9b0f343e6421b84ae086a78ac1611e2942860a990a080e30f0c038475984a61d6282fc15920bd40ae244902a9e9b015c7a650d58c164352166c1d505991dee085877aa1a31af4868402381be008a841c099210520be2f5882ea1cb0f548754ef987be43921e7c0531df10eae1e783aaa0df055c83745898c36162287ec159023d08de12982369ef30d6c7bc4f538d7e3d4a40ac739102942ce13690b2a1e309b4878441187be10427f0c26d1fc13f7e1368fdea10f0f8c8434fad849a3eb2393c5eb0e4d407e304901e864f187419350578bd6415a6cfc0dd1b3d32c60748cb090571b0c415476582a21d922dcc6c30b712ef636a8bbca1f303ac87c4f778e7e185a02dc04900b51c8e35b8f76822f190c06882ce8157045c055819c8adf0bc42b7419387e21c8c0c98354903709bc40d45778d6a15da859c3e3216543ee24684950d3143e604f864301a543de025815709c13f4e12985611fa543d635485728f9f18d4171439380de019c05b87cf072543ce3218436a1e315b411850ef82c61382876c61b0cd143ae0b186df09a93f5e2fc860308791dae7eb876aa1d3070c5fc50e78bd217e4155509580da01a484a50e5808a03dc209809121c7009c1d14e8584e23a12870c0ab0152181286fc6b5218d15be1778034882310442b783a2a1bb184c1f6850508153be60b38ef88f9b1f341c850db86723c947ab8f52a1b339b4749819703263b6a15ec2bd014b03bc05250d79dae193a86ac2d30c951dce34086890df9185e30b84f2859b42040858772858b0b342fc82c48fff155431387fe8b6b16d47f750178c12405a869c6830659434634e866ea19f1e3c3bc500182064002866c1511fcd432e72a90670d31432625d814c89a731643fa84d2a18f18542b950c58fae1ebc11d50c38202047a1d7c0d3056a0eba08cc58f077d) (ReplayFast.packedGroup 6 0x183c35389ad135217ec34981b50a0204745768fab0f6f1414568845f1d49086653c829f04de26b44d486930cfe47bc04883c104320f8c1f484968433155c57b86a705ce0ccc73c8b050c1e269c4d585fb0d2617ac5958bcf043247cc5dc91f116ca3eac18281a70f6e14043ad8aed0ac614141c7841b15a147ce2fd8693034614045cf8aed02fe080c50f51f182b2037c2708c590ece1dfc058800d21f947be16d836914a941762ab8af70ab22bf450d85971cf247ba241c55715ee156457e905d0906173c50d859723e1120e82e834520b6155c57b8a790d4e26b44d485fb0d2617f434a85eb0aba156c73c82ad160a03040d480b903621404568803515da046c241814715be46bc50f51f18bf61a4c2fe85eb23e213a473c82ad160a03040d48c4f0a022b442828aeca3e30d141b291ef8e8645b282ec55715ee156457e905d23db0d1450d85970b9e305282ec5fd0bd613a415546fb82224172164c6fb1436165c62d423f8be617f411f82c89ceb155c73a51eb87ce47728f4ca7d14e6165c53b51e78be217e43334e7588ee1ad473a4a7187ca29c285dc47721753eae7d58720a3cb136437c51e38e7a13ca7b8c46f1ee13ade309869d0b3a40d475b51e18b9617340484aab8d3a2aaa755c63500ae01441f78eaa906f1afc41b4e839cce452474151078c161a7488382c2a3bf114420b50bb8d5639d240fc6cf103d031e04a80c69607015c85d4aad82d241c2528c46f2209286e5288aad1606477c1bc8a1a94a32944581cec71605477e8ef830b1605477e761836d155941ce2828eb69d8f1b54839428f81a63d641474a519d8e0dc45284ec786e63b1c50d514987b20efa281c7132292140a05dc47d1d660fc405d841a8f7f1efc1a751dd8ab2155c2ea51db9de6215a6aacd5f0392333a664ccc9039235522f0ce591de611bc28685e1189539a6237850d0d8a39a27b9c61307da14147b951d3814200d28e8c6b90086010418d46b78c421ada777c6331ddd47262f48432a0731afc81c51a587e610528a8c2d70ead10ae123842aa20f18a435e884f109a2034405864b06fa1b8a880c6350865181e30384ac9bfb3bcc6fe5045877210ca81ec3f922013ebe35e91711f5e40ca215c60308560b3a397c73b0e5d4026231855089ff030423191072012062c27f474b820605443a550378a4610d23ddc7a70f75407e28788569f8716548d24ed18c4a3b427bdc6590c093b4682291508b07013c02685828307060c3bc472f8c661cba555c6bf0c16167481e4aa98c1644ec81b8720954f1af47e19170954b19143a14a99909e20347bd4a919052206489d45e589ca1aac37e45af8bca16ba543c6290a261b143954a5d87b60efa27dc3f90a5213ea51ac6cd0dfd277e1c7849691d7186c76848e99f4e4332296c0a303391326098849888eb132454c8aa913be11d4288850f155614b45484475a3a647445558739154e1a748f0884f109a211c3ef87b51de623a454391dd1cfa14141f68a9109e2135c8c1867708ea390c52e83cd067241a418248e9a3a647445558739154e477c41d91e1104e1a748ed8aa511d2297419c91c91ef61b8c51a86c10c82147454848e9a3a61ce455384ed23b62a9455488e911d6460c35c8a910d82407c34b847d06c61ae409a831d0632457c1358543040a081c048839d0931478655391db154a182c16151dfa3b62a94305874f0585476e8e98aa913be1cec8ed51d39552277c8e983730a422aaa8eec50b1552277c42b8a910a3a476e1b98aaaa3b31ad41d08417208e117a8ebc6130a0a1c7a8eac3630f85474e8e88733155542a61f390a8953339c454c4d7799c207246bb51d195520dcc4ef50218c4640828e7c3390d421b8a8b4c3f91d052aa673d91691551407e427884d0eb6202c80f5169a2d20c2c55551cd8d9e1bf28dec4e50aa145a68b490eb150d45a68b491bd15421a8c4128a912397143462a51bd904a2a4436285231ce22a642868f39150e3b2428288231c962a943a08e7d154d45a62958a98a0631d047a245738d6a15ca760c61507de0e848de44c99cf62aa2054c14b0db614bc32180d103f607e48b484c9048608fc76084812062130c05483b30d2e0b2c40b832c9d8305d404883db07ca10d2264c52f09923b0408b83b90516440a8b4c0d10c8603ec07c9168a32b0ecc21a482589ae11dc412501fa03e465455051c98b26169441f8aa0a38f11dc26c84c2a38b3ebc62547cf812a0312052c0ef0f9e0292387c3e1008a0144077881a86bf0d7c38751c3871e12628e0c61908c619a28dfc3ef237b114c20a41938c4a0a0c1ae881301820e841148193083546ee09a91b98d720c728dbc4e70aa146be2878c549f73114c31a8eee9e070a2478143cd879a0f4486e4f2f8c323cba1cdc363026a1c8c8d78f8f07363ee28dac1030eb946ce1f685e6a2db155c8b64e8f8e263a3a880c4592201420e06d90829d6b146c75a45b38c2a16ca2c1c6c30b053ae630c8eb8848b0bd412248158d56205222ec04d08b90c5e3518316875f094c1d751b18406147c8bf51af8c420d8c09a8723045e0ac47c7839b017215ba387c6230e1d46b60ac875ca3571cbc34484faa353188c27951a784da0c5230ec61d229d3a0e0688e82a34b189c324519b8132466a74ec73b1d39451628d9144a34706440f94e9d8a3a3a728d0c3d500b9)))) (q (q (ReplayFast.packedGroup 6 0x120a3d4c2e111a116161f4849c85930d2437985fe855f155c15785850f5219fc1648a4d0d26156c060919294b31afc86d4a4d855e1ea4468c5fd0bd60ab2164c2c90bfa17ac57e482984ce09223d4c38d032a1ea4410481981720ac23d4c6950d0e0654157829f065e0caa2c2c1950ab215742c287a91031209e0d18fa49043305432f8c1690331a1c34a832a8b0b17ac15785fd05562064157c38d032a0abc82788030b090abe0ca86870d2a0abc13482dd104116162c28bb90be617ac33385450cd120662fe85eb1fe91ef620983a28f771a4c33f849e8f53098c16e82488d1b15642ad84b5077d14065df856117ad0e361c68501032a1a1c34a82dd05be2082280c1950b2617ac2f98500871b164c2f581950be60e34280c6670cd21a4c2ab855b0cfe4704234853f1ebd0e3628087a9071a15643dd81950b2617ac2f98665182e03f413786930cfe0a647de8bd10ac2309c02283df1036126a1c6c1950b2617ac2f987a90cca09bc2ab85590aba2bd43468c330afa2f8c1c682488d1b155c4c5898901fa09bc34386950d1a156433f83d91d52206c4688f4c8f5314040ca87a90ac6155c0ca82dd149a155c1b48aa30bfa3a7a3d4c5590f521eee4cf859713751ea62b186630bf61a4c2ab85eb0ab619fc09a872709c6464c75d841901ea206a393c6930cfe126a2b1c6930cfe3b840bb816f093514060ca86930bd619fc2988501008a010404286f5093914c634386951e3d14060ca85930e82120e2f985eb0cca14c407e8f36867f06ac0cf8f4a865f17f42f582ad05ba0b7c3a243138d8e160211fc1ef0f5106562ab8559047e06542e78f550dee0f8c0ccc6930cfe125a0cac23f03320d140ca86870ab219fc19f832f0df21cf4189859514ee2c047f9884d0f6a0d142ac859514ee1a9c4ce899f066617cc2fd86930d2a17ac33f849b023a0c1417390d908e90c4e33f8687067e0cbc37c873d0c120d143498559062629dc58086a71fe614044274313867e0cbc33f86870df218241a286270626120c32543138e7a1a4c33f88290ac6202453f86a70625158e41488090d2619fc351831289bb03ac048432f8dea0cbc62d433f868a0ccc2f591e3067e1394241c5eb20b61a4c2fe867f05a20aac75682ac867f15642ab8af514e62bec7f9884d0f6a213c40686a50c16189c327843f0aae262c4c485f30bf61a4c34a85eb0ab619fc75290d923262a8c08e8f22833306540cc8af8865f137482d8bd1068a17ec2ab85eb0ab2156c2ca8561133e267461383e107463cdc3939154847f120c57f823f0ab2156c2ab85cf0d0e19fc37e84df21620cbc2f985fb097a14dc219432f8aae15642e786870cfe1bf41f485410dd908fe73c85590aae120c2e786f115fe3f240ca86870d2617f434a85eb0aba156c33f87bb067e0cbc4df82d3047e2962197c19509062bfc3dd833f0ab2155c24185cf0de22bfc7e481950d0e1a4c2fe86950bd615742ad867f05a6158c4c48a4d047f126c24b83e30ba609b4133823f055a0cbc04f810d0069158e30585930d2619fc2b147bb8ab2155c2e786f10b261a4c33f8af5160218242b1c6a3092e0e3c2b18809109a3c9219fcbe70ab2155c2e786f117de058c36e85930d2619fc31387bd15f618243258829092e202440c838f0ac6159c33886a704ae160419f87bb1f591ef63138be70ab2155c2e786f117de164c305864b1052209c40c874f1d6219c42bf83c702c615642ab85cf0de21b74349867f1fe613543fb87bd067e092c2e983e3092d2bfe2ac8557090617cc2fd827110861edc1f383dd086d2be68b684dd8ab213724efc1a7025606c47a544dd89ba16942ca8afe89bb155c2ac911315f1120e343867f0906137473c874313be166c7e48041021a3b6c2fe85eb164a02e40d682b0964b39e43a18c0506fe2eea57ec1b10559277e34a867f0636155c2ac8c5b17a230145b3830123d1137634386950aae137418f832a89bb010c7e486950cfe0d8c18c82af04d20a6c73c859b02ca043476d87b71e96277c16d8091031a1a1c33f9109182e1d0c26e86fe93bf1a1c34a88218ab21574124832a8f6f03bc2cc82e28b371a1c34a832c8b331a1c34a82bf06550abe34a867f06c60c642fe85eb055e06ac164cbe9175108665dc90551749066673c8742832b26a40ca8ab1135a17cc2fd86950bd643620cac5570ab21a1c0ca8199059217942e741998aae2bdc0cc86a7032a1a1c349867f1cf22c143a182190c1e3abc37f884f0b2614063ad831393be158a10cc4e50e8506660ca86870cfe29e40cc821905920c4c241c4e50dfd0c4e1b287428593155c57b855915fa1a1c33f82c8843329e40ca867f0d2a066410c8135063508662ab859315ee1a5433f83131cf21c6c58241998cfe065434a8e56832b155c57b855915fa06640ca91ed14f1065673c8b0505fa066482b84e9135a26a42fe855d0ab6204c05c8ad1006a30442828aed032a20820ccc48320ba0d1482d83491cf2155c57b855915fa08642cc859b14f20a7c13789ad135217ec3498b05033206b40d188170a022bb43db89ab1796158461049ab8d2619fc1a7c3e1093506662ab8af70c1e0b9c3538333134e26b44d589a90bf615742ad8b6502f2069c0cc8aed0f6e2c943908b631766037c42381591d0213841a7876704f602c23dbc9ad13521eda5b2c55715ee) (q (ReplayFast.packedGroup 6 0x2eb45c480971766101c05981350ac61ce43b380850f5a0dc411b41b997722ebc1e98b5103722c44071831909d2056c0ae8ba70e1e2ec2274c13317420afc5d1820b009a2ee412c803b008a1d5c23384e91fa22e22274c2bf174603bc028855d0ab6028c37d803516da040422e43198372098609988d083732d442ab855b037205743c98bb083732ebc0dc80e9174a0a7c5d441b9977204cc5d08259175e0f4c0dc80510ab61574022809f006a04043ae8b5083731a4c33f804f00962eb45b683d70d1a126a099cbb900a201142f985fb0aae17ac2ac855d0ab604cc5d783d309d22e9c12f81b916a20c641a7803902b62e9410c8669083203a4075809f006a04045ae8bb104c21b743ae899115f225e2130c3e1175e2e94074821917720f4c02285590fc21364275883d01222eb4130804f065e16ba5aecba717721a1c33f84cb0dbe1bfc3f041b989d22e9c5dc81330d0e19fc2488bcb17621bfc36f87e105360a640dc47e18be617ac10c8669143513a65dc813317e617ec3f044dd80a201142fd85570bd6156c1f081770746137420c413380a2011434985570ab60f7c07883a316ba09ac274809102ee04ca5aecba704be108c5d683c9009e155c2ad83df074610043de8b11016a12445a8831902b614c45d240b58aae156c1ef83a308021ef458886930cfe2ec424d8bcb1712025c05a87671e3643921c6c33f071a2eea5a5c7690fe922b63de83df16ca2c445d280e10aae156c1d1840109222d8c5a88ba702b602dc3b3877d024a0bf440184d0871b043c1c685410be617ec2ac853709ae1ede41e8432871b043c1c687b70ab6155c1f18bab07451ede1f18b5c871b043c5c98b4b1e8e2d74047838d1e4e3d1c2f585f30cca22b450d8c3f18b6191c3db8bf496bb17ec34985570bd6156c33f83a316ba126a5c9cbbf021d2d760d584188f270f845c94705835a2f4219fc0c3021e011434985570ab619fc5f7833f175a015c1eb83a308021c143de842116222edc3c981df16da1a3424d8f8113be415a382c5570ab60f5c1d1840100ae030c2f985fb0d2619fc5d7843909622ec41e88b5d09360ca43828b8896bb17ec2f58418867f043c5df833e95ff062c57f433f821e030c19f8b5d01820d3a602c76901612fbe5f7810e867f06ac19f4bef977e17ec1d285f3018610da5f3c15123692efe3de83df0aae156c1d185eb22491e2627784ab0f112eae34385570ab219fc2a284630a82173c7aa86fc97270e8c2fd8ea496cb155c2ac8b6496ef0f1c8774b658cc2210a5aec0c3067d1f86752834f8d26155c2ad867f069e0e8a19fc5fb0aae17ac2ad8419074601ec4d5812b067d1c1606e80c30be617ec2ac883d0872111c25d87e10e0a1a123dec5570ab60f7c3de4b2f86ee021225cc4b9165e12942538b78965f30b42558b7c963b059c852419580a604445df410f833206540cc8bef021e17ec2f98438821f06640878c23032b14d4613410f980a307408780e71639043e0ca8b77165e01445b28b5d021e2e4c3bd8b1d97ce2eaa0cacc05183a01445b28b5d03323084020810d1db6024c04f8b1d032a038c059876d0fd2422c60d83db87b61a32602c19917df14fc6134be989521dea5f3cb6516ba06b46044be380a23e325ebc10d1db508fe086823e97a304d482b4bcf82a608025e5c051021d2f162ac855b22912efe2ae855b007e474a15fc263057e1d125b8c0e120a12d9e20380b696cb04743dd4b6384e61bdc8f54b3d81ce0802597c4a30ab2156c25384ab183e297460d4b25809a094c3ab4b01801e02c218cc6950cfe0a6418c904e95ff063476d4afd81b2039459e48198bfa17ac40c433f80820cfa57dc04113bd2be62cb859514352bd60e48b348e0b1c1453fc1c103862cca526c64b1dae3ac23d4d1d111b11c165b681d5166d043e020855d0ab6028c08780348deb2dc45c2857d16f10d261a48c2a865f0cbc5d646678cce0f541e98c368ccf3ed4623458587920f1c623453181c220d21c6c6931f010d2661d857d17b50cbe5d1857d17710b2660d856117890ac638284d4855f0fa413891dc810b39e40424195963a101c60e41299e1e3e42042c085055e0e340ca82c902520cbc1a484690562120e14f8c1486930d1c0b781950be61a4c2ab85eb0cfe0d2433486671df21bd424b4349807e03d42988f36865f0abc0ca838d010a0b24094834702de00fc34985570ab619fc2e586f7092e3be41d182b101ea3aac8f041298aae15641978273165e175403d8128865f17cc34985eb0cfe0cbc1a4826f0cd2199c29f849686933ef460a4129807e02e40948eda865f05bc197813506950cbe2f985570ab6023c13791c107450b263dd89ab055e1eec1648311010a00fc0ca86870be61a4c34a85570ab619fc1d1849b238203d478f881a8623155c2ac8273065d0b263dd8085055e065434985570cfe0d1c1a48ef905620a7c2c286f709350ac62f985eb0cd21bcc3354085855e156404282c906820ac418887a92166120a3d4c2af010a0b24158830d0b0b0e3460a44838d26155c2ac867f0b0a1752197c3e30ba90ac604282c90bfa17ac1b182b085930abc0ca86870bfa1a542f584e9055a0cbc7708169066102160ca82af20b61ea42fe85eb055a021415781950be617ec2f582c90cc23c32042c2af0bd617f482d8195055a14c43a085eb010a) (ReplayFast.packedGroup 6 0xf4c8064239821e01ac2488b5a84332f8414d8c0682e304143ae4127801e08d207ec1c305f103260298bd681870f4422388a5099d01ae05a810f008a1a4c2ab85590ab619fc03583e30746126c7c081310802200c06187bd034a02fc269821923ba174c6e3805300a2011c02a86dd0c8a13a419780c9186e2f246168bdd078a05c2064c82d172e30ac5f48b7a818701ac3498f811006043c1f185eb0aae156c1d185fb08322d942fe82ac80d702d408780450d0e1a4c34a867f024e0f7c3de849b0262032402980c300d6035407280df01222c2458b82bf04de0caa035c10f008a049c3de86930cfe0f7c24d812b0192030c2ad855d00a600d404985570746100405a80fd00d605842988b4716462fcc191842301662f245ee8fb10ece082c11c40fd821e011409387bd0d2619fc1ef849b026204ac06480c30ab6157402980350126155c1d184011f0203f45e58aff16922d1c584910907aa02cc2518b4b099d03f62ad810f008a014c2ab83df07461004349867f09361ef405a86871e9603c421180910ac6092c12c80fd221109662ab81bf04b20c7c268907d009e2e545a68b1e84b31a1c34a832b17e61344130907c81fb109425f40c3821e049c349867f093603240298f810f7a030c57d90568193043c09383df0d2619fc24d812b02623e042ab855b07461ef402285fd0aba0d2406180c91e0a277c7e340c9816a03642ac810f118e20f42b184e912fe1ef426880c916562c8c5868b1f162612a412c805c8193043c3de84d1016a03642ab855b07be0e8c20080450be6157485f876709c2092c603838d00aa00d404880fd01910d2608781270d2619fc24d812b02623e043de8349034e415a1a4c0b5021e1ef4349867f09361564463883d0ac616bc022855708ba0d247828f4a88bb02d406f80370ab2043c1ef88c7107a25fc2ab855b074610043de80450aba014407880350122024c125845c8b5f2c245918b0d163e2f2c2548b0f0b0b0704099458381ca037c58b445d89d211722b1c585185a0f5461844e982c2054c5be445d98b21d5c3ce8f0f040202cc58681c1161d0d26268897f16922d1c59c8b0916662d0c1ea816104b2037c118c4a900b9049e08784d30462049c02285fb0aae156c75283a3069e01ec09589df10323b6a130c04f009a2f62093c0b504c2043c22e80510432049c04287390ac5049e093810f00a201142f985fb0d2a17ac2ac90d909d1049e05a81fd0a92142c783885d0e32160c2d7810f024e014426982310cce02d402285fb0d263a941a78f8102563b6c04f84d1105e0afc60383491f62039c0b08ea28b5f0984087805104321b742b1c6931f023c9a22ec1fd0aa1098608784d30462098422e44d3811e01e410c42318d26155c2ae8f810461117639380b5065e14c4333810f08ba2d245a38b3f1672097c36f803b0ac6134c5a081a71669158e027804716860f5c10c44d398b2134c3ce84a3040206fc8848a7e88bb1c9c05a832f0a62199c024845d0ac616bc5cc8b9f1716097c01d8c590fea43922d7c667016a14c4197872708ba158c02481a7034a3054268825f18b21fd48728c0e8ac701245fe8c0118062e445e08259034a00ec3ab8b191e1e4302298c16102be2ffa268c03b006e2c4a22ec0b5038608041d7c6850f2d0e361258745180d0cfe0e18f1921d10cbe0739058863300e401d8b5284c3043c0288219135601442ad855d021e01140958035013e086404786931f021a1c08780450d2a0cac15f882e84372fb41c18bfc8433011434985570bd6156c33f83a309360fd40958eda824f014402286870d26155c2f585590ab619fc1eb883d085e0e8c261849b07ea2f5a05ac38d016a150c09381ad03561a4c7c090568373027c05181ba8267042c62441278a861c9a05ac38d067e043c349867f166e02d409381b9026622b424d41b98de60c42099c10f071a0cfc59b8127016a0f8c09991dd0de21c9a099cba716a2056c2ad855707c60e8c02880450bf617ac2ae826704da2e8c5d084d10832027c01a81010242086c3c041278aae156c05a83e30746014402285fb0bd615742488bb102662ebc20c83d101d6027c01a8101021a049c0968b6d1ca2200c0ab824b04ce09c45d08ba3174a00ec10580e908b904ce2ad8557016a12445d883e3074610042ac87bd0cba108c7468b651622174c5d68ba7174a092c02783c702c614c205ac05102660f7c07881b9043245d42488bb9016a2e9a10cc1330d2619fc29f849a83731ef41304133977204cc5d082590076014402285fd0bd62ebc1e981b909222ec418c8ba5043203a419790f716da043476d809f05590cbe0748051008a1f945d9812b089e3b6c203809f16210c660dc8baf00a201142ae855b0632038c588809f006a04342cd81b900a2156c2ae8045175e0c640718b11013e00d40868b6d09222ec40998ba1057e2e8c10580ef17962ee41e985fd0d2a15641378e9707ae2eb419784a9075e1524292808506ae13a61b68474863304cc5d082bf1746082c07781b909222ec45e58bb9175e0f4c12c803b00a201142ae855b06322c4404f8035020204345b6815708b90c665d1804d09222ec45dc8baf07a62e8412c803b063231643fa84e921ca2e9a274cbb917422e8c01d8319041609bc74b83d70eb22eb218ccba3041612445d88bb902c62e9c1378e9707ae))) (q (q (ReplayFast.packedGroup 6 0x15f400b8b0d013e2c3c08581c101920eb480389b88193108c58f84ab084a2ca204fc06b08462c7c1c38bcb084a2c2c59481cd095642dc3b2401781be021405a8b2102362cac06c8b09057e2c542118b1f0afa027c02886fb002d027e03585570ab2010c04f8970802f021406f80171635027e2b08b12802f005c02080c9010a037c05a80d916120afc58a8b2102362cac2118b1f0afa01ac14c8b130ac22c3c34385f30bfa1a542ab855906ae071423a8a1103de033439a8b2f1495005e06f8085161e02d406c8b09057e2c54590811b1656108c58f857d00a201ac2ab855903660a645898561002e25c476d81c5028e284200bc08501be02d406c8b09057e2c54589820b00d62c8408d8b2b161604142118b1f070e016401e8093002e1f641d54085816a039c042829f1819021603580d9010a043c5a18387016a046c5a4829b1672158401f806901aa027c029817107ca05ac048839504c61f1c59d87d1075505c601f8085016a0a6c06c8b39021e027c0298b4300d6046c5a4806901aa0e3c349867f08aa05c459d82630122059421d8b3082e301ac1c3856120ea0eaa04fc0d91686115406c8b3300d60e1c05a811b16921584034809f168e12a483a83a8813f036403580b500ce035404f8b3b075615f43eb87af1f65027e02a809e827f01940348170821f02d406a8bc507b2108402b806b071e1a4c33f810f0d1a125a087c03f0d0e1a4c261809f9036166a042c0850cfe01ac1c7805106521a4c24f4085816a046c24180b50536046c04f8051007e3b6c08084250846065404281c7021d021615f806b0d0e17cc2fe86950ab22e345c58b950756082c2be87d70e6a0d5c23a87af010a0ddc11b410f816a0a6c08d809f00a200fc76d8101021e109421181950d2a19fc34386930a060afc03380d500d60e3c2f982190e6a07d404280d3056a04fc28082c9075615f4862413f88461094028803f013e3b6c34386930aae281428689fb097e04fc16c8a70843301ac2ab855916de1bd42b08efd15cd07d604f8051007e3b6c21281fd028e07d20cac6950cfe1a1c3498503016a0afc02c806b007a17f42ab855917be2f345ce8c2f18ae082c1c385610afa0eac57387d30e8e0d5c0c08aa082370f9c5b2410f821e07040e684251739043e05a809f00a200fc76d86930d2a04dc08d81b102020afc032806900d61094211810f17be2f641c384ab02e342d409d410f8202019409c80b500d21e2c3e58c0b026e01ac1c383a9075612ac25c8c5707ca2d9207ec065027102d62c18afd00a200fc04f8edb00d60e3c349867f0256127a035cb9302e217cc07e810f00d617ec05a81fd0ab212f426b85350f6d05c62f58311065e043c0358491069e17ec20c831f032a086411c804f078a05c20cac0fd00d6043c2f985fd0ab215741258be109ba0b2c1244171816a0c640ac817117ce2e7c0ca8b8484330c7c1a483c5009e01ac0bb85eb01fa0c44197810f09220d3c2fd8419016a0c640ac840107c2011405f8e91043205c45f3832b171e06545b94349863e01ac0bb85eb01fa0c44197810f09220d3c2fd8419016a0c640ac840107c201142ac8239017e3a445ea832b09ae20f45f542398632043c03583e1016a30c4258868d04710cae01c83d30c8e113c3f2877d21110c7e03581770bd603f4188810f09220d3c2fd841907c201142ac8bed1876097405f8e9117b6013419583c9063e30aa195c0b5021e01ac248832f0bd60d3c2fd8419063205640b88be7172e06545bd431180d6043c19586f706210cae087806b016a0f840fe85570ab20cac2e786f10dd90cae07e810f00d60f842f985570bd61564322866b0de2175403c832a865f03f405a80e701ca2fb2195c0b501fa043c0358491069e100419587e5088a086a195c5eb021e01ac248834f0bf6106405a831902b201142f9877d065e0cac21b432f8efa17ac087806b09220d3c2fd8419016a0c640ac80450be612c421c832b813e430c76d431f89ae20f218cc10f00d6124405a80fd07022d5a07ec5eb021e01ac248834f0bf603f422884188473315c8558b84843f3e9c85640fd847206a407a829b021e1ef4035849107c202d402286930d2a03f4073832f16c22f1c5cb8051013e0afc387908d1db62f6c5fe878102360c040b5809104e2087c61d40fd847206a408787bd00d612441a78401016a03f45b08b4f06322cc40e18777016a070c7dd43198536043c035849101fa2d4c3de8b61047206a418c834f08020f8405a80450d261a54028809f057e1c3c76d8b5516b2046c026824d02be1a345af83c5225903f607a810f00d602d402280fd00a2027c3878edb0202417c0df859901a503f611c81a901ea0a6c08787bd00d60f8405a804501fa206c18f832b06922dac087806b07c21ef42f985fb0d1a10da1a4c1050386417a195c0b502b2043c03583e1167e2cd45a28b391666095c3468b43009e0f140b8431f816a04dc19540fd816a05640298057063e03f4195c10320be29fc57a40fd821e01ac248834f080202d45bc8b3316d60f1407e423981ea043c3de806b07c201142f985fb04721c3c418881a863f02d41978b4516f6072485042f9878a316212cc3c918b108e6087806b047202d40ac8557053612445e181250efa1ef41f08559181a09642c988211085096605a8c15021e01ac248834f0802) (ReplayFast.packedGroup 6 0x213c38f401d85920072020ca991fe50076763801d026e01f404082e3008204dc45a836908ba23e2021c6c90e721cc200ec01d026e22442418369117100760208137003a22d430d83690d2223e201fc46f09ed0076039808100fe0d2c022803f0086007409b82491156020c1b488f081071b543cf4043826e22ac31985590da216341b488f10c363a4c21485d0807f01cc09b808100fe0d2c02288ab007e010c30d836911e20a0c5de865f0559011604080830472157c02285d50e761ac2022c2390672010c022873b170d08e6021804504720afc11c83390c6600fc022873b208237ec640890b081237fa11cc08101061cec19586b10ba907ee40586a1067244ba039c6cf03f601fc03e807306321d0430d85fe83f73c241948041026e01f401f8081010646a439b873f116a26244db89a905c6176431582d30b4a204418f8df118fa1024493404186e204dc0208e7b1161010601f804523be01040228499099610ac11c843b03f60e34784848b0c52010c48d869d069e3ebc2c98577121508e673886b50d561a6c2458041008a126411c84cb08323ac21c6c03f008a477c1c6441989162134423880b1cb2127435e9033083245c224ec48b0c5224ec625895c885710ac738849c88573c2425686b5091618a41b380810c8a020c2ec87170082011424c8239099624ec215892e895b122c314813703f610ec24e836706e2227224ec13706e22282245c49d091608e449b448b826e1274454862f09160d9c7388956893b0db430d813706e21a44449448b826e122c75d83711131122e09b837111510b261b182c88907186c348445d86ba449a1d5c6290c950cbe0258be6826f3c2409b43198d5613943a086f8857f18542ba41fb8082011423b84d7093904de15f83ab026e07ec394808101060c641978c290e861764245845d0a0a3dc4241448b807e01147118c9708123932241c4830b2e16944c78f99126d120e4bb892f0b3a3ad44b8432f8086011419743198086011419782bf075607ec6148e710632255c883896288bb26142d289a288770104022881c8857169431486110d3e1af401f8faf206640742868841107620343a7864920e610144a084d7191d0eae1d582bf13610eae6148239127604dc0fd8a1b0c520d9c738895c86cf0fb42828f5c826f00fc022813723be246a09bc1fb0086011409b831f12160ca42bb86b5065624842c989150d3a18a41a7c6bd0082011424c8239093e132c47f84790dc247144824137807e01148ef869f0aa607ec35e834f0996135c09b8839206630a448a413791fe07ec3848e590fce39c4482838d08de12b4783875f026e243c1728fa2869f0104022849885130a247d282f31de2091c36c81170fd90cbe35a8f748633255c2d2894a83f707ec18c8927063f00fc02291de863307ec61489a901023c240418319065217644db832f063e3fbc4ce8627069e262434f860d007e010c13f8623055a0b4419c902e863f07ec46c831f06310d3e0fd8f09136e1afc7f7899c863307ec02080450632236435c834f103a25a21a7c31903f630a44d48f09136e26fc34e832f00fe01f4040808307da1414839884d108e202c779834f0cea007c278434f91b21ae402080450dc21b8c2658333093a1a5c3d4431983f630a44d48f09136e26fc34e832f00fe01f404080831ce225a41f6850520e62134423880b1de60c6435a801f131217642788fef0cea436c4ce432f80fe01f402180450102020c2c985a50aee3aa218cc1fb1e1226dc34e807f00fa010402280810106007c278846d0cea0c62195c043008a1ad430a85788597154c78e41fb8a4219020fcc6131e9d07d60688fd7022d06ce04a80d70ee21f3a00fc50b03ea02440228041036603441a7801f029607ec23b906303f2068c164849f06961a0c75e401f8a16007c16582d10c82034488d83ab0656249c4d489890856183419783bf133a10d47eb8627087e3c2408b864d136e08cc548434f83ea02440d9834f06ce0344020801f008a142c1d5832b083210ac1df8e83086a17bc784843b09e614fc24c443b887614344a8895712ba258c57c9106887724dc499893b12821674883442b9fde3c242ec432b8086011435a832b0af2091c2f88116883324bc286894a8597034432182cb058a180c1238e828757034432184591c02399c21583be871b23fc286890486cf007c2859169077e0d5e123827f022d0d3e0d980d103ea0244285814b03f607e436d814b008201140d182c908ee418c24f834b21a50d267ab86e6865f26a42ca899c8657034400f8043008a0efc7418e010bde453c2ba86a90bad0c667b3849c836706cc2858f428367142c32081f501220c640d982398082011411c41b383661444287894486531abc30e43198a160c6218fc36505910afe1b382be863319044b4887906220de4472431185120d7473542c98d720bac8ac42bf84fe188c730423989ae126211bc05500a61a5c34483308433015402886030bee0b3a0fac05700aa014428586431fae0b3a0d9c88b10f2143443a41999e2242fa0cac3d7233905c601b80491889046e1b9836b1479043e24584930d31033636a8730816b04ac05a40c980d60e3c3dd40b5807e15742ad8be2813f01ac1c78198810b129c08581d71891005e034806b01be036405a808516422c2408d82bf16562c542118b1f070e)) (q (ReplayFast.packedGroup 6 0x454a117c3ed20e6141475340bf829602ee36d91c680fb0d64232828305da3e3c310822f1b7d018e38591b2808b17043324005881a0e34002837c800f1b3426f9030800b018c00285cb0b9a1d04022800710c2116427285670aa2081404840078e8213942b39009040a3aac0484005800a001c294897480c700140318815134e0db41a888ec80c713ec00280070e823ee402289090c1e15a44078e59102a033c49288fd0c5a312a003c04509ca001c48988610e8215c403e85c11e8a159c380839f1ffa09ac74b400789ca1aa41d0883f0c3e409482384990b8e21940988091017e17fa002c0450c1613943558005101e211c2b48ff3000e018c42f88bb0742187c73782290176125a031c3631f0204d434b8f8e800f24244628135006e00e41b180c118cd001627d8645007a00dc01c8007000a1ce440a80611eaa0f8c68c8c850362380a002c04521d6249448485950009001e72c8627008a001c40a883f124a0dcc625864d104a23f2003c0450b2600140218006800b189c00240618d56139439c86c90df9001e79c8924800b1fac72c8007000a018c0308c4b06e220ac2dc83a90f6208d21bec38d081a39c435584e5007a01ac1be8f81026e04c42f3873912ce0db47ce88e28bcf230435286ab09ca00ec01c85e712aa3fcc42687b506120ccc8e645e790c613942b3801d0b5f1b3c18c456788d63d8a1bec8630d56139427d86890ace23042d7813106fa25543a08f350b360c642a8820700390df6352803b0072189c3058ff3109e213440687b506120ccc80a859306fa192a2d7c6a509f611dc49586c709ca126441e85af0742240c3098eaf0d4a00ec01c884d108e1ed472c8309066640543b985c10ada197439c895519fa259c25288228acf13942b385af8a5225222b3c13509321a5c1a286ad0ada0c6a1c6c38d1ce2256a1c6c40d0ace26d42d789190c4a0304433840d071a179c294897c8bcf1ad41d085ff011a443a2d7c867006e00f4309850507da103c3ee87df1012213c2b4897d0736233c35287208acf159c4ad90eb123201163098505008a19222b3c8670b5e0db4477440d9cf626bc206893f008626f401e806b21760db4479440d808626f427d8673134239c44b086ab0c5a1c242aa8037007a128c286846f1896217442c875b0fbe1c644068ee30ace260c79c8621123e0fb430685e7081a13e413a843f02f21a1c2c990f51cee08a441e8685115e463473188f28d0b05e4434803d00d6190c34288f302fe221406890368d0b39b43428e928d0f05e4434803d00d60c4c119864b222e0b44457917b0c8622140bf88f306ba39b4749828d0d0b0bec2b145678c12159a339c043137a1d0430d8dcb05ba0dc44574667a2fa43ca32ec03b007a00e467c856d1a2d193641f88708c9300dc01e83ed0a0a103a2b3c03b007a16542b344fb89f639ec4cb45298c1e3c94796856889f700dc01e8649121a184c27d865d129d01163ef804489f714a44c6803d00d61c4c1fc847910aa43fc23a88a706ee13ec4cd46498a523f144c64569807600f435185688a5314a4486864d1ce2253a294c03d00d6191433384750c92253c3898f93114e0ddc4cd85291db9199e339884f0cce3ac2339c6730ccf1a8c333896e8ce720343ad83ef0c1600f4035803b0ad225bc30f8e930c7e266c7c2860b20460eaa333c6a51ef22322326c6450c9211d43058037007a14141f6840f0fb61f7c779884f20e619cc35284f7119205e423246498c92229c4c6860b006e00f4326890d0cbb14141f6871f1db2103a326c03d00d63e4c388899b06f2446c43e464986d621f41858377133518765f28b70803b00748f04611803a2c0a2ffc01d23b102a600e80a889ff007427f45fd803a3b420c9c01d03250e6e00e839a8bb3007474345d5803a440a2d7c01d1091117e00e845e890f0074243459b803a29a21e7c01d079d15be00e856e8b330074742458d803a3f92240c01d0901160e00e8f368af300747944577803a3c2a2bac01d102d158e00e8ee887e300741f84561803a3aca2aec01d1d21154e00e8dc6806b007401a4091803a0242118c157046114c6349918700d5073e42281dd039e3522061c1570952030a17cc04f05f1140e06f8bce8a03013c5bb44b98c1212e2274c7151e0513763528c3489b31a74554441d82a2107203fc3fb00fd134e12690bc825f1ae409744d18d72406a261c6b9204d12f635c8fe0862f1ae418b44b98c4e3bea258c6b90e3512b63a09012815717ec0554071807a01c224ec6812055122e00e83e904e23c2a17cc0e705f1120e6d7837f1bf102ee00e83a1017511766ba8cdf0392370a21dc47709b204da218c05700a61b3426c8ed4885717a42f7843688330dc41b9886c872b05840af86e4871b0074231873b0c663cbc7778271072a105c07a838d22323b921c6c38d0aa10e561f183a10ba90e360d58498869f10c4216860486371ae418d433f82d2419c7ed431f85d60c7a195c01d21510ca6255877a863f1b6c7b2413b838204ea18ec0d9067d0bc61c383c307290b260e88200857f00dc06b874c847311dc366876e810f022404385d6826f1aac24d40cf8d9a1aac8f240ad87020df46d440a38d720bc418e4083834604440f18b1d2086028c780847f033902060ab813a80ff0a2c06780ac80fb18542e090f480e700740298f2a808b) (ReplayFast.packedGroup 6 0x6840d183a9026a3e047fe849908f611f423b82d704ba0bf400490cd065e1dfc1ea83c90ed2321c71280b100ae423c049820e8013359c0048c6e8443003c12e8647000206241d482d10a8604d40d08c69006e339c2e381a31f023ff424c8d1f08f611f423b83d521ee1d9c05880930ed6423c118400f8002150c29483a90002003c0748221031206840d1813505fa3e043a2847b08fa1dfc3b482230096040c17c8c8f063f0b5483f42f981d21a4405b8093080e11043b5832f049e3782111c0e90a49062658e84770dcd003e11081a1034605cc09a86b905fa30f46458e39031203846b490cd0d221dfc049800f012a1da43d384a119aa02dc6e9805101da102413580911c3a0f042068397065e11f4107824f1bb908860d082d1026a171c6358d291a46101c05b876d0fd2150c09a8d2707a2111a0c4c6b9026a14c407fc31f163900061d48001070236e2050c1c91a6d00068ea80a1075214a41688135068603fc00082fd037a0c3417c864704ba31cc6798d411b2a0384393832e80030b4429483a901420d0c07f81350312097432380e505fa06f418685350446056438d81250efe1da43d38001065e07342d38c8904423742000cc6f1a960004058422384ba191c0728c6919ce348467d80370096054c0e685030f321e6c745822309c103fe8c184e301fd0626072834301420ea429482d1026a0bf48c184e30a6a03fc208818902b21c6c09282d50efe1da4292832f039a11047c88c928a4b31c45b38d72831303946948ceb18d634b420381cd016e062428144119a4638f48558d6881ff427c07f834086870d0c20881a90752191c6d54411835236b21b2c26b23710d0e0d480a107520bf41b286470686104407285350e36356c0e68e0a882306a409a8d0e868703940d483a90a5204d41a186471a1d0d960d480a10a520bf41b2841101ca14d438d8d5d039a385a208c1351a250d9607281a9026a344c1a1c2fd23061c6c0df861e85f31d343908cf4836b0b5c19740a1a0320ea429482d1026a0bf432291831ffa15247c0849908f611f40da864704ba0be455680a1037a0d6c0f680ff06ca0d0c847823100720e0474c86b10e2108c6381823086cb097416882fd07820f5c11880390702350402587108463171c6348d1f19ce08c468d42f99f0211f434b868f026a1ae429885510a9206dc1b2830d05f205a429242f984ba0be41c08d411d3236d46bf832f20d6036c2548cb7085e36c217ccced19e6347c67d870f19ce03947d481c1200502860d480a1155a1dac8478d0f05f209740728e090c7e356a17ccd411b623a646da8103095241a20dacf8108fa04d41d485492306406429482f9037a06d41ad830d155a07b41c0841083db07b429642f987521d347c0847d08f604d424c85491ffa460c29482fd0ebe0c343e180a10ed6423c55686d71a2600e43a281590efe0b5470682f91c091dae02a820e8ebf3e0434b81350eb30d8c8dc474d81ca03a46db45258d72432c29283450e85104674c8d9704aa10423a2c125083a05746b64343868615721d4c36307511cc6081813c8e4f169c84a47219b2e351c63a82550ed60cba38dc1591d420492118c037009608c231fc3d5065d083e2b78035041e46e22e8c63f0ba11c4638881250efe31641c680db18bd1c460ae81511a851c3e0a9816119d11c0e1ea83c91a391b5e6ce8dbb1b660f1c36b46fd85de02e42b044119976036c36b43a9826a14a437e8413037603ec0b982d10752150480c8f8109321a5c23d847d07be46e4135841100321c0c0ce44138a8204d47c0849908f60f7c209805f07451bf6294870f0dfa04d40de80f707ca14cc1a0871105ae36bc6af90ab1c311c4609a870f1a290d061a080728e1f14fc37ec135037a3e0424c869708f60f7c2098f8f0745096602782588583040c2539068801305741ea812505821dfc0048c048deb04d437a81bc8df7191c1688c8d16e2112a111c5a704451bd609a86b91d2a0c5434b8f81093e139c115805f1df11b9607086e48ddb31c45b88d388a530bac29446e78a863e02372d051020a1d9c3be81228daf33d41978d468da318648df46c98c421aa473b46c788063fe2159c3cb070e0aca358c04f009a366a357cdd9049e3792356c6d709890d2634e833906920b0a34ac15302a233c2348c8e9016106ce15c81b28d1b056c3ae46878d0e1a34648840319091a3620284071c411a1e70f8c8d081238ea342c25704b637221ccc399006919ce2a585470cbb05cc07d832a8c9b180c2fc85192355088620e877f0ed21e9c111822100ce2c02324c507100a20043e2878f072200440c243f18d061a5c24b41478052051c06942c180723f72148c20f058201541f1856d05220fc41c5461f8222442a2ffc1032121179e16883aa81df03bc04845c78b8e31a40708d048b8f038c0748c648ae3015413380908ad3116c22a8090889736146c586471b210ffe35e91ce87fb0ff41ff8034863709b4139831a84873a0c30185630486045a065c0cb05b6112a143c247050d14a61b18e9489f702e40dd440da312126a1d4c20303790aa6137826b05510e3601b80e118b10d560b087cc85f7038c856428d86aa0a3434a82fb0bb106ce0ec81b286fb042c0ea8184859f188487a428b83ce4422143c63b1f6e0eec06882cf05160a1c2ea8035028e3e8a1accf3120a6))))) (q (q (q (ReplayFast.packedGroup 6 0x41c46c2402781ce095200fc5ad0b521684579400980a203ba000c00906c604d4013800101f6104c17c82a902e615047c0849907be08dc0484001804e002402f8363000204d417e801f1f021264051869708f611dc0dd80c323723a5458e822702e6081c10780eb01560ac4058906506fe0d941d1877f00f61da47f18560815704d41b1801f1f021a5c8dc822701d6030c24c80271d2a05cc322800900be028c103820f040606ec7fe90190d720b8c8ab80ab21e503ae02881b90ac1007e0138001026a05d410384e30a8614dc00f8d0d01d6003c308805300a20c7c63f81a10245007e01385370a86138c10381750012017c1b181350c8a09bc07f85770c220b8c028801f1c7e392c6708c95072e038c203819881ff0d8c09a80c105360f22075c363065d009e004805f06c6000409a82fd037a030405e80a3004e0f9429f84e70dea0d04075856907920a6c0da40eb86c6000409a826f1bcd028e05c80c106c604d47c0849908f611f43b583a300f61bf2013c13506c606dc0de8e7b0c8a009c7b684e709c61394075822b018609bc05190e70d1603fc2a68e7103d903fe3a185350e69009e1b18135037a02f406081b70012017c00082fd004e15340f580ff07920a6c0c440ff826a0d8c00082fd04de0622013c4e309ce0d8c09a81bd017a0304004805f00021ae429a80ff0122009c11b919281ff0bf4125822b04de0c5407f82650682082c6728d051a16340467b86950b610f2635c91b9062a1a5c0bb83a9893e10348718090872f0e5c72083c91c550e5e1e983c51c690c360eb87888563319463e8c7918f60c341b283d302ba16b4158437f81ae038c661431f863e1d9c3be90cd1aa50d96866812502ba353a197c2eb018509be134826f06290c361868c64863f331c6f690c11be50c366308c7d18f231b406e831e85f33a542a086971f01082e17c8da11a7636646c9832f0416169c7e642f982b21c6c092830d08ce1e6417c434389de141a18fc3d3065d0c360e481cd19890be664d82c91aa103ae02880eb0121095606c8cd681ff367c6588cc2816334246828c65080e02c2061c13506ca3a52058cd071a0a171c67280c31a05002600081350c8a002421d836305f206f40dd8b1d01fe1bdc1f486f109d61ba47c483151d2a09b434b85d30162122c04880d501da34346a98c7f0d22025466340b186c601d4058808505c503fe1b1813505f206f435c8f8109323ff412a869707c60e8418d8e951eaa03fc379857901f202147ff42f986c604d435c80c1017a095437b83e909d63e2418a8e9504da1a5c048849f004e40a212ac1351f02126434b847b210e46e2007c205040e0242004c1350c8a0d8c004800f1fd60bac7c742318ca6176c32842238c161a7452642219bca0dfc6d141b580a206266638da31a1a354c06c81c90e35048e6f58d0d1b0a354c84e8df4801f04d435c8e95062a1a5c00740018a520d1400040ff86c604d47c084990d2e11ec23e83e323723e3c84385d301823bd431285f90b221632000c0010a52191407f81231fd612243914123800219141b1800881ff0bac00081350d72191424f8fdf0eb102de79286a31f8102c609a86b9004e16442fc8ef5231d021631e8590801f3f7c24f4009826a3e0424c86971fbe46e2000c2d1026a0bf41d4800f0012112c00080850c8e349408281230efe1da437d408585fa325c3728d30800302143238009075200040d78e0e810b002400081af1c35002604280b7000214a400783a9026a0bf40dd830d0dce06242a1825d0c8e002405881b507aa169c64390951b9d02c6025825d05a2171c6768c691a3e00dc1ea81570c39002612e8ce718de038400440858002150c09a80010a5202c407981af016e0974323800f02e60ea47c084990d2e46e4135820f01fe021401c8151219a1dfc1108e2505ae0962110d0cd0f061fe40a883d50a7a133c25484a71c4d02160d780f3026a3e0434b91b904d605cc24c820f19da347c381853d010a348207fc529000205cc0798135093206bc7c08697237209ac107825d0c8e003c1d48ce71a6e359c6b0803902ba0f547fb804f08ce454205bc0ff016e0004294800f026a0bf40dd830d0dce06242a180e904421d143bf87690dda088c19782551b062dc463b422387a2110464782fb1b1908860748c6b1a5233ac67f8d27080e012c12a815707a220d20c4c47d08ee080c81f40ff8002150c2948001001e02dc0c480b101e606bc0748173026a3e0424c869708f611f48dc826b041e0884111806f049e08c407f8dde8463040c29e90690952129c71942238206012c197907f078a38b2110c20f01d234e46b681051ac6013c18f420f80ae0f5c0484189816204d467581890a86349a0c4ccef07a2021429e8d2c816f003c1d4813505fa3624691810502461dfc3b480b716e2322a05bc2d7075214a400080b11ad206bc07981730a8604d46918f811ffa126471b847b08fa11dc05b832f049e377407fc0b90ed502de1e083c70aba423c71440b18a8605cc7c0847d08ee080c0a6400f8a5200040b983a9026a1ae40d08531001e02c4323825d1a4a323462080e101fe35ac197869107820f242d380951c56425466b80571baa03b4135809081631ae429882fd192e34c40708e411c9a317420380b70ece1df420e80ff1af1003e00085430442003c32380010312) (q (ReplayFast.packedGroup 6 0x12822dfc0032015066600181988523000c148433f80060cfa1a7c003069d13a600184e88b53000c7ed410f8006043a2d1c0032131156e001881e857b000c15e40a5800602922acc0030bb1155e0018ed28a5b000c87044ff80063a3a278c00321fd136600190fa8987000c83b448f80064122226c003098510f6001848e883b000c30243db80061a621ebc003217505261c790dc8117052404543838c6e467a130c26107050e46316859720710cf635f833d0b461b8a011c61b0506008a1c1cae50a1e2bc2177ca010a1a2832157ca070512271a127c69d22ee2134405884f101a182c55584d907ae447489c804d049e110c157421b8b7e1afc10d42af82c617c2146c76b05dd099e1b689da84c3144456c421b8c4e45ca0f6cfef08e9032600186ef067d02d62fe8f3c813f1434296407188961072035c5051d92208c33883ed0cea2f4c27840238e2a0a3200fc36309fd000e00180c903561c1200bc0230fc6111a001c017013e000c22c806b071e17ac729853f0a6617ec349806b0aae156c33f84d72326007c2048b2d016a10f200fc63f00e245b200bc09f000614fc6294003813e15642ad821b003e000c035838f03da027c2f985fb0bd6005c5dc8baf080601c43328535086501c631f85590aae01c45628af91595005e7f48017003e000c035809f0a6a19442f985eb0cca01ac1c78c2503da18fc2ab855918b630fc038863f00d6155c2ac84030ca62b1456587e515f21f148028c30803f000c035809f0c7e00f42f985fb0aae17ac2ac82af0b9e0fa4335863d0c8a424c8ee85350496099c00f8baf17460f2c329804d0fca13842d483db0865007e04f85590ab6007c10dc4d714b9007e31f809f07d24774133824b0ab2155c2e782af2126191431e800300d600f432382610436100c32987e50f8a13841c8815f070e2fea001c09f0ab2156c5d98c39002e0e0c6278655189a3fa452e83db09462dfc0a981cd0402054c03583cb002e18fc2ab85590f3a000c3ea801f0899195629a8c52870718fc2ab8559055e0fa45f8909307063002329c403089d19462018c3e8c8f01ac1e183cb185518fe272809e8c7b005c5d780e91749189632186668c3f0f5487b45a98b522e9c0aa8b6c8b53054c0af8b74890f19547bd41d58ac2126a0e1c5a90d5d070624381c11966075469e41c18386070464e4295852a369a010c02b004200a414285d88c3b33246d246119efe0f8c24c45fd8176033c11c83dd00e516f612982588903161c41442a782c6056c6884297852e0a9c302408b8982015c240400380961e5c3cd878500061382043c08b0b0e021a105c5bd041517c61e8805c8abb2acc1b48a56808b1854022452d88de14b2198c331065a3c9c2ae43bf80660efa2f7c69d14fa1a9458342ff85fe473c8118a328b7f3d6c89c43b58c760ed42de914284831b2c2df82408bd31a7437045d388a21532114c229218d171e2c986c885ff202c35086090b4a0bfc16545c38d4240b22dbc75110a23e822d9c6a503f10a1e7088d5f094e3862121c2870485163e31b82dd22190b66068864305b23e5221ec5f3178a10f2120c2410b1d16c62f785f70cc916a6128825b1bad084610884bc81b7096c06d868c81170f740458570845b0654116820e851f3bb414745a78b8a170c04841198aba04622d0c5ef0bee19a22c8c49907be3dfa1c0c6ef0dd61a621b2c3811bcd08961b287952101085611282148b171a9417387be8afb391c6ba84a91c6115e60ca85b31079106e08191ac87331a2424b419d8c4a067477a841b050a0a041cc456f8d3e1b8a298d0290b1619a2296c6291cfe13e2294c4211c0d149634086890df1140e00e86f889d70a0401a44a18c363baa24fc5ef0bee19aa0bbc1771dc112266b28d790afa3532243cd33195207246bd448587d20f94334447987d20f94336444b80a2015c21a444185be0b84048443b86da0dc44e141d1997207446b881c919b90eb61c383c3075910762b19128882b105465a8d3f03aa35f220ac4151956072469a44158386070464f4341a146331a09dc10b02750be617c83411aed104e86687790f0a0ff20eecd7503ba337a164c0d9059110461b185fc857f038c5b340b78c1e02da09dc1530275012602482be87fb054439842cf8b920b3a18bc6bf062d0f5e3138eb687931c4c243431b9b0a076c6fa41d1839a07446514221812215bc18d411b86de046a056c0ad04410df629784348007000c4dc436581320df210fc0e3043d0ab61568189239101c60388364855b062415685f908650e8e0ca85b710790b6e2f485f1058d08b611681b485b30b6c16c8090872f0ff485342cf845a0b3a091c52102461cca078c0f11eb10dfe7f98f571cb50d965668ac6868307440e68ca6863f03740748cc685f335246e281df19790ac607080e31bd90aa630590d71d610a966aa8dae852b332c0e48d5684df072c6a9425581b2037c63142379bee375c2be8dea814308dc12a81c30141095665681c1194108de6a08cb703aa35fa105c5bf012107b62f585fb082900261388008837311e42428edd231d06762f78f8280e316942ce8ac28037100c0384019803600640ce41b58d6a403a0ccc2a5052906262f79140824714d42e840ff8c1640d47f940ef805a4482075c47d08f2457a058c9cf0672282a055c1cd0a05028e2178dea80bf) (ReplayFast.packedGroup 6 0x15040088d531be62c746c284ef00be3434082831b016737b46f984170251017e0088d5304064422005c00b1a1a017c033c1ad1bcd017e2658da30a9615440e18381092607a46d180111aa6132c2a5800b1a1a0594884907103de3614663831d0572375c19180ac809b0f9c2b8400b899600446a9800b02d201346d1854b0aa2070c1c0849320be3c54082805e809b002c26580111aa6014c0268df50a8e19cc6fb83d500ce128c83584cf1b0a1fdc3f881e30f5e119c1918dd704a6047c009823520220ad40788cc680cf37dc1ea80fb1be600446a98b1d1b0a3fdc08284ef20d61de4252878f1bd60f6403381bf03ca061404c8cc680cf05a481f8031064a0462026c0111aa6002c01c8bf70a76079c19f8ded07a204946c28ff7020a41ac3bc846709461d8481f802f0646375c02680670eba2c941268df7097a3722033cdd717ee019c2e7831f056a0b6c21784d304760d3c6e48211046d002e0598ff71b0a002c0d18de6824b00446a9851b1639002e0598de50072132c6d1854b0aa2070c87e838109260494005813320fa1e6c19d87f28167132c23387990166368c2a58381026502ce6f280b3025331fc0d78de681671e0c3fc90e508ce1e643bf87a7016604a403480df01ae133c6d18cc70a76108c6fa84a51bd504a66fb80111aa604cc0948da28267070c100412987ce059c07d83cf0ae209b46eb8dc906023eb2059c7830ff21dfc3b484cb1be600446a98ded0aa2151c1e8840702ce133c17d805f8946017a051c76720a1004600880a3025237cc09f8def026634346f683d11b0a06ac63f82b1012e101c78880b2827f04cc6868df30252361408580a31bda14dc6fa81d709de105c0d58c7e826704a46c28df302a2042c0518ded023e1de478b81331bde151c1e89069095237ac2178cc7063e4202099c15102523614085811f0f061f040518ded02ea14dc6fa81d709de41841a18417094612ac200840318fe37ac6f480f3041e0e8c1164129833e343408181510146068463f8ded1be6074c08f40f79faa4302051c53b1bea15046f784a7014603dc686854f03be04fa07bc0a3084614ec6fa85411bde129c0ab8df3198e067c6c284ef2335028e29d8df50a8237bc6f583c7058234340cf853b1bea15046f78deb078e0b0468680a3094e04cc6c240a383ae067c6c240119b46070c00880a30a6637bc21081a91bd63434254854e8023368c0e18df31bea152c2a68011044a331c1948de901ee34340d28c7f01561024094879881ef054c0e18fe70ef21e1407b87648653089466380f709220ca468687790f0a17fa07bc4ab01ed0ca624890cd1a1908960a981c305921e5c78b8225214631fa112c0d9034a42ac68640a39b46054c0e18df31bda153459e87970f321e1478782251b0a028c66390c118fe06948268d0c8147028c0e181531be62cf43ce87d501ce111c2038c7f034a428468642259b4637b4073906c802337cc6d18d850a6637d42778011065208946f5813f8846331a008c10b02a6036466384231bd612ac1868011027d105e15880970683101c7e580b2835306a463f81a51b0a10846f583c7095216120f4c4a31e2906a60b081c301be08043cb8f17084a0d0207bc4231bd501ce03980df18fe06a46f3407387ca070c20b8d5303d2331c22f87971e2e0c8c6eb90850572025463f80f700e6092c062445f838608040ac8365034e343220bc4af1a1a070c800435f9bde070c0f48cc701b23c52137c03321e1074e3bf8769057d070e0e1826e81470f1405141c38386074c6fa41c3837e0d7c6f7845f094612ec6f581c51b0a12bc686803907020f1c0278213038601721c0c0e701b237b42128cc6838706fc22f84b7082e2fdc1c08de50386097c3428df70ad60514247438188be12dc0df8bf702d20cfc19183210d72375c1298df70702426a257c1a706c9124e1e384211bd5117e0df8417029a05a40fe80ac882f04440e28d8486bf07140e98d8503d637d2109cbf702c2057c0a981591bde37946a98d0d22120c941908493095e0f6a001c61b0005064e0c9828306ba204c109835d0506204c767826901820d7c102800f08be0e761ce841686bf0d7c1ae828310263b3c13480c10e2a447c098845f082e0e7424884d9088215242a8872d0d9e1d0a0c9c28306ba03040c98fc680c3018428789f6800f001c18c863f032a146c11c463f8d56137c7b043199d560c642e585cd0e82003c31f43198c821d0423185b11d9a0c6427281ab1ff919063a0863f88c646f231ec4071699049e3cb84cf00d20802062cf170ec2049c062460587d2024413991a68bfb014c7a045f1842e13721b0c061157a17c455f836d06e22a041b08a3e8be301848108abc80c3018454085f3157e17c44f4852106ea190451f45fb87161262030c5f3157e018455c83458e762ef2030c5f3157e01840218aba80c300045318ff3109a202c03085f113d20ce489c8ab705120dbc51f40618be62afc34e86a51576298c1a280608be717c41b989e88be33b0c540830b06da2afa2f5c6cd0d56176623b83da8b9f0c7c071905318fd158e42381790bc113ae14284ea8a9f055c0818fce87ef18542d386648487158c822803480ff02e403f40cf88b2153a05ac52307ee090a010c0cf1e7a09cc05a400380060082243c003090d0a5e00182968703000c1c044a18006))) (q (ReplayFast.packedGroup 6 0x189404d80a1056e39ec45940a180a2014c65284a919b1026e169889e80c7112c0d48041000a1c5c3948aa5089606a4020850b1e0e018c28585170a3624e44968eab1d922402031c44b03520104002850b1e0e18b429e806306ce145c291895f10f6026c1b688e680c7112c28b80a107d6015c028919900c5028622581a9008200142858f0710b23b8c42d87090a7a015c02881e303d243ac48b891d23321a74301890710c2011c028805308de3e6c0bc818702fa05fc0bd80a1074e11143f288df1f2e1d241748f51117907a64408eab10e5078e02b8051206d026e1ae809b00fa0bb418b894c813701dc028805300f20d2c46183390c3900162858f0710b21cf43a08005134a3b8c28585170a36256449c885700c743ac48b40058af61b74002850b1e0e2164771885d101a1c643168555008e078c28b896503d216e441585230a3643ac4438943124611bc1d3860d00c60fb427c9117041a026c0bf817b04f907a62858f0710b2145c4b28ee303d2248c1f6843112863e6c108c1790a46221c0bf8e6311e907a62ca9023130d078e2858f0710b21d3c7f985170002230c03590eb117901060d4844b0a16078c0f487390e7a26b44e084310002182c4a388dd1fe61a94427880d0426262c0208593107e24a462a851712d901067f9884f101a182c313805700aa014402082108427189c02b805500a212e42ca8211916e192c168862483d3112c0f48521041739ec4e041e98896148438b844b03c61d0a0f2c05100a60a520f1c73f0e761d044e089bb0a16145c28d8eab12da07a44a341a9889614d428581e50e7e1cec3a081a91376270428b8eab03c6074a0f4ce7d125106a63a0873f035226544cc85170a363aac34e8953126a472c48841e58896079439c873d041607a44c989990a46146c43f8935150e2164000874f1fe6232a0f4c05700aa07a2105c05700aa267c0f4c63b1f150796225805700aa079431d8fb683cb142c02b805113262654290842b133e1af48b8885b101607943fe899883cb079435991cf1195079639f89930b4a0c9c4b941e3925239f44b641d380ae014c4cf894708ee1ab20e7c05100a6080c8d140858d9602120e0c3390381070e33d86830d720cc20dbc4d70bf906a602b80550c623eda0c3c05700a2014c20a40b38c8a01d403c82b505a602ca0b5cffd1efa126425f86b50329050e0a1856e82d3165c7a98143866612c209fc73b027b080c8c54133912e128c23a9137077a082c0a184c0825318cc27f41278daa1cba092d01f0a0a16da08cc3f9207a18d415e8dca81e3049452f835d1b02234c0928a5f0326299408c80f1024d04667638a7c81e3049452f811914da274c2888ec901e1049e73d8a7a824b04941b6852114f904960928369227d04961b68a7c8233145c08c8a7d0a56223c4e9819b14be0dd489f41198a2e04647398a5e8233234c2638377079228a2088c4e7099103c64e9837b1e0e28a41448a74815b0dcc1b58a8e80cf067c24c402587da027a00dc67b07310046667805719a6014c653801b035a06bc0d18c9918c6337c65781510022338429d853719ae336c1e284a920d5006e667801b199a015c66980551982014c653805b197a054c0138111015a326418781b1034e318c65780f100ce00dc012878b197e093462c411184aa039414f800a815b014c8008ca6804f014c0e74025806e3c142af8053194e054c02b8cd300aa330402d802519a215b42488ce319b6094c25491a0804b015c66980f1006e016c1c382f10f661d5c1c9840919bd006e0298ca70036009401380ad193103c61e183c719a2124466d4027826a009400d805300ae22fc36d847709ae1312012c027197e00941518cce804b0bf40128027197e006c02a805319820944653815500ae334c02d8c63006e03c464c83fd0f16333c14c800b01c20e3412c83c319c643c466840f198c6006c0298ca702aa015c6698cdf01e232f40cf8caf0022042c670813d0f0e3c3c15f853b19ad03c66678027197e0ccc14c904a804f006c0298ca70602326466781ad0362069c65e82550ef632ba00dc053194e015c66984ab19c212a466d8055198209440aa805b01e2335c1e2853719be32f4013841b1932124400d8cd081e3014c653805719a612ac67084a90a66336a059c2e3001502b63a583fc80e70614867811e80db1e343c287f9024d019e0a98fbe80bf0f742408587077d004604b830c8017002c0088def02ba34340b080671b450046005805f1b46057c6f280111aa605646868bf70b45017e10185370a82135c02f831b1be636146fa84ef0016053c0088d53029a0404059405f801600446a9805f00da368c0cf8d0d02ba37bc0f584b50a8203c2036c05f094600446a9800b00da084c26b835e80bf00446a981110016053c58e9071029a368c2a5854d02be01cc6f2400b8022354c0058def00be368c08c8d8503d615340928073015904960088d53001637bc08c8d8502d6135c7cf411980be368c0e1800b1bde37cc08c85331bea13bc0928cc7025204cc3cb878f0f56061c1b685148253368c06f8c7f17ee107c213829706c9049606c83af0591046602f8da3038637cc6f68b3d0f2e3c5c31e8c7f01ce15340bc800b1bde00446a98bf71f76331c0f7842d047e43e414b81b680bf002c6f784d700bd03c6041843480bf002c6f785371bea) (q (ReplayFast.packedGroup 6 0x408451d81e51d12270a0f2c043026628bc237870b0d823fcc092884f109a28b43ad880b05fd078e0ee83451479077e2828dfe83bb07747388a3083bb077c51d862303be28ec2798f7703b9077e0998a2f0a1a010c51386a118aa078a0eec133145e14340218729144e0ce435086c10dba225451b87430c5245bc553885d10b6164c2d285ad0b5620343da880b1466396c76284cd042e20fc516860d06120c0c083875d08860b5c327413383be010c0ee8a370266441c2ce84a30b2644da099c04303ba28dc34e8a3d0a3a11dc26b86d3074a04cc10d8eb508e9077674e8a3d03ba080c1b989c283c743ac51641dd8a361164773413380860ce42268a2681970c2c4e1404383be032c1018a3903c628bc0038a370c16010c51e84df0196148c2a4854b228a11fc21f845b03ba28b45188133109e14141f687df101a102c7e19197071e171c51941e39472010c51e80cb0a46080c2958a310a1a1394875854b145a1d040358a36819728e402180cb147907763a08a371fe607720efce7b147507760008a2683ab08f410a41d386e60db44f140cb823610ea05cc643019501461408d44805b00b401480b900a1074614283fb0839073e28d84be83930bac35c9109215e16fa0e0c20308b2148c04281f71cce062c05a407b80f6064a002c0050c09064e0028192836f001427540b5800a02d20d4c0050485067600283f680470014011419b800a19720c3c00503a905fe00282d882fb00142d3417b800a140a07fc005033902ce0028440815300141cb40a1800a0882007c005001d027e0028568813700142454091800a0caa00ec0050039021600280a8803f001400f407b800a104203cc0050ab101de00285d480eb001435b4063800a0e6a02bc0050b350156002907880a700142cc4051800a1632023c0051ca101160028582808300142bb4035800a15d2013c0050ac1009600280348033001404840118c123f0a002c00506da0042002c0050022014402983731cc621bc10181f0800b39ec0138041003200440028451004a01140db8054808b14140db85f2804b06dc4a14019808205e400880050032066c0c7845908a201144b289a5004a248a022c011008a0dcc43d4045802214142f08917108e3fcc00088bc8033009c738807700ea01e403d801904064442013c52300820114002853b0a7201440134045800a14e403b807500f201ec02b801910f61c94443850508a221ca020c005008a14cc29c804700c6010428d887680c7148c02240578022066c1b6886e808f0114002853b008a001402880530a721172022c05100a601140e880450022001402b80530a8213042a280471c96144402ace711259011e02b80530a2635c471784a91c85011602281a30022011c0c7872900ae01541b881f502f9011e1b8836d10da3c044374045802244441b680628023001403b807500a2014c03c807b0022011429c8545010a011c0e89111111502162288004808f01144948e7112da141410540458022001429c85d080230334022800500ee01d4028805300f201ec0088047010a14cc6b78dbd0392148c4454085808a011c0bf800500ee01d4028805300f201ec8bf854b05f2251c272888b1376073c0f9869d12da05e4237822f08a224a2023c0510022001403b807500a601e403d82030a7615044458d6f03be3922022c00508b205fc002843f135a000446e86a510d6015c02a804700a602cc7f988b7109a202c02286dd010a267c31382a901fe0b5c12e85930b3e3a8c0ab8488808b2374265807700ae014c03c89bb06960ce46ac913903a5010602b80530af90016002804101360284059809f008a22da04fc0050082026c87580450142027c059889b089605ec285806b1145027e05080b302fe46a4459805700a2112c0bd90f30a3625941f589430422027a0bfd1a9138105ee28b844a814326b4225852306e62202022c05700a208648794041800a05fc0508bbd00ee01d402b805100a601e403d919907f208640208ec3083225b4445850503b901060288057233208641fc8041008a23ec44b862f06f621bc1be836711c10116028805723320864225850b00ee01d403c807b02f60db4022888b13760df473e89468143028402b80511d564664494821906e2226a050c00517790116028805723320fe44b68eab1252112c2858635008a02820bfc0050c2e014402b9199043222cc1b88bbd138105f645b836d112d05ee1bc8375116d02864c584310d4631544a3409b8a42112a031c35110dd01064b688e706ee228a002c44b0352010400280630136028450d873f13650286031809b089606a402080050a163c1c42c8ee310b6202c29e807700ae014402980790a2e148c28d842b014226944b28887128646641f586031f3605e40bf88f51ea20d2c0e088d481431acc39f88cd06723d4c193897a813701e40d4857b08960104002807b0c8a175c031850b1e0e21743ad885b0d861c2429e807700ae014428b85230a3610ac04d895f127a220c4d9846f0d6603c41a58327130218242ca82cb0d4e45ac0f2409b8896146c291851700f206a42bd8041000a01ec32285d700c6142c783885d101a1c64316853d0a6a45e489d859d0136447411885dd0c1a18240508943064e24c2050c3c500a6028406e84470fc61f242848f5d1b8235cc0e4887a8137015c02a805105a2) (ReplayFast.packedGroup 6 0x246af81570599005e00b8037801a14dc70a80091abe01246c3810b001a38640eb84ef0356077464140179c220f440048d5f02ae01246c3800d02da012c70a8017190600dc20380e3215a1d9c3b68f1b09c21fa4125844f0032133c26a84a90b5a381c1ee8e1a8093067c0064021833e361a00bc1ab0019005621782a4801b00346d7804f1c2a00546418021092214cc70186871c1e0f2c00b40219b5e013c2a884250012357c6d78153199e0a940634015802a36bc027800920da357a00ac1a51b0d00366d7804f002a00246af8e19039a054c10087970f321e14787906d0272361c00681a51c2a320c84b8212802b00241438e111b5e38640048d5f039a054c0368081027600346c381a5190602ac06f8fd88013002400a80208013005400483250905002600a8483002a36bc024804f00120164100879908ce1e5c78b8c1906460c846ed810f1a2a417c846800d1b0e421484f8cce80b300546d78c1902be05646fc8d150642043a004c049002a36bc0048e19037e071c83d8d86809f037c0728c8280930054004917e804300242a540158042067c6c380491c22005470783d103563854641840701c63c4485640218092384468a815d002a383c1e8804f0946133c3f88f0f0042361c0d080831906333c8608e148043384468a84a31c1e0f448354015809e012400480151b0e067c228816a802b002402781791cbe385470c80fb0092384402c8d1500b6008408680091c3213bc0278167183206ac10191831906395400a84d91c0610240ed89ea802b002470c83210029016e20080091c320124708804f1c2a016468a84ef0946141c40288071e361da402d90ad00cb06ac641405b80d201942674059823a3fdc3c1816b0f820162027c0491c22002470c8b1d1b0e080c81f91090062045468a804f1c2a3fdc3c187c10b2201662008342809f00242a38049840638540048e1909ae2c746c384ef0a82383c0b38c19207e07240808113022a13f427280491c0610f41928015802a37e2024c0091c3213bc1e5840303b6192200ac1db0161002600a8537002a013c0048c8301c60322004c04f009200247034049885e333c009c0dd029d00260048e03002a004c6fc80490356361c68a8e111c2a058c36380c8801300540098df90092013c0d58d871a2a041470880591bce3fdc3c187f902ce14ec70780dd21ca333c70d83e30011016668a805900d2036c07481f0809f384400a8095190606ac0248d871a2a04140098df902c6016c703804f078e1d7412d82571bce0a6c6e6405b8092361c082801501e6004c6fc816302ce10bc0aa805b0eba092c12f85531c3502560098df91c22058c0248d87002a059c0f380951c0e12ec0aa90c90516040468a84211c1e07cc2028e03041a039c3ae40958026028c02480951b0d028e0248d87012e004c6fc801502ce096c12f80e71bce386c0a580531c1d025670880371bf2140405140498026005458e81eb033e128c25d8e070342320c0418ccf012a035c70883c7009e345401c8df9054e14ec02e8e0f01ce052a009c3231bb6051c66780131b0e076415c801502c201240d98c830356345406287791fee14dc708416181ba032629d8e0e809300540f38c19067e1ae40b382531c36032484d4013828e333c02d801503ce306419f86b902ce2c740f5819f034212ec1918e111a2a320c7038ddb02ba0f1c009824b04a60d2c3778e1a8027035c024875d0ec2004c8084147802a079c076842d1832020c6c3851b207e0a2c0a38d1506460ad43218ddb0a6e06ec7088ff70ef21d8426981991b99052e1598e0281b310bc6674015802a07ac6c381611a2a04146d780d90295058660c85a30905005600a8daf1c2205840e28165221241c40f78d87199e0c7415c8ddb0646120a0e2cdaf002a036468a8483155a361c082814b838a417a073cdf904ae07d46e6401581ce34542598e110976381c1e38daf02c2128c26790690fde005485c40e78966384425d8e07094636bc60c848301ce320c0a5833f092a380c70a838708120d52073cdaf01b2128c2598e110976381c1e381a51b0e071478a40d981ce03640f842138922380a0aac3d1029f1084707403b829e05540a880191bf23454135803a81cb306407380e501b2383c6f38ccf05260a842614211884a38620facdf91832094412d825f1bb6379c0fa8e1a841b013c02d842f1c0d082e07180d703e3383c2128cce807737341328ddb04e6386c0478035001600ec125819f0356361c64180e116e21d9c3d28fd31c0612540f88d5f0922187c70841f1983207c20fad19109a20a420f9c21f1fa107c624685a882d711dc0b541e9a0de401c25483ac83cb09c4023404184c601020f1c4df0a91077604b80e3068106e68e78f571cb904fe30d84e709c614fc059866882670b7413f91628247169411141098212041427b40cb87de13a2028c6a5235d010e24d849d0931007e0658133145e010c0918a371eee28ec34e801f147a1cec319806300a228b40dc8a31235e04fc4e141b9826a1ae428c901909c606e2028c363026a186c35c84631e5e4104060911f07ea026c0288186803f010c0918a371eee28ec34e80cb026628bc1b989c30a5628c48e5801f1459048e00080cb944e077451e8e711462078c51b81230e6e28ec0f280ca8247078c51b81dd147a048c7388a31144e)))) (q (q (ReplayFast.packedGroup 6 0x164c1ea80930cde18bc0e0801e8127132c7638a8f01e60254545869d0d7a021454485db0bba183c3958a8510b21ad486f82291dc6085c1848303023a041c0ae9069030e3e6c04980d8812b02140298a88810b025405380a91506021405f8360810b3b1c54786c501e6000452d86a50c52182c04240a793ae027676380ac812b3b1c54780f30c52182c54586bd0d3a39c4541809513ae1444337409581e63b1c5478a8b0d7a1a747388a830c52182c4128361010b1434337407381f601cc537809d153e021457782eb230604d456d86c1012a2ba4792884d101605a40a1859306d2032204ac07300c629ba042c0950e82021204ac073012a29ba04ec0731eda29ba042c0db00e70d4407d86a5153e01cc13a85df0bc609dc524809d15da3fcc427884d101a202c0428aef067244e42938aea810b139407d809d15da3fcc42687b5109e20343ad8a9f00e609dc524827904f6178c2ef827505ce1a944b3896b025a149c575808515b64414236847308e21aac05387a10936125c08e838f060e0c1480b83350439021654f807304ee29241b58085141d027654f807304ee054a039ca9f00e6213c1b48a4901f63fcc0a88aec80e72a7c17380fb0d4a04b408b821702aa2bb43058ff30b16213442387b509ba0c1c1b48337020a29241b58a0f06ae2bac3ff809d00e505561b48153949205461b587fb01a2283a08bca9f06d60da45078a4902a22bb41ab8aeb0e32189c13f8085022e2b6c11983130b2616540da8ae882a3070452440bf8a5e02fa0a7c4590aa1017e319806c80b3017c02c414b8bda1804155414789ca1aac28f8f610472083c1678194805f164c0da8aa2805700ac017828c80b339ec02c405b9cf6016a09dce7b0bdd04e673d8f12825b39ec79940979cf6025a094ce7b15c1047e73d8a0c823339ec51241159cf62792089ce7b160d043e73d8a1c821739ec55a41039cf6294a080ce7b15a903fe73d8b0481fb39ec55740fb9cf62bc207bce7b13e903ce73d8a8c81c3038479040ed89f6009a00ac2f5002903a6326812881cf39c450540e58cae196c29640df832e39b206ec36d015a275a06dcaed000229ba06cc1050306047a054c1910151019600b8064815702ac4ea836b14c102a62ad82f705ea02a206bc5930b2e07b206ac6db0bb103268988a48818f0db41b8801e818b148c2a4404d837e144c288804c816b164c2ce80b081570db405540b183da007a055c3731395028e1b9826681330d4c14785f90c0610e204bcec70e85022e043864501163b1c3fe409586c60022045c08b1d8e074c511408b86ba0022043ce7b1441020e0d6849a81030634895406f8c2643ac4f8403b8076399a036c0b32219010e3a080430e0101a6137908680cb046c8a689e680c30b1487c82c680bf01540308ac080b71d0c004405984c20bbc512405586c2144c28689ea80871d0418c805500b21bbc2e0804280b31d0402d80558e8201640b7874100aa159c0d681ab003a479c8b040558d5605bc3a080f900a9016e292813680ab1b3c0bd405380aa014c2d7405580aa13943a080598aa211ac234804480ab13943a085e51d963ff42e680550262015a02ac0590e823b2c2e580552379016627287410bca3ff47658661237a03e40b6801c80ab003c2e684ac80a7172c2e6800e809f00a401786db011501364fc837315b5012e362846f1bfa211c38f85db0bba3d72024c12d030d00f638981188077021405a4037818203fa006c6b5001900b634f883680430d8c016401786e610ea00ac28103a9004e38685c2801b0e7c0be91648013005c70880091abe003414384a91c0e036400b8e110012357c00684a91c0e0a1c0098015001b00246af800d0826345200ac0171c2200246af800d1a2a040c02582870952381c00a907f029d00560048d5f001a34540818151023e1e0c3fc877f0faa005c70884a91c0e0a1c2518c1900de135436e80151b5e00846fc915b04b609446f38ddb0852017c04382bb090d0086037824b02e6008470d825d0b5a379c07c820f0a76380c70786531c2900860b980091abe003468a810302a2066c1ee8e0f085e01546678c8301ee385200ac0091abe003468a810320be07f400b8e110012357c2548e07002a0a1a00bc037004236bc0278016806f00846d780090396357a010c0091abe14dc70c81e1001a345400490011abd005e0048d5f001a428468a400d801a008400680171c1e00246af803703ae14ec70c40378012357c0858037007a00ec701403d802e383c0048d5f09223844040906f0a520a1a01dc00d0356320c04b8e15006e00246af810b002e383c07d803d0ec61e3c0c284ef1c32012470883e5007604e2024c0171c1e00246af906f0a5100f60048d5f01fa425a01bc00d0f0e3c3c3c880371c2212447018e150356320c04b8049212d00de3c38791006e00f466740498012357c0858097041606142778e18807b00246af810b002e383c00681ab1906025c70a818509de084201bc00d006e035c0324037813200246af81570f161dd43c3810b001a005c70780fb02da012c5fc82b5006e379c0298e1b1f523734134801907be0f647018e07007a0e1c0f485bd0e8e15ec6ed8209049100de0048d5f02ae1dd400680171c1e03ec0b690831bb6013470d83d504ba05c40324017801a01246c3801701aa03b466780371c22) (q (ReplayFast.packedGroup 6 0x18d402540e38c62012a06fc61b0095037630a804a81af0b7402540d18cc6012a067c4530095033622c804a819711ac02540c985be012a054c4610095026e234804a813319a402540958d3a1a94078408b8e82080c067406780ce022a035c36300d5021e1b1812e80df1d042a8400d811a003202dc0d7003d012e04a806f00963b1c53c404b9d8e026c037804b010e016c558809915be0494054409980de026442687b501362ac426b80a91cca100402d86a5010e07e4117850b0cee05ac08e830506720f5c50d40a980de064c568409b86d6012a04ac13506c6024e0048f3f012d01be1b9804b80963b0c037404b80962094037404b812a024c025809700b6286c34e806f0406021c29185d306da2b7c568846f013608ba04ac0930096025c02d8a1b0d3a01bc101808715622a4c8e585230ba62a22025c05b00de024c101808701522ac4549852309ca14342a4804b08a2141404a40a989ca01bc04982030a46016c2a48451010e0db456f809915a2211c28283ed1de600fc04dc17906d207dc52a4093861601be763806f00b6026c4f08715015227f4049869d0d4a286c4e882ed0bd501be037805a8127287c05489fd1d6a285c28d847700b6026c4f08eaf109e213438c880b07ae1b6c73a80928153016c50f808709da143402590eb0151026e1b68a1e8133021c02d8f2523ae2b4479c8af68127286c1c88a12810f39c4043809315363b1c5768373031e2822043ce7101262a6c7638fa5010e2bb2049cec706da2bb2043c371148d016e02d80fd010e03fc185836b021d021e02d836d01f9016e76380ff00b60dcc087405b831e016c76380fe80b71ca41b6805a80f71af4362802280cf024c043405b80b63e9407e405f8272007c1b8810a80b703fc1b8810280b33b1c08c404180822acc02c809706d61fec0688a2280b31574020cf6d00820c4452b40419d8601048ae80728083288c15a82f301e2044c09d87151cda01ec06f828306ba05e4569805b0b6646bc064850b0046034c22c84a11cea135c77380cb0716019a01acf271b96116401a81770aa100f67638e5d1e4a27dc7608a14807300e4020803d040a081c00481af035a01647668499071e017c319863713ee0dc44e2405f88b219b40ce8593016e27b202cc5f7093e0a74797846902fa17ea01ec0390a82127c29b847902ea132c0208053007a00240d78ecd13e6017c0d68058808300e42008009008205d42a085370cda127c0d78687040e05f40ca9100808306b4029803d0a0a3e8442787df1c8e01042858547087e470c86e40418a0a0fb47d088471de634ac084884f0fbe0f3442b9068807307f4029803d05a200240d680cd013214147d083ed1a56213c42388530fbe3bcc3a98109070a056c7638093067200e472383cd0dbe393433085470a1639f48344039835a34ac01c809b0a8206bc7268e3b0d0e32441e983e101c604840208467164a378a066c00908c603e410281af1d9a3ae40f285b08133002404c805313e606b416881fd040a03344298753070a0ce44e68ec706b603744fb40cd9e4a02cc4f6839f0931026602989f301f200240d6803d099605d42a0853700b218cc31c819d13de00b44f6405989da27dc35e80e906c2016469780bf2002181a049c0071446008c073850d0096141487589f2800f03d422c80070a363b9a003c0071446116426b853d040e074c049816b035a067c04c40478c6a011c309855713d5011e7638a0f0d3a3abc4238e5906e2271c22c82af1e023e94783850b03461a74757884d10163b1c50786bd06b603bc4e7403d81e600f40238e7101ee033450786130d3a3abc4238e59001211641b889c7055e3e94783850b0b7503de4ed80cd06da283a07ac459230903a626b816b0a9606b400440479ce2047a01ec04701ee00f408f404781d227ac36884630c323bdc7dc827107c6448c07a8047236e3bdc7dc8271001d03a607d81050c3203a423183f3229646941c78009053e118c3368593016e384c50a410581f6049c4fb40fb8e521124004835d01b900f630c803c81e7282c89a8008806f00dc05dc51b09ae11dc36681cf076603cc0f18347001d00de28d80bb09ae11dc36681cf0d561bfc09b8f6102ca00dc22880fa806f146c05d847709ae04dc08686ab1ec21b3437f81cf0766078c00782710b9206b401b819481f706542e4809e81e7116c02240efa266396a06dc5c9001d036619980d90d9e179206cc0cd2229032e22b919481930b84475407d8e82053a002c61b00c604d435c80b31ed64194010806b030e464c03e80bd075200141158f4880fb06f40dd820301dd01ae09a847b08fa0a34013404d86de007a016cf251eae00b2011c023152a01341b68ae2809b013418589fe809b008c1b58a9480473b0c1888ec715c627fc0268023227a2b5c094807d08ca01ec56e81791ede0d82011ca431d8e2b8c31789ff009a04a48ae8ad703260d741b086130a0a01ac50d8755004501368ae804c8117022c50d40a9941214144f840938c32146c0658358810b39c4541809d01e63b1c54780951516275c05480bf0126021452d40bf8d7a213442d8f69058502164eb80a90f6a202c04240a99d8e2a3c28680a7904a0d82049cec7151e03cc1b18063150a20941018f2506c2158c3e1408593ae3b1c54780f3012a2a2c34e86bd010a2a2419c91cf1cb6) (ReplayFast.packedGroup 6 0x3b1c08040138066013c00180a700923b1c009800114ce3fcc1b48a41109a0b9c352804f000614ac560870708de441402640138026013c00184e50095013e1a6809c80270d347638013015a000a009c3691d8e012452080a71d8e01242958ac108de2b4c3608013009b0d5c56740139d8e0124569869d0e0e1554026883b009e299c173833914b2004c33c8ac90b261ee435a85f1201d013e763804905d604d40b4806315910136763804915a61a74383874f0f463ac479282e505ce035c564807514cd01261a8836d0109011e1b186b9040614ac09a8005010201ac206403386a20212015c033005501161a880cd0406000c763811f023500fe04a8eae80731b042f48f57058500de1b5804c8063025438e402981320652013c205003a010a012c4e309ce02ca008c6db08ee023426d8131028a12640458f7e801f0dcc001400789ae3d842a4843f0291000e1a88003004a0164001800713b2009c4f186bd0e52003c4e58011019a3ad423a8a5913ba3ce404281b90b2604cc03240078006009c4f180110052143473880068053016400780031396009c4f180bf10160ffc2c9802910b21d3c7928e5d13ba20fc042402986e23c1c058402780a600461a88059001e000c4e58ff3109a202c00889e3004e473c05a83710049009e00186bd004b3b1c4f3401189ca000c76389e706e2000c76389e70c521b3c02c800f13963fcc4238e59109a1ed4427880d0e32182c00f801113ba16d423a86c304fe00942c983ab0b020b441199180804b1aa402c800f0006272c3528e71201e1bfc4ed82170666312c18489d9023a3df2008c003003e3b1c4f38059001e272c7f9884f101a182c13f80250b2a179c00840258006007c76389e70c52016400789cb1fe6213c406860b0a4e11d2008c27f0c5201647f988471cb2213c40687190eb61a9430586c31e0e16540088edf0afe142c2b2843f04660e9410b80610559003e000918300063db44ec80031eda003c73889da801f0bac0018f6d1d8e279c02989e30d7a01642868e7d017e021409a880b026e2774307814321a2016a003c059008e276a001c007007239c41a6800f0a8614fc012813506c604bc175809322be46e40de80df01ce000c01880bd053603ec08680a0804b43ac2658ec700721394033809701ce00f42c980590172184c1b6834913a9003e01386b900720094007853d00520d8c738834d026a457a012c36305d6089c8dd400f804e0d8c197812f013e15240078207000e00dc01280010005009601283b1086a01c40694037804e1ae4014c0290091009e0038039008a142c01386b50d5619ec340809701be43ac0738003019a15241028207002a00dc018812b093218447bf8195021e04cc04780a5020900de81f81c2802b013c25f81a9076600540074027a1d601142858ec71ce2009c4fb803700a9009e022850b000e3b1c73880590e0e184c1b68a0f13aa14141f686a505ce0da47f889c9109e2134423827f0eb63bcc01b8a0308de441401f8a1902f21b647f78e4f00fe164c1dd807707b6009c12290d5042e159450a4037800e00e436d80d51ec211dc0e78037009e0bd40ca83b9012e06dc3108078808b001c7638e7121d6011405c836d00b2283c4ea86a506d216cc62a89c902f2280c03f80d50a363a6c1dc8076808b016476380b90c2639c434d80451d5e014c42680670f6a0db450780b71cfa0474501851b02d5020e0078548808b011401c400780b200e404885f5000e00f404185051d8e43ac05cc36d13ed020e347867d0936304c62181a7010606c45cd8bb517062c9a05bc0591d8e019c34e91151e46275201ec4e5012e04a2003c03901223b1c02c859306da001c50180b70996139403380970d3a1b0481d803c816f280c347867d00b2125c24d838f221202dc50a83a113ee14147d08c431702211c25391da800f0db401c80910c0219f4763805909ae02e47b080ef000e00f476c859300b20e3c05b8a151e7615b44fb8f73025902e601c8037012d02467388ec706da01ca022c6ab012d00e6763836d00b239c450780390a0a43ac4fb40399ce2283c444888d00b20024628836313aa01141738f871406211c26b8ef31d0202e40c0851b1c8e01647c388530ea621343da86a500120d8c2a580d90a8e07f40d78039040a081c1828dff070a3244048815d05aa0b5c0708e4d0b56451a05cc00909ea363c28581a30a95011623780590e0e275435282e71f0e2134882883314321aec360836900ce27241da8247017201142f24099801a037408c80190ae609a404c408b87123b5202cc05906da0d4408a404b8116012a09dc13d0095024e3228092807300e40254035806a012a023c047009500f601e804a800f001c02541379d82012a03ec07d00950016002804a81cb039402541338706012a029c053009501be037804a8087010c025406d80da012a006c00d009504b68b1804a825304fc02541278382012a090c1330095047e2c7804a8007000c025411982fa012a08bc5a10095044e2bc804a821f14c4025410d890a012a059c0b300950426886804a820f0edc025401d803a012a082ce010095040e8e0804a80f301e402540ff89e2012a07ed0410095015e02b804a81f743b402540f98b12012a07bcb69009503d62e2804a812f191404b40f38e82012a077c65f009503a632c804a81cf))) (q (q (ReplayFast.packedGroup 5 0xd4473880710d8a0db40dc8a9c802b001c73880cd002a1544101801b00e20d4408f80168037001c06680150aa2080c001800f00a2011a00ac3e9000e033407384e700d9003e0038593002a03bc07480071ce2033417e90eb00a604ec8c28013006a008c007801b00e20ce40ef401b800e43ac009813b019a46140298023001e01ec0dc400f801e00ca00cc50500e1005600390eb0026039c066810901e6011c2c982fd0032044484d8015007e132c24c801b07e200a40958523029a0cb201fc0230c260d22014c1110932006c2a483f10256080c103903f0661005600380df019a039c28d84d70db611dc7738f61002a19f40e84019800e43ac1a880cd01ce006428d84d70db6004423b8ee7097e081c0144019800e43ac03480e7019a04240238113003210cc21b85350a4600fc0908064807f001c82980ff029606c475f4019800e039c066810901e60f8c8758069071e004c3098e7107d63fb41c58189035e03d405780bd007e006442784e70fbe152420785230a0a000c1b9807080af030401380b2808f00cc1b98033005f00bc001402b819a152200fc007003e049c0514021800e014a002c127000500061a880011ce20012000c087026a0d8c000809b00ae02cc11580c321ce0c5477f80f904e604a2002c08706c604d4015800101be1ae4023800509c6103475f818701d603b401080e50089017e763805e80833b1c02040719d8e01ca035cec701550196763806480cf3b1c8f440639d8e236a030cec711ad016e7638a9680b33b1c52240559d8e29aa026cec71455012e7638a7680933b1c530403b9d8e29ca005c00b001d009e054839c8013081c01340078012000c1b980011d8e0d44019803b14c23fcc42787df001239c4039804f11ee000c2008505024a2a5c26b851b1d6a11d41278ab30d5602ec51a82391ec2001c1f180db032900ee004836b000500ce1a88032801300ec00580091d8600ca004c52b06160024039802f8076002e76180c6801300ec76180c700160c2c10185230012013430590eb0026141438f884f109a1f7c00084e5009228ac2a4804b087e293c86e8241071e044404f40098c16025c52b80090a960d8c2658a2b06fe0d2435f86c10b26293c7cc8a448017031c185862b05a60da402a809715660024005812304460a640174055818e0da4169862b04060c2c00084e50a4629842a486a5087e0aa2027d0eb00250136761801e80971c1c35282e706d22944522404989ae080c8d8816b0a92025c098845b028d00ce76380330272042a019c0330077080c024818b0a46459c01d814108aa05fa024c20303ed00ce0018ec706d6042a009c0130092) (ReplayFast.packedGroup 4 0x240788e5d108e396430980170a1600341b6837321a23c1c0018ec301610036003800f0a160004002800901e239744238ef3109a202c04a8089001a0f04738807100c2018c0088c550a0a041c28f884b00ce012c00186751b82391419e839503fe0172008c00f000239c40388c5500a9002e00380450aa1002600380430012032c00e4009800e0024037400589ce001c0668007040a1524285801106e600140054011801e43ac7388013008e000400a80f100e2004473e8054802b0814003807c801f001c0078015019e3a9408b80c90bee008c0608029004e00f404140159ce20054009801f003200ca00fc36d008e00541a880131ce214141b8801e8053001c00a8351001e00c429c813321d6004c738802880470304011402980be14140144023800e003c0678ffb01f9007e00f8070802b001c00a8003024e008a01ac007020500c600380308047001c0118031801e037c07b4029801601c2011c00706a20054001804701e60bf400580410062213401186c1000e202c1018e5b099603340624023904a016c1b480588037209c7804017800e1524068854a802b001c00a835101ae00da00ac007002e003c00a4017800e033200ac0e701f5003e027800f0b26011c3528021002a005c28290731cd221340fd8040802f003c02380210b26)) (q (ReplayFast.packedGroup 2 0x15426580f1000a04dc01d860f005a00e4025859301c600d2001c04f001e001c010800900020d44024809506d6000c10188250022142c015400986e600ba002c007004a0024003800500ad002600380050166001c00780130002026c005804701de0024101800306de01ac1b9801b009900260078001000a) (ReplayFast.packedGroup 1 0x11c00780070002008407880050012000c26584d700aa002c00986130072164c07380cd01f5002e007800700020084004800309ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24125 : (runProg 6 (evenMask 217) (s24125,get4 s24125 0) p24125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h64 h78 h86 h91 h96 h103 h106 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24125 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z5027,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1924,(R Z6518 u110 110),Z1924,Z1924⟩,⟨(R u117 Z2750 117),(R Z7732 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z166 68),Z4108,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5523,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2123 121),(R Z6838 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z387,Z4480,Z387,Z387⟩,⟨Z1302,Z5868,Z1302,Z1302⟩,⟨(R Z2346 u110 110),Z7095,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3103⟩,⟨⟨Z619,Z4684,Z619,Z619⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z6220 u110 110),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2635,Z7304,Z2635,Z2635⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z889 u22 22),Z5054,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u103 Z2008 103),(R Z6614 u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7814 u64 64) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4222,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1118 86),Z5572,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6911,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z464 u42 42),Z4506,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1370 91),Z6006,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7160,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u78 Z680 78),Z4713,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1755 106),Z6294,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2673,Z7432,Z2673,Z2673⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),Z5257,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2042,(R Z6672 u64 64),Z2042,Z2042⟩,⟨(R u117 Z2847 117),(R Z7842 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4281,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1162,Z5686,Z1162,Z1162⟩,⟨Z2237,(R Z6970 u64 64),Z2237,Z2237⟩,(R u57 Z3002 57)⟩,⟨⟨(R u91 Z525 91),Z4614,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1422 91),(R Z6062 u30 30),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2498 112),Z7196,(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R u112 Z3307 112)⟩,⟨⟨Z706,Z4732,Z706,Z706⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,⟨Z2703,(R Z7484 u110 110),Z2703,Z2703⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3926,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),Z5339,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2068,Z6719,Z2068,Z2068⟩,Z2904⟩,⟨⟨(R u4 Z346 4),Z4388,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1224 86),Z5814,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2278,(R Z7035 u64 64),Z2278,Z2278⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z564 4),Z4641,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1536 78),Z6146,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,Z7272,Z2576,Z2576⟩,Z3359⟩,⟨⟨(R u31 Z724 31),Z4975,(R u31 Z724 31),(R u31 Z724 31)⟩,⟨(R u68 Z1859 68),Z6442,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R Z7628 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,Z5032,Z811,Z811⟩,⟨Z1942,(R Z6538 u30 30),Z1942,Z1942⟩,⟨(R u53 Z2754 53),(R Z7754 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4117,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z5528,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2164 106),Z6871,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z396 1),Z4489,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1314 u30 30),Z5954,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7114 u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z623 u14 14),Z4690,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1689 65),Z6234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z7386,Z2658,Z2658⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z897 86),Z5205,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z2014 103),(R Z6628 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),Z7821,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4238,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1123 86),Z5579,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z472 78),Z4512,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1387 91),Z6018,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u103 Z2441 103),(R Z7168 u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3211⟩,⟨⟨(R u78 Z686 78),Z4718,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1787 u39 39),(R Z6310 u30 30),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,(R Z7443 u64 64),Z2679,Z2679⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z5291,Z966,Z966⟩,⟨(R Z2053 u39 39),(R Z6686 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2880 u64 64),(R Z7847 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z310,Z4293,Z310,Z310⟩,⟨Z1178,Z5697,Z1178,Z1178⟩,⟨Z2241,(R Z6982 u30 30),Z2241,Z2241⟩,(R u121 Z3026 121)⟩,⟨⟨(R u91 Z535 91),Z4625,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),Z6094,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z7201 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3321⟩,⟨⟨Z710,Z4936,Z710,Z710⟩,⟨(R u4 Z1828 4),Z6382,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R Z7511 u64 64),Z2707,Z2707⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3966,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z5387,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 Z2073 112),Z6742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2908⟩,⟨⟨(R u4 Z353 4),Z4402,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),Z5827,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2282 106),Z7048,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3086⟩,⟨⟨(R u68 Z580 68),Z4646,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z6168 u64 64),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2585,Z7281,Z2585,Z2585⟩,Z3376⟩,⟨⟨Z742,Z4993,Z742,Z742⟩,⟨(R u68 Z1864 68),(R Z6454 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z7666 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5042,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,(R (R Z6554 u30 30) u110 110),Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4190,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1103 86),Z5554,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u106 Z2177 106),(R (R Z6880 u64 64) u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4496,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5970,Z1328,Z1328⟩,⟨Z2417,(R Z7132 u30 30),Z2417,Z2417⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z629 78),Z4695,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1734 u42 42),Z6250,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z7397 u64 64),Z2665,Z2665⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z914,Z5227,Z914,Z914⟩,⟨(R u103 Z2023 103),Z6646,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2833 117),(R (R Z7829 u64 64) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4246,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),Z5583,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4600,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6030,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u103 Z2447 103),(R Z7172 u64 64),(R u103 Z2447 103),(R u103 Z2447 103)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u78 Z695 78),Z4722,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u103 Z1792 103),Z6330,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2692,Z7468,Z2692,Z2692⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),Z5307,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R (R Z6697 u64 64) u110 110),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u103 Z327 103),Z4303,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1182,Z5704,Z1182,Z1182⟩,⟨(R Z2266 u42 42),(R Z7015 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z548 4),Z4630,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u95 95),Z6110,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7235,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3337⟩,⟨⟨Z714,Z4948,Z714,Z714⟩,⟨(R u4 Z1836 4),(R Z6398 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,Z7554,Z2714,Z2714⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4073,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z5405,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2097 57),Z6762,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z367 68),Z4410,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z5837,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2316,Z7070,Z2316,Z2316⟩,Z3095⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z6182,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2607,(R Z7287 u110 110),Z2607,Z2607⟩,Z3384⟩,⟨⟨(R Z752 u95 95),Z4998,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u117 Z1903 117),(R Z6478 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z7683 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,Z5050,Z879,Z879⟩,⟨(R Z1974 u110 110),(R (R Z6568 u30 30) u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2782 117),(R (R Z7767 u30 30) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4206,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1113 86),Z5561,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6900 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z431 65),Z4501,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,Z5986,Z1337,Z1337⟩,⟨(R u112 Z2430 112),(R Z7151 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z634 78),Z4704,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1743 106),Z6274,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2669,Z7411,Z2669,Z2669⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z941 u27 27),Z5232,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z2027 103),(R Z6658 u110 110),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2843 117),(R Z7838 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4258,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u31 Z1146 31),Z5676,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2230,(R Z6942 u110 110),Z2230,Z2230⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z514 u27 27),Z4608,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1407 32),Z6046,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2488 112),Z7186,(R u112 Z2488 112),(R u112 Z2488 112)⟩,(R u112 Z3296 112)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4727,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u103 Z1802 103),Z6342,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2697,(R Z7478 u64 64),Z2697,Z2697⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z5312,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z6706 u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z2898⟩,⟨⟨(R u4 Z339 4),Z4310,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1209 86),Z5794,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2271 106),Z7029,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u86 Z1531 86),Z6126,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3352⟩,⟨⟨(R u31 Z719 31),Z4970,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨(R u68 Z1851 68),Z6422,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,(R Z7587 u64 64),Z2718,Z2718⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4090,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z5414,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6823,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z377 68),Z4418,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5861,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z7088,Z2321,Z2321⟩,Z3099⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R u31 Z1569 31),Z6206,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2611,(R Z7292 u64 64),Z2611,Z2611⟩,Z3412⟩,⟨⟨(R Z756 u95 95),Z5021,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6494 u30 30),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2745 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 (R u78 Z788 78) 112),Z5028,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1935,Z6526,Z1935,Z1935⟩,⟨(R u117 Z2751 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z167 68),Z4112,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5524,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2125 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z389 1),Z4481,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),Z5870,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2347,Z7111,Z2347,Z2347⟩,Z3104⟩,⟨⟨(R Z620 u14 14),Z4685,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1623 32),Z6222,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2639,Z7318,Z2639,Z2639⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z890 u22 22),Z5055,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u103 Z2010 103),Z6618,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7817 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4224,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1119 86),Z5576,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2189,(R Z6913 u110 110),Z2189,Z2189⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4508,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1375 91),Z6010,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u103 Z2436 103) 112),Z7161,(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z681 78),Z4714,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1761,Z6298,Z1761,Z1761⟩,⟨Z2675,(R Z7433 u64 64),Z2675,Z2675⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),Z5282,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2046,(R Z6676 u110 110),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7843 u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z281,Z4284,Z281,Z281⟩,⟨Z1165,Z5693,Z1165,Z1165⟩,⟨Z2238,Z6976,Z2238,Z2238⟩,(R u57 Z3010 57)⟩,⟨⟨Z526,Z4616,Z526,Z526⟩,⟨(R u91 Z1423 91),Z6074,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2499 112),Z7197,(R u112 Z2499 112),(R u112 Z2499 112)⟩,(R Z3312 u96 96)⟩,⟨⟨Z707,Z4923,Z707,Z707⟩,⟨(R u4 Z1822 4),(R Z6362 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R (R Z7485 u64 64) u110 110),Z2704,Z2704⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3942,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),Z5354,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2070 112),(R Z6730 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2905⟩,⟨⟨(R u4 Z347 4),Z4389,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),Z5815,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7036 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z566 4),Z4642,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6154 u110 110),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2581,Z7276,Z2581,Z2581⟩,Z3372⟩,⟨⟨Z732,Z4976,Z732,Z732⟩,⟨(R u68 Z1860 68),(R Z6446 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R (R Z7629 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z5033,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z6542 u30 30),Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z7756 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4118,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z5529,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2166 106),Z6872,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5958,Z1317,Z1317⟩,⟨Z2401,Z7116,Z2401,Z2401⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z626 78),Z4692,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1692 65),Z6238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z7387 u64 64),Z2659,Z2659⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z901 86),Z5207,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u103 Z2016 103),Z6630,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),(R Z7822 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4242,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1124 86),Z5580,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2207,Z6925,Z2207,Z2207⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4589,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6022,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u103 Z2442 103),(R (R Z7169 u64 64) u110 110),(R u103 Z2442 103),(R u103 Z2442 103)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z689 78),Z4719,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1788 u39 39),Z6318,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2683,(R Z7447 u30 30),Z2683,Z2683⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z5298,Z970,Z970⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z6688 u64 64),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R Z2881 u64 64),(R (R Z7850 u64 64) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),Z4296,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1179 u95 95),Z5698,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2242,Z6990,Z2242,Z2242⟩,(R u121 Z3027 121)⟩,⟨⟨(R u91 Z538 91),Z4626,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1446 u96 96),(R Z6098 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z7209,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3325⟩,⟨⟨(R u31 Z711 31),Z4938,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R u4 Z1831 4),(R Z6386 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,(R Z7521 u64 64),Z2709,Z2709⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3970,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),Z5389,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2076 112),Z6746,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2909⟩,⟨⟨(R u68 Z361 68),Z4404,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5831,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2284 106),Z7051,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3087⟩,⟨⟨(R u68 Z581 68),Z4647,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u31 Z1556 31) 32),Z6170,(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨Z2601,(R Z7282 u64 64),Z2601,Z2601⟩,Z3378⟩,⟨⟨Z744,Z4994,Z744,Z744⟩,⟨Z1871,Z6466,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z7672 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5043,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,(R (R Z6556 u30 30) u110 110),Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R (R Z7763 u30 30) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z175,Z4198,Z175,Z175⟩,⟨(R u86 Z1105 86),Z5555,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u106 Z2178 106),Z6881,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4497,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5974,Z1331,Z1331⟩,⟨Z2420,(R Z7135 u30 30),Z2420,Z2420⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z631 78),Z4696,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1735,Z6262,Z1735,Z1735⟩,⟨Z2666,Z7399,Z2666,Z2666⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5229,Z917,Z917⟩,⟨(R u103 Z2024 103),(R Z6650 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2834 117),Z7830,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4248,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1128 86),Z5585,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2222,Z6935,Z2222,Z2222⟩,(R u121 Z2979 121)⟩,⟨⟨(R u106 Z482 106),Z4602,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u112 Z2485 112),Z7177,(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z3260 u95 95)⟩,⟨⟨(R u78 Z699 78),Z4724,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u103 Z1796 103),(R Z6334 u110 110),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2693,Z7472,Z2693,Z2693⟩,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z5308,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2059 103),(R (R Z6698 u64 64) u110 110),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z2885 u64 64)⟩,⟨⟨Z328,Z4304,Z328,Z328⟩,⟨(R u32 Z1191 32),Z5706,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2267 u48 48),(R Z7021 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u95 95),Z6114,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3339⟩,⟨⟨(R u31 Z715 31),Z4949,(R u31 Z715 31),(R u31 Z715 31)⟩,⟨(R u4 Z1837 4),(R Z6400 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z7555,Z2715,Z2715⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4076,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2099 57),Z6787,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z371 68),Z4413,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5854,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2318,Z7076,Z2318,Z2318⟩,Z3096⟩,⟨⟨(R u68 Z589 68),Z4676,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1563 31) 32),Z6186,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨Z2608,(R Z7288 u110 110),Z2608,Z2608⟩,Z3385⟩,⟨⟨Z753,Z4999,Z753,Z753⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R (R Z7684 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),Z5051,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1975 u110 110),Z6602,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7768 u30 30) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4208,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1114 86),Z5562,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6905,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z2946⟩,⟨⟨Z436,Z4502,Z436,Z436⟩,⟨Z1338,(R Z5990 u30 30),Z1338,Z1338⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7152,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u78 Z635 78),Z4705,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1746 106),(R Z6280 u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2670,Z7416,Z2670,Z2670⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z942 u27 27),Z5233,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z2028 103),Z6666,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7839 u64 64) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4265,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1156,Z5677,Z1156,Z1156⟩,⟨Z2233,Z6944,Z2233,Z2233⟩,Z2999⟩,⟨⟨Z515,Z4610,Z515,Z515⟩,⟨Z1409,Z6050,Z1409,Z1409⟩,⟨(R u112 Z2489 112),Z7190,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R u112 Z3298 112)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4728,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u103 Z1803 103),(R Z6346 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2698,Z7481,Z2698,Z2698⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z5328,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6710 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,Z2900⟩,⟨⟨(R u4 Z340 4),Z4311,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1211 86),Z5795,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2272 106),(R Z7030 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z560 4),Z4637,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1532 78),(R Z6130 u30 30),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7251 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3353⟩,⟨⟨(R u31 Z721 31),Z4971,(R u31 Z721 31),(R u31 Z721 31)⟩,⟨(R u68 Z1853 68),Z6426,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4092,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z5415,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6824,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z378 68),Z4420,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5862,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u110 110),Z7089,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3100⟩,⟨⟨Z612,Z4680,Z612,Z612⟩,⟨(R u31 Z1573 31),Z6210,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨Z2613,Z7296,Z2613,Z2613⟩,Z3413⟩,⟨⟨(R Z757 u95 95),Z5023,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6506,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7711 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 (R u78 Z797 78) 112),Z5030,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1937,(R Z6530 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2752 117),(R Z7752 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z168 68),Z4113,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5526,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2126 121),(R Z6862 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z392 1),Z4482,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),Z5871,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2356,Z7112,Z2356,Z2356⟩,Z3105⟩,⟨⟨(R Z621 u14 14),Z4686,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6226,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2646,(R Z7342 u64 64),Z2646,Z2646⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z891 86),Z5056,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u103 Z2012 103),Z6622,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7818,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4230,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1121 86),Z5577,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2194,Z6915,Z2194,Z2194⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4509,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1377 91),(R Z6014 u110 110),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 Z2437 112),(R Z7162 u64 64),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3206⟩,⟨⟨(R u78 Z683 78),Z4716,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨Z2677,(R Z7434 u30 30),Z2677,Z2677⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),Z5284,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6678,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2859,(R Z7844 u110 110),Z2859,Z2859⟩⟩,⟨⟨Z302,Z4289,Z302,Z302⟩,⟨(R Z1176 u95 95),Z5694,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2239,Z6979,Z2239,Z2239⟩,(R u57 Z3011 57)⟩,⟨⟨(R u91 Z529 91),Z4618,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1424 91),Z6078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2500 112),(R Z7198 u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3317⟩,⟨⟨(R u31 Z708 31),Z4925,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨(R u4 Z1825 4),Z6374,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,(R Z7487 u64 64),Z2705,Z2705⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3958,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),Z5360,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 Z2071 112),Z6736,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2906⟩,⟨⟨(R u4 Z351 4),Z4390,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5816,Z1235,Z1235⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7041,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z574 68),Z4644,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1545 78),Z6162,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,(R Z7277 u64 64),Z2582,Z2582⟩,Z3373⟩,⟨⟨Z736,Z4977,Z736,Z736⟩,⟨(R u68 Z1862 68),(R Z6448 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z7642 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5034,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1947,(R Z6546 u30 30),Z1947,Z1947⟩,⟨(R u53 Z2756 53),(R Z7757 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4119,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z5530,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2171 106),(R Z6873 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z415 65),Z4493,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z5962,Z1325,Z1325⟩,⟨Z2413,(R Z7117 u64 64),Z2413,Z2413⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z627 78),Z4693,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1700 65),Z6242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z7390,Z2660,Z2660⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),Z5223,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u103 Z2018 103),Z6634,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z7825,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4243,Z225,Z225⟩,⟨(R u86 Z1125 86),Z5581,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2212,Z6926,Z2212,Z2212⟩,(R u121 Z2976 121)⟩,⟨⟨(R u106 Z476 106),Z4592,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6026 u64 64),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u103 Z2444 103),Z7170,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3243⟩,⟨⟨(R u78 Z690 78),Z4720,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1789,Z6322,Z1789,Z1789⟩,⟨Z2684,(R Z7451 u30 30),Z2684,Z2684⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z5302,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6690 u110 110),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2882,(R (R Z7851 u64 64) u110 110),Z2882,Z2882⟩⟩,⟨⟨Z321,Z4300,Z321,Z321⟩,⟨(R Z1180 u95 95),Z5699,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2252,(R Z6991 u64 64),Z2252,Z2252⟩,(R u121 Z3028 121)⟩,⟨⟨Z541,Z4628,Z541,Z541⟩,⟨Z1447,(R Z6100 u64 64),Z1447,Z1447⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7226 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3327⟩,⟨⟨Z712,Z4940,Z712,Z712⟩,⟨(R u4 Z1833 4),Z6390,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,(R (R Z7530 u30 30) u64 64),Z2710,Z2710⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4056,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),Z5394,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,Z6752,Z2083,Z2083⟩,Z2910⟩,⟨⟨(R u68 Z365 68),Z4405,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5834,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,Z3088⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z6174,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2602,Z7285,Z2602,Z2602⟩,Z3380⟩,⟨⟨Z746,Z4996,Z746,Z746⟩,⟨(R u53 Z1879 53),Z6470,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z7677 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5046,Z859,Z859⟩,⟨(R Z1971 u110 110),(R Z6562 u30 30),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2780 117),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4199,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1108 86),Z5556,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2182 106),(R Z6882 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),Z4498,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,Z5978,Z1335,Z1335⟩,⟨(R (R Z2425 u39 39) u48 48),(R (R Z7136 u30 30) u64 64),(R (R Z2425 u39 39) u48 48),(R (R Z2425 u39 39) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z632 78),Z4700,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1736 u42 42),Z6266,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z7405,Z2667,Z2667⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),Z5230,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z2025 103),(R Z6652 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7832 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4250,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1129,Z5586,Z1129,Z1129⟩,⟨Z2224,Z6939,Z2224,Z2224⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4604,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1405 32),Z6038,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2486 112),Z7181,(R u112 Z2486 112),(R u112 Z2486 112)⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4725,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u103 Z1797 103),(R Z6336 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2694,Z7474,Z2694,Z2694⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z5309,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R (R Z6700 u64 64) u110 110),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,Z2892⟩,⟨⟨Z334,Z4308,Z334,Z334⟩,⟨(R u32 Z1200 32),Z5707,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7025,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z554 4),Z4633,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,Z6118,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7238 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3341⟩,⟨⟨Z716,Z4951,Z716,Z716⟩,⟨(R u4 Z1838 4),Z6402,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,(R Z7556 u64 64),Z2716,Z2716⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4086,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,Z5409,Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z6791,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z372 68),Z4416,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5856,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2319,Z7080,Z2319,Z2319⟩,Z3097⟩,⟨⟨(R u68 Z590 68),Z4677,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u31 Z1567 31),Z6190,(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2609,(R (R Z7289 u64 64) u110 110),Z2609,Z2609⟩,Z3386⟩,⟨⟨(R Z754 u95 95),Z5000,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u117 Z1907 117),(R Z6490 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z7686 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z5052,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1976 u110 110),Z6606,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2784 117),Z7806,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4218,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1115 86),Z5563,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u106 Z2186 106),Z6906,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z2947 57)⟩,⟨⟨Z440,Z4504,Z440,Z440⟩,⟨Z1339,Z5998,Z1339,Z1339⟩,⟨(R u112 Z2433 112),Z7153,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z651,Z4706,Z651,Z651⟩,⟨(R u106 Z1749 106),Z6282,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,Z7421,Z2671,Z2671⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z945 91),Z5234,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u103 Z2029 103),Z6668,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2845 117),Z7840,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4268,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1158,Z5678,Z1158,Z1158⟩,⟨Z2235,(R Z6945 u64 64),Z2235,Z2235⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z517 u27 27),Z4612,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1412 32),Z6054,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2490 112),Z7191,(R u112 Z2490 112),(R u112 Z2490 112)⟩,(R u112 Z3302 112)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4729,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u103 Z1808 103),(R Z6348 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2700,(R Z7482 u64 64),Z2700,Z2700⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3884,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z5335,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2066 103),(R Z6712 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2902⟩,⟨⟨(R u4 Z341 4),Z4312,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1212 86),Z5804,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u112 Z2273 112),(R Z7031 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3052⟩,⟨⟨(R u4 Z561 4),Z4638,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6138,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7255 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3355⟩,⟨⟨(R u31 Z722 31),Z4973,(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u68 Z1854 68),Z6430,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7621,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4101,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1044 u22 22),Z5416,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6827,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z379 68),Z4477,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5865,Z1288,Z1288⟩,⟨(R Z2344 u110 110),Z7090,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3101⟩,⟨⟨Z614,Z4681,Z614,Z614⟩,⟨(R u32 (R u31 Z1611 31) 32),Z6214,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z3415⟩,⟨⟨Z758,Z5025,Z758,Z758⟩,⟨(R u117 Z1914 117),Z6510,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R Z7717 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z5031,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1939,(R Z6532 u64 64),Z1939,Z1939⟩,⟨Z2753,(R (R Z7753 u30 30) u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z169 68),Z4116,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z5527,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),Z6869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z395 1),Z4484,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1313 u30 30),Z5872,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7113,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z622 u14 14),Z4688,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u1 Z1663 1),(R Z6232 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R (R Z7361 u30 30) u64 64),Z2649,Z2649⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z895 86),Z5194,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z2013 103),(R Z6626 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2807 53),Z7820,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4233,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1122 86),Z5578,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2196,(R Z6916 u64 64),Z2196,Z2196⟩,(R u57 Z2955 57)⟩,⟨⟨(R u106 Z470 106),Z4510,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1381 91),(R Z6016 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u103 Z2438 103),Z7165,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z684 78),Z4717,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1779,Z6306,Z1779,Z1779⟩,⟨Z2678,Z7442,Z2678,Z2678⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u91 Z961 91),Z5288,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6682,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2878,(R (R Z7845 u64 64) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R Z303 u39 39),Z4291,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R Z1177 u95 95),Z5695,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2240,(R Z6981 u64 64),Z2240,Z2240⟩,(R u57 Z3013 57)⟩,⟨⟨(R u91 Z531 91),Z4620,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1429 91),Z6082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7200,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3319⟩,⟨⟨Z709,Z4929,Z709,Z709⟩,⟨(R u4 Z1827 4),Z6378,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,(R Z7488 u64 64),Z2706,Z2706⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3962,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z5362,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2072,(R Z6738 u30 30),Z2072,Z2072⟩,Z2907⟩,⟨⟨(R u4 Z352 4),Z4392,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5823,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7047,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z577 68),Z4645,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6166 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2583,Z7278,Z2583,Z2583⟩,Z3375⟩,⟨⟨Z738,Z4978,Z738,Z738⟩,⟨(R u68 Z1863 68),Z6450,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5035,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z6550 u30 30),Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4120,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z5531,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2176 106),Z6876,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z5966,Z1326,Z1326⟩,⟨Z2414,(R Z7131 u30 30),Z2414,Z2414⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z628 78),Z4694,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1712,Z6246,Z1712,Z1712⟩,⟨Z2661,(R (R Z7394 u64 64) u110 110),Z2661,Z2661⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z908 86),Z5226,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u103 Z2021 103),Z6642,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),(R Z7827 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z4245,Z228,Z228⟩,⟨(R u86 Z1126 86),Z5582,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2219,(R Z6931 u64 64),Z2219,Z2219⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z478 78),Z4598,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1391 91),(R Z6028 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u103 Z2445 103),(R Z7171 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3258⟩,⟨⟨(R u78 Z692 78),Z4721,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1790 u39 39),Z6326,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2691,(R (R Z7452 u30 30) u64 64),Z2691,Z2691⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z5306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2056 u48 48),(R Z6694 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u103 Z323 103),Z4301,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1181 u95 95),Z5701,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7000 u30 30) u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z546,Z4629,Z546,Z546⟩,⟨(R Z1472 u30 30),Z6106,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2505 112),Z7233,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3331⟩,⟨⟨(R u31 Z713 31),Z4944,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R u4 Z1834 4),Z6394,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,Z7552,Z2713,Z2713⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4068,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z5396,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2911⟩,⟨⟨(R u68 Z366 68),Z4409,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z5836,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,Z7066,Z2299,Z2299⟩,Z3093⟩,⟨⟨(R u68 Z586 68),Z4673,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u31 Z1561 31) 32),Z6178,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨Z2605,(R Z7286 u64 64),Z2605,Z2605⟩,Z3382⟩,⟨⟨Z749,Z4997,Z749,Z749⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6474,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2740 117),(R Z7681 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5047,Z864,Z864⟩,⟨(R Z1972 u110 110),(R (R Z6566 u30 30) u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2781 117),(R Z7766 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4200,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1110 86),Z5558,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6883 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z430 65),Z4500,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,Z5982,Z1336,Z1336⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7145,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3158⟩,⟨⟨(R u78 Z633 78),Z4701,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1740 106),Z6270,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2668,Z7409,Z2668,Z2668⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,Z5231,Z940,Z940⟩,⟨(R u103 Z2026 103),Z6654,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2836 117),Z7835,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4252,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1135,Z5675,Z1135,Z1135⟩,⟨Z2228,Z6940,Z2228,Z2228⟩,(R u121 Z2981 121)⟩,⟨⟨Z493,Z4606,Z493,Z493⟩,⟨(R u32 Z1406 32),Z6042,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2487 112),Z7182,(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R u112 Z3293 112)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4726,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1799,Z6338,Z1799,Z1799⟩,⟨Z2696,Z7477,Z2696,Z2696⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z5311,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2062 103),Z6702,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2894⟩,⟨⟨(R u4 Z335 4),Z4309,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z5793,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z7026 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u95 95),Z6122,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7246,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3351⟩,⟨⟨Z718,Z4967,Z718,Z718⟩,⟨(R u68 Z1848 68),Z6418,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R Z7577 u64 64),Z2717,Z2717⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4088,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z5411,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6804,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z373 68),Z4417,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5859,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2320,Z7083,Z2320,Z2320⟩,Z3098⟩,⟨⟨(R u68 Z592 68),Z4678,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u31 Z1568 31),Z6202,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2610,(R Z7291 u64 64),Z2610,Z2610⟩,Z3390⟩,⟨⟨(R Z755 u95 95),Z5001,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6492 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2744 117),(R Z7687 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,Z5053,Z888,Z888⟩,⟨(R u103 Z2007 103),Z6610,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2785 117),(R Z7807 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4220,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1116 86),Z5565,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6910,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4505,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1340,Z6002,Z1340,Z1340⟩,⟨(R u112 Z2434 112),Z7158,(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u78 Z679 78),Z4708,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u106 Z1752 106),Z6286,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2672,Z7428,Z2672,Z2672⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z948 91),Z5249,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2030,(R Z6670 u64 64),Z2030,Z2030⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7841 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4280,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1161,Z5679,Z1161,Z1161⟩,⟨Z2236,(R Z6958 u64 64),Z2236,Z2236⟩,(R u57 Z3001 57)⟩,⟨⟨Z523,Z4613,Z523,Z523⟩,⟨(R Z1418 u27 27),Z6058,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2497 112),Z7195,(R u112 Z2497 112),(R u112 Z2497 112)⟩,(R u112 Z3304 112)⟩,⟨⟨Z705,Z4730,Z705,Z705⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨Z2701,(R Z7483 u110 110),Z2701,Z2701⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3910,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z5337,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u112 Z2067 112),Z6716,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2903⟩,⟨⟨(R u4 Z345 4),Z4376,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1221 86),Z5813,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u112 Z2274 112),(R (R Z7033 u64 64) u110 110),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3072⟩,⟨⟨(R u4 Z563 4),Z4640,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1535 86),Z6142,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2560,(R (R Z7256 u30 30) u64 64),Z2560,Z2560⟩,Z3357⟩,⟨⟨Z723,Z4974,Z723,Z723⟩,⟨(R u68 Z1857 68),Z6438,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7625,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4104,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5417,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u121 Z2121 121),(R Z6828 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z384,Z4478,Z384,Z384⟩,⟨Z1290,Z5867,Z1290,Z1290⟩,⟨(R Z2345 u110 110),Z7093,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3102⟩,⟨⟨Z615,Z4683,Z615,Z615⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z6218 u110 110),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2634,Z7301,Z2634,Z2634⟩,Z3417⟩,⟨⟨(R u32 Z766 32),Z5026,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u117 Z1917 117),Z6514,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24125 ok24125)
