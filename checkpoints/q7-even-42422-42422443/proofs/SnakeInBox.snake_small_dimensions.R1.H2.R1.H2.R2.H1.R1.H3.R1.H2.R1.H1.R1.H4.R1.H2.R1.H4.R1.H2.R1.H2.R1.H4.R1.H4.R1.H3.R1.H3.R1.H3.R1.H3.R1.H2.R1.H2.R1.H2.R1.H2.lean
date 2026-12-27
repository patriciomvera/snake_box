import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s36246 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3227975) (lf 8560262115688654241824) (lf 548869)) (node (lf 127005875314855) (lf 8264961094718503436332) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1008908579166224442) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8191029986742780477454) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8191327247407931654200) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 98964099989550) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206673) (lf 1035953265466703956) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 6051252713483388846100) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 837768492375031860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 972859989528608790) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 6493947550754970746902) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020239933460) (lf 1008923973335646294) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 140200551866551) (lf 9371864823832450269238) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 8191093036038052151308) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 7969786158045244817434) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 972867685371576356) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 7896125292435443646508) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 1035940071327039564) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461640) (lf 7010483402019495477262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79174434898054) (lf 3539327) (lf 1044949469739221052) (lf 79174434898054)) (node (lf 16174686377) (lf 1026922976333217838) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 7674584206371291693076) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5972893717) (lf 100064484294710) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 963869282075836468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 7010402336126691033100) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121131097) (lf 7674566193072293806102) (lf 8121131097) (lf 8121131097))) (node (node (lf 6375563287) (lf 123153356161029) (lf 6375563287) (lf 6375563287)) (node (lf 13624729795) (lf 981884782378696758) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 8560117989505461846028) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522847) (lf 1044919782925107226) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1630343) (lf 3490139) (lf 828759092486406192) (lf 1630343)) (node (lf 3959775267) (lf 8265105209906579554348) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898132676) (lf 8412724216084984234060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941731) (lf 855761998687207438) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 1026915282100977708) (lf 8560289157077627813956) (lf 10805715085)) (node (lf 1482805) (lf 131948912214062) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 9371981937213971415130) (lf 65427317923927) (lf 65427317923927)) (node (lf 974931) (lf 7231952420594004721684) (lf 974931) (lf 974931))) (node (node (lf 745499) (lf 1035930175722176519) (lf 745499) (lf 745499)) (node (lf 34638710399027) (lf 8855419039062914973748) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241869901) (lf 8191020978444014092300) (lf 6241869901) (lf 6241869901)) (node (lf 8523735135) (lf 8560081966206000955414) (lf 8523735135) (lf 8523735135))) (node (node (lf 123156108083344) (lf 131950321795184) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027664485213765386246) (lf 918836584202731578) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876195) (lf 8191237151226128269324) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 8560289133987883630618) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646737) (lf 3539303) (lf 8191291214212866113584) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 8855464070661142249516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978771065159878) (lf 1026938369496236116) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315497005) (lf 6789077440436839301140) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 123154362794030) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 126451891093550) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1080989262948466788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 8191210134026410508308) (lf 1728691) (lf 1728691))) (node (node (lf 4093861909) (lf 117656804573268) (lf 4093861909) (lf 4093861909)) (node (lf 4094074925) (lf 7527109351664846848054) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 8191048000041778364428) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 6493974574551758274586) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044227608580) (lf 1144008871808188460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286981) (lf 1144016568389894202) (lf 5973286981) (lf 5973286981)) (node (lf 9003056068993060733092) (lf 7010429358823966933006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309881) (lf 882793492458733600) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 8560036937906308562980) (lf 1204357)) (node (lf 8486322021408760414342) (lf 9371765739143089799212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679563) (lf 1026922977675739194) (lf 1679563) (lf 1679563)) (node (lf 66528037642343) (lf 6789095451536813932558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167521805) (lf 3449251) (lf 891817184522125372) (lf 5167521805)) (node (lf 91277957943849737030778894) (lf 100061195714606) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1080990361923141716) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 7010483405318030360596) (lf 1974511) (lf 1974511))) (node (node (lf 118209782145171) (lf 981883680853491719) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 8486340042399976734772) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905540248) (lf 124806381404208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 7231817313704694988822) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 117656804851798) (lf 2214813719) (lf 2214813719)) (node (lf 12819243169) (lf 1080963973643927606) (lf 12819243169) (lf 12819243169)) (node (lf 6510338129) (lf 792710504258076684) (lf 6510338129) (lf 6510338129)) (node (lf 3162391) (lf 828746997858500634) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3473751) (lf 8560172045895129923620) (lf 565253)) (node (lf 12416524455) (lf 8486421102795223040044) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 8043744298613848326220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 8117288046444081840142) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 1044957166320730172) (lf 3288473615)) (node (lf 3691421747) (lf 112155823800366) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 9371972927815693402198) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 6789149498030877360148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 1035927978913873974) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119913) (lf 1035926877187506228) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 8190993956846249820172) (lf 122610245066907) (lf 122610245066907)) (node (lf 66527500640313) (lf 8560009908611962896406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228046863) (lf 1144037459580928096) (lf 4228046863) (lf 4228046863)) (node (lf 46734412161093) (lf 8855446061760190873654) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 972854491232043020) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 8560145018799807512602) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3440993) (lf 891809487940714544) (lf 598057)) (node (lf 11611234443) (lf 9371909854331165917228) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 999877188910546958) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 94567060668460) (lf 8560262142076933308496) (lf 14027071633)) (node (lf 33538930286629) (lf 117655797940270) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 8486529217773582450784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 8560117993903508357140) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 1144016568994218042) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 8486511179185817124916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 675616913946230796) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 7969849206241004863510) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 139646903238776) (lf 11476967587) (lf 11476967587)) (node (lf 14430052551) (lf 8412634134196832010298) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 8560226075896518934540) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8191093047033168429088) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 855785088431390776) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1035922480349102124) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065127054) (lf 1144031961552699476) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177901) (lf 8117243013746342936596) (lf 16175177901) (lf 16175177901))) (node (node (lf 3556974613) (lf 131950321729582) (lf 3556974613) (lf 3556974613)) (node (lf 1098979476296319124) (lf 6863008549512073887796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 9372026979807314968678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131093) (lf 8191237155624174780436) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624091) (lf 123154362794068) (lf 6241624091) (lf 6241624091)) (node (lf 4228341815) (lf 8412553067204515938358) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 720652910220017676) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7231844337501482516506) (lf 3482023) (lf 3482023))) (node (node (lf 8412526037914533249156) (lf 810742496564248620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 8855401027962940342330) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 8191020979543525720078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 999887084515196960) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 8117360116132747804708) (lf 1335431)) (node (lf 2751782949) (lf 8043618180232095678508) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 9371981919621785370682) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 7674539167076483022862) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3219847) (lf 999903577189630012) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1080963973643681838) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1144046255204073556) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 8117288049742616723476) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 1080962875541815348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 918833285667848244) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866572952) (lf 118753900298300) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783959) (lf 8191048005539336503318) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214780943) (lf 1080983766262743130) (lf 2214780943) (lf 2214780943)) (node (lf 12752126112) (lf 8265105215404137693238) (lf 12752126112) (lf 12752126112)) (node (lf 6510321745) (lf 8117360102938608271372) (lf 6510321745) (lf 6510321745)) (node (lf 3326231) (lf 8191183115727181119514) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3211609) (lf 7969822193439333613606) (lf 1613957)) (node (lf 15637749925) (lf 963864884029325356) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 963882478497087564) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007727) (lf 8191093037137563779086) (lf 1007727) (lf 1007727))) (node (node (lf 5435957261) (lf 918828890909671468) (lf 8191327250706466537534) (lf 5435957261)) (node (lf 12550840499) (lf 1026932871938015278) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 8412724223781565628506) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587536) (lf 6789194534027151147028) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805780629) (lf 100064618807350) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 8043744285419708792884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007675) (lf 6789149499130388987926) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613844508694) (lf 1080989263955099748) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 97926681115941660810297348) (lf 1026920778652483638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7231979437793722482700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 8117504225823265783834) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3424613) (lf 999895880608219184) (lf 1384583)) (node (lf 1417261) (lf 981879284820557868) (lf 1417261) (lf 1417261)) (node (lf 16040730823) (lf 9371972922318135263308) (lf 16040730823) (lf 16040730823)) (node (lf 1663147) (lf 8560226076996030562318) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 100064618266670) (lf 8560280160873489334360) (lf 10134659219)) (node (lf 64324987297813) (lf 1144034160575987758) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653084887) (lf 8855473106447699329120) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 972858889278554132) (lf 2007267) (lf 2007267))) (node (node (lf 119859250946186) (lf 981896877879017548) (lf 119859250946186) (lf 119859250946186)) (node (lf 104466155454634) (lf 8855464075059188760628) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305037) (lf 8117243009348296425484) (lf 15101305037) (lf 15101305037)) (node (lf 140203706269886) (lf 8117459187627968741398) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1351717) (lf 918828887084220460) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 9371864826031473524794) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280612) (lf 8191345237617185357836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 8560036935707285307424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 999900278654730296) (lf 10403029131)) (node (lf 792728653582860428) (lf 1144008871808794668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632368042000) (lf 1080983764853276756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941709) (lf 6789095454835348815892) (lf 1941709) (lf 1941709))) (node (node (lf 99516071190675) (lf 139647037456430) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8043600170231632674868) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1022398488668962828) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 8560226080294565445652) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093911053) (lf 131950455947348) (lf 4093911053) (lf 4093911053)) (node (lf 8523341883) (lf 9371783759039157452854) (lf 8523341883) (lf 8523341883)) (node (lf 15101321431) (lf 7969714092754625363980) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 8191075029336124031002) (lf 3178761) (lf 3178761))) (node (node (lf 56628003282983) (lf 8855247897879028072492) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 8412697184591615311930) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 6493929531958414721038) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 8191237162221244547104) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 7010591500505180471332) (lf 1597579)) (node (lf 3288670245) (lf 8855274919476792344620) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 963882476215369804) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404873) (lf 6125039686479826386958) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3408255) (lf 999906875724562492) (lf 918828891447050372)) (node (lf 132503030833321) (lf 102260219002926) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 8855419057754612645974) (lf 6107586627) (lf 6107586627)) (node (lf 7584161873) (lf 6789140490831622602772) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 8412634130898297126964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1044959922616074328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 720658407778156566) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612431) (lf 1144034161046044762) (lf 6375612431) (lf 6375612431)) (node (lf 5570617411) (lf 8265123229802647207990) (lf 5570617411) (lf 5570617411)) (node (lf 6510288929) (lf 7010591487311040937996) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 936833390257602586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3359067) (lf 7969849215037097885734) (lf 581639)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8486484170782192386124) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 981879285827190828) (lf 8560226106682844512324) (lf 9731956877)) (node (lf 12282388643) (lf 117653516222510) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 9371954915616207143002) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085497268139327664) (lf 8117360107336654782484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563942553) (lf 981886982408585274) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 9371909858729212428340) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 7231790286609372577804) (lf 53332555817037) (lf 53332555817037)) (node (lf 1999068) (lf 8560036930209727168534) (lf 1999068) (lf 1999068))) (node (node (lf 270353) (lf 1080990363332509798) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 9371981917422762115126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 8191210129628363997196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408175) (lf 8191327230915257237530) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3359079) (lf 7674728336952530599984) (lf 1384581)) (node (lf 33538393350157) (lf 8855446056262632734764) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966939847) (lf 9372026965513663807564) (lf 14966939847) (lf 14966939847)) (node (lf 7584194637) (lf 8560289127390813863950) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 9060384814) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 1144037459110920238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 7231979442191768993812) (lf 2023635) (lf 2023635))) (node (node (lf 2214813709) (lf 112159112495180) (lf 2214813709) (lf 2214813709)) (node (lf 855786745484361882) (lf 9371981916323250487348) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 693631312455745548) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523751521) (lf 8191327228716233981974) (lf 8523751521) (lf 8523751521))) (node (node (lf 55528894308389) (lf 1008900880973807660) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1026922976333430842) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 5682263785514463297550) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473719) (lf 8191147090228696973344) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11476787339) (lf 3424627) (lf 8560145035292481929272) (lf 11476787339)) (node (lf 1062946280693858444) (lf 981883680853491758) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 1035951066443415636) (lf 16174948557) (lf 16174948557)) (node (lf 7584211047) (lf 7969687075554907602964) (lf 7584211047) (lf 7584211047))) (node (node (lf 98966046916740) (lf 837768495797583924) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424767508519) (lf 8855256909476329340980) (lf 65424767508519) (lf 65424767508519)) (node (lf 103971162662587912732344344) (lf 81370504724500) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 8191345242015231868948) (lf 2023543) (lf 2023543))) (node (node (lf 6241296397) (lf 139646433132551) (lf 6241296397) (lf 6241296397)) (node (lf 8523341871) (lf 8265060179407863906358) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 6789140486433576091660) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 6789149501329412243482) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 7527091331768779194412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 9371927876426256826426) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 7305586271203111387150) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260741) (lf 8191291205416773091360) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548899) (lf 3260743) (lf 8191345248612301635616) (lf 548899)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996995) (lf 9371954898024021098554) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 8559964868217642598414) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3375481) (lf 8560262128882793775160) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1144013269854748718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 1080989262411497556) (lf 16174948497) (lf 16174948497)) (node (lf 8523735087) (lf 6493974571253223391252) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 963869285364187188) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 828747000475746330) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 6789095455934860443670) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164998020239933452) (lf 1026938371710943318) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 139650796044470) (lf 963870381587464246) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510338141) (lf 747674507984289804) (lf 6510338141) (lf 6510338141)) (node (lf 3195157) (lf 8117360110635189665818) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3359063) (lf 999889283538452516) (lf 106501)) (node (lf 7046897705) (lf 8043699245025388494892) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 1080976068271833164) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461608) (lf 7231844330904412749838) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187857) (lf 3342721) (lf 990910671452045372) (lf 1187857)) (node (lf 16174686353) (lf 1080966172666970158) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 1008923972329013334) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 7969732111551181389844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825475609) (lf 1008906381149601846) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 981883680853753908) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 7674485122781442850828) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121032793) (lf 7969714098252183502870) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228079631) (lf 123154228772960) (lf 4228079631) (lf 4228079631)) (node (lf 8338874188302428700867) (lf 9371927874227233570870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 855760899175579660) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 7969849208440028119066) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3539291) (lf 7010591507102250238000) (lf 204817)) (node (lf 3959775243) (lf 8412679162496524402732) (lf 3959775243) (lf 3959775243)) (node (lf 8117504253868195217548) (lf 8486511192379956658252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 936826793187835918) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 8117540278809540624454) (lf 11879456909)) (node (lf 31339638579221) (lf 8053751854) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232775720983) (lf 1080983765390327898) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 7674674278363839266836) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 1080966174076698682) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 981883682867068980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767885) (lf 8559955859918876213260) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523604031) (lf 828744798835245078) (lf 8523604031) (lf 8523604031))) (node (node (lf 2617548835) (lf 131950456012912) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 7896125300132025040954) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892579) (lf 8560172032700990390284) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 6125057710773940551712) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384601) (lf 3309929) (lf 8560262124484747264048) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1026915281094344748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 999913480043151502) (lf 1035945568885194836) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175177957) (lf 7010438369321756573716) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 125353251864622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 131949449314350) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 9372026978707803340900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019663920054450) (lf 8560145015501272629268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6241345557) (lf 119855693643860) (lf 6241345557) (lf 6241345557)) (node (lf 1423171021246464044) (lf 837769591886659638) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825364451415) (lf 8559982881516640485388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326211) (lf 6789122479731647971354) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 8043744288718243676218) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 7674512145478718750734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 936836688792485920) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 6789194542823244169252) (lf 1335429)) (node (lf 1035927981128999046) (lf 7527109346167288709164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980291) (lf 9371972912422530613306) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 693632411967373326) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167751181) (lf 3473785) (lf 936853181466918972) (lf 5167751181)) (node (lf 1450033) (lf 981884780365135918) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 126451891093588) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 7231844334202947633172) (lf 17114718439) (lf 17114718439))) (node (node (lf 819738705199775878) (lf 981883683873701940) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 8855274923874838855732) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687640) (lf 990888681689284656) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986798647) (lf 7674539171474529533974) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 1144031962157006934) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 100063611879478) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 7231916387398939181068) (lf 6510338081) (lf 6510338081)) (node (lf 3211543) (lf 7010591495007622332442) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3490135) (lf 8191327236412815376420) (lf 1155205)) (node (lf 15637749927) (lf 8855355984270085161004) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 810742499986800684) (lf 7969876249829001691198) (lf 5435957263)) (node (lf 3959857203) (lf 963882476215304238) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 1080981566367072342) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057856689) (lf 747678906030800916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805780631) (lf 1080963973643681797) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119897) (lf 1080962874132299828) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371)) (node (lf 113643491687329514818043960) (lf 6125057705276382412822) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375530511) (lf 1144037459715145824) (lf 6375530511) (lf 6375530511)) (node (lf 55530505183301) (lf 1008906380142968886) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 990868890009960460) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 8117450182627737239578) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 936845484885508144) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 8265123224305089069100) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 8486529206778466173004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1044913185855340558) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 1144008872278605868) (lf 8560280156475442823248) (lf 14027202705)) (node (lf 33538930286613) (lf 1008926169741606958) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 8855464099248444571744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 855765297222090772) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 112159112200268) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 8855446060660679245876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 7010438364923710062604) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204243271902) (lf 8117423158830949711894) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013838499) (lf 139647037456504) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 8486421110491804434490) (lf 15503794375) (lf 15503794375)) (node (lf 59930430971941) (lf 8117540246923703418892) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424565) (lf 6789149504627947126816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3506539) (lf 882806686598266936) (lf 1006739467)) (node (lf 130304007577765) (lf 9371981911925203976236) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770662473870) (lf 1008926169741606996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941733) (lf 8191029990041315360788) (lf 1941733) (lf 1941733))) (node (node (lf 5704458261) (lf 8926461998) (lf 5704458261) (lf 5704458261)) (node (lf 9002839869819446395028) (lf 7527091336166825705524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1144040757646000230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8560172037099036901396) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 125353251864660) (lf 2214764557) (lf 2214764557)) (node (lf 69823216705591) (lf 8486340043499488362550) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 7010483400919983849484) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 7674566195271317061658) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 8043591158634331406380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 963872582892437562) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 5682272792713718054926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 1044923081459990560) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 8191147092427720228900) (lf 1597575)) (node (lf 3288670247) (lf 8264979109117012951084) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 1080966173204283450) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205353373736) (lf 7969687072256372719630) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3416479) (lf 1044939574134423612) (lf 774698310208405636)) (node (lf 11216124826914795094032) (lf 100063611633710) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933443) (lf 139646433427540) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913489) (lf 8191075026037589147668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 98964972961844) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 7896125296833490157620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 972881979761164350) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 8559982887014198624278) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228128791) (lf 1080983764853276679) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 8412679167994082541622) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321697) (lf 8191147079233580695564) (lf 6510321697) (lf 6510321697)) (node (lf 3375389) (lf 855768595756974106) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3277145) (lf 8191183122324250886182) (lf 122887)) (node (lf 12416589993) (lf 981879282807242796) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9371909871923351961676) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 6789149494732342476814) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 94566926155820) (lf 8560262132181328658494) (lf 3288604689)) (node (lf 12148170915) (lf 1080976068271767598) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 8486511200076538052698) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 792714902304587796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 12416393365) (lf 12416393365)) (node (lf 12416639157) (lf 8265105214304626065460) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 6789068428839538032652) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16443613405) (lf 747680005542428694) (lf 16443613405) (lf 16443613405))) (node (node (lf 10551960982613844508686) (lf 125353252028516) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 97926681115943860034904068) (lf 9371972910223507357750) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976714764496) (lf 7674701295563557027852) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8191291202118238208026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3457381) (lf 1044931877553012784) (lf 1646727)) (node (lf 24741897609229) (lf 9371927868729675431980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027382927) (lf 1035940072535146572) (lf 14027382927) (lf 14027382927)) (node (lf 1071986468854513834) (lf 8191327224318187470862) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403094675) (lf 102263641554990) (lf 8560289168072744091736) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1026943867054456878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 1035951067651424352) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 990873288056471572) (lf 2007251) (lf 2007251))) (node (node (lf 981886983751221386) (lf 1026932874152804428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466155454618) (lf 1026919679140855860) (lf 104466155454618) (lf 104466155454618)) (node (lf 123160135155916) (lf 5903651734897633214476) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148553160883421374) (lf 7969930271034297679894) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 55528357404707) (lf 94563637510188) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466154191170060422) (lf 963872580610719802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 8560280119092047478796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 792721499374354464) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476770955) (lf 3539313) (lf 1044936275599523896) (lf 11476770955)) (node (lf 1062946280693907620) (lf 837768490630152238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716465226405969936) (lf 119854821228628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941677) (lf 693635710502256660) (lf 1941677) (lf 1941677))) (node (node (lf 810731505810817156) (lf 819754097153851444) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 8264961099116549947444) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 693631315072991244) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007269) (lf 8117540251321749930004) (lf 2007269) (lf 2007269))) (node (node (lf 6241394701) (lf 8926462036) (lf 6241394701) (lf 6241394701)) (node (lf 4228309039) (lf 918834385179476022) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862871) (lf 8117288045344570212364) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211529) (lf 8560009910810986151962) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 810742498980167724) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 8486484160886587736122) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 6789077437138304417806) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 8191246169420499304480) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 7674674287159932289060) (lf 1335443)) (node (lf 3825541157) (lf 837764096744439852) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 981896874993287244) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 6493974567954688507918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 3441023) (lf 1044942872669356092) (lf 918828891648401540)) (node (lf 11879686289) (lf 963872580610506798) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 981902374564741206) (lf 6107586579) (lf 6107586579)) (node (lf 7584161841) (lf 738671706776043540) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972893719) (lf 1144013269854748679) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 8855355988668131672116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 5682236762817187397644) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147481) (lf 7010483406417541988374) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375858209) (lf 1144034161180262490) (lf 6375858209) (lf 6375858209)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 7969822179145682452492) (lf 6510223393) (lf 6510223393)) (node (lf 3522845) (lf 972862187813437466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3391835) (lf 8560145025396877279270) (lf 1171591)) (node (lf 3154485291) (lf 94566053740588) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 8855419052257054507084) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 8191147080333092323342) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 1008900883457245228) (lf 8560262135479863541828) (lf 10805715087)) (node (lf 12282388627) (lf 119852807913518) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 8855464095949909688410) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 8560081965106489327636) (lf 958563) (lf 958563))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 8265123228703135580212) (lf 12416622761) (lf 12416622761)) (node (lf 6510321755) (lf 7674512144379207122956) (lf 6510321755) (lf 6510321755)) (node (lf 1933532) (lf 792716001816215574) (lf 1933532) (lf 1933532))) (node (node (lf 794657) (lf 126452763656294) (lf 794657) (lf 794657)) (node (lf 1026932878448541828) (lf 1080963974181027894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013430876934635680) (lf 8560145011103226118156) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440943) (lf 8560262112390119358490) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3408231) (lf 7969876242132420296752) (lf 1646725)) (node (lf 33538124849165) (lf 1008900882584829996) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845511) (lf 1144026463994839116) (lf 16040845511) (lf 16040845511)) (node (lf 7584194605) (lf 5682272796012252938260) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 117656670355502) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1080989262411497518) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1144037459111116896) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 7674701299961603538964) (lf 2023603) (lf 2023603))) (node (node (lf 4093911067) (lf 112159246712908) (lf 4093911067) (lf 4093911067)) (node (lf 33539064504365) (lf 1080962874669400116) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338139) (lf 7674539165976971395084) (lf 6510338139) (lf 6510338139)) (node (lf 8121098337) (lf 8560262110191096102934) (lf 8121098337) (lf 8121098337))) (node (node (lf 55528894341157) (lf 1026915279751725100) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1035930175722389562) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 5903624714399380570126) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506487) (lf 8560081971703559094304) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624270987) (lf 3473779) (lf 8117450199120411656248) (lf 13624270987)) (node (lf 34637904994343) (lf 1008905279020367918) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206729) (lf 1080987063388209236) (lf 15101206729) (lf 15101206729)) (node (lf 8523751535) (lf 8117261028144852451348) (lf 8523751535) (lf 8523751535))) (node (node (lf 98966248267908) (lf 918833288956182580) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638307680295) (lf 819754096281436212) (lf 34638307680295) (lf 34638307680295)) (node (lf 103972048137830297584173080) (lf 855765299705135124) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8523817079) (lf 8560280123490093989908) (lf 8523817079) (lf 8523817079))) (node (node (lf 6241624085) (lf 139647037456468) (lf 6241624085) (lf 6241624085)) (node (lf 12819325111) (lf 8412634131997808754742) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 738667308729532428) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 8117315074638915878938) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553286) (lf 819749695819005996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 8412724206189379584058) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 7674521152677973508110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 8560226086891635212320) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 8560289137286418513952) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 8855256905078282829868) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6107537483) (lf 8486529196882861523002) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 5903651735997144842254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167489035) (lf 3408249) (lf 8560289150480558047288) (lf 5167489035)) (node (lf 91277957943850287122169870) (lf 837769590141796398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 125352379449428) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 6789122476433113088020) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 981883680853491717) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 8264979113515059462196) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 84669039607834) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 693636810013884438) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998019837231116) (lf 1080981567239487574) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12819308721) (lf 981884780365381686) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 7010510422517748121612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 8191147086930162090010) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3408215) (lf 7969849213937586257956) (lf 172037)) (node (lf 11342766245) (lf 8265060173910305767468) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 112158239785036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 94566925844524) (lf 999917870841004092) (lf 1140973581)) (node (lf 1080961228892078224) (lf 102262634922030) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569875) (lf 9371954913417183887446) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 8117306064141126238228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 1026920779524898870) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813353) (lf 1008905279020630068) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439131) (lf 7969633027961332547596) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032761) (lf 8117288050842128351254) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375563279) (lf 123153356161031) (lf 6375563279) (lf 6375563279)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 882782497342455820) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 8117423161029972967450) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3318163) (lf 855780690384879664) (lf 335897)) (node (lf 11611234467) (lf 8855401020266358947884) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 972855590743670798) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 1080958477495304236) (lf 8117540284307098763344) (lf 14026940557)) (node (lf 33538661834789) (lf 139646433132590) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 9372026973210245202010) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007715) (lf 7969822183543728963604) (lf 1007715) (lf 1007715))) (node (node (lf 6107389979) (lf 102263507845178) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9371927873127721943092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 5682272791614206427148) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 7010591492808599076886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2885984291) (lf 1144046255673950320) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 8043699252721969889338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 7969930265536739541004) (lf 1859779) (lf 1859779)) (node (lf 3326257) (lf 6789140497428692369440) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1646745) (lf 3359083) (lf 8560280138883256778800) (lf 1646745)) (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074081079438) (lf 1080981565829988436) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974509) (lf 7674521155976508391444) (lf 1974509) (lf 1974509))) (node (node (lf 1220629) (lf 126452763508782) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1144046255204073518) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 1144039658134372452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 7969876226739257507860) (lf 2007157) (lf 2007157))) (node (node (lf 4093861901) (lf 119855827861588) (lf 4093861901) (lf 4093861901)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 6493974566855176880140) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 720660606801412122) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 8265105217603160948794) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 7969660050658608447502) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 972865486348320800) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 792723698397610020) (lf 1138823)) (node (lf 1035927981061849222) (lf 837764094328520748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 8855473085556978401338) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 7010456380421731205134) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 972881979022753852) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 1008906378532012078) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 1144040757645852756) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 7674566191972782178324) (lf 1958119) (lf 1958119))) (node (node (lf 963853893275631750) (lf 1008905281503756340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669479) (lf 837768494790950964) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374549144) (lf 101161714024504) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986667575) (lf 7969687076654419230742) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 1026940570734198874) (lf 4228128795) (lf 4228128795)) (node (lf 12752191664) (lf 1144014369366638646) (lf 12752191664) (lf 12752191664)) (node (lf 53332555800657) (lf 7674638245168773726220) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277079) (lf 7674674281662374150170) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3539287) (lf 792724797909237798) (lf 1220741)) (node (lf 11879653541) (lf 918828890037256236) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 8412679180088710447180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892971) (lf 8560009904213916385294) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 819749699241558060) (lf 8191237178713918963774) (lf 2214731789)) (node (lf 3959873587) (lf 981896874993221678) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 9372026971011221946454) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057660081) (lf 7010510426915794632724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 1080963975187660854) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 98964100251700) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999920078253867210) (lf 5903624713299868942348) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1040507) (lf 738672806287671318) (lf 1040507) (lf 1040507))) (node (node (lf 6375858199) (lf 1035953267547095140) (lf 6375858199) (lf 6375858199)) (node (lf 55531042086981) (lf 9371954895824997842998) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 999876089398919180) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 8191237158922709663770) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3375461) (lf 972874282441343024) (lf 1187975)) (node (lf 12550758539) (lf 8412697176895033917484) (lf 12550758539) (lf 12550758539)) (node (lf 14027415751) (lf 8855464088253328293964) (lf 14027415751) (lf 14027415751)) (node (lf 1859787) (lf 8117423154432903200782) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 1144008872412823596) (lf 8560289163674697580624) (lf 1204243)) (node (lf 31339638464533) (lf 1080983764853276718) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 1026943868396666976) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 882786895388966932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119857170497674) (lf 112159246417996) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015911276699) (lf 1008905280631341108) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 7674521151578461880332) (lf 15101305051) (lf 15101305051)) (node (lf 140204243271870) (lf 8191210135125922136086) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11476983971) (lf 819749693805674540) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 8855355991966666555450) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 8191327223218675843084) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 747685503100567584) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812062219) (lf 3539307) (lf 936849882932019256) (lf 1812062219)) (node (lf 130304007577741) (lf 1080958476622889004) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1026940568519524436) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 5903651739295679725588) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704687637) (lf 9060679726) (lf 5704687637) (lf 5704687637)) (node (lf 1098977826827436180) (lf 819754093865517108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1144046255204139120) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 7969930269934786052116) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093911061) (lf 126452897726548) (lf 4093911061) (lf 4093911061)) (node (lf 4228341807) (lf 8855274924974350483510) (lf 4228341807) (lf 4228341807)) (node (lf 15101321435) (lf 7231844329804901122060) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855876) (lf 8264952087519248678956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 9371909862027747311674) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 5903633721598635327502) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 7674701306558673305632) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 8560081973902582349860) (lf 1204363)) (node (lf 3825541159) (lf 8412553061706957799468) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 9372026955618059157562) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 8117261024846317568014) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918813498284261508) (lf 3359103) (lf 972885277557686332) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 1144014369366392878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933395) (lf 8265123247394833252438) (lf 5704933395) (lf 5704933395)) (node (lf 7584210993) (lf 8560009907512451268628) (lf 7584210993) (lf 7584210993))) (node (node (lf 1677910037) (lf 98965107179572) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 8043699249423435006004) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 972885279906660420) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 6493974572352735019030) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612439) (lf 119855693889626) (lf 6375612439) (lf 6375612439)) (node (lf 12349472928) (lf 8855401025763917086774) (lf 12349472928) (lf 12349472928)) (node (lf 6510288977) (lf 8560081960708442816524) (lf 6510288977) (lf 6510288977)) (node (lf 3440925) (lf 882790193923850266) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3293529) (lf 855775192826740774) (lf 188423)) (node (lf 15637815465) (lf 1008900880974118956) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 8265123241897275113548) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 747675607495917582) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 963864887183458348) (lf 8191345265104976052286) (lf 5436088337)) (node (lf 12148170899) (lf 112158239719470) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8855446081551400173658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919390896) (lf 7674638249566820237332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 918836587625283642) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 8855401024664405458996) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 666609714691473420) (lf 1810525) (lf 1810525)) (node (lf 16376496348) (lf 7674593214670058078230) (lf 16376496348) (lf 16376496348))) (node (node (lf 1318945) (lf 1144039658604183652) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 8855473083357955145782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 7969849200743446724620) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522861) (lf 8560226083593100328986) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3506533) (lf 7969849220534656024624) (lf 1187973)) (node (lf 33538393350181) (lf 8412724198492798189612) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845521) (lf 9371981929517390020684) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 8560262105793049591822) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 112159112134702) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1080987063388209198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9371981940512506298464) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 999880487445430292) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 1080976069681348684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466155389082) (lf 9371972909123995729972) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (node (lf 8523817073) (lf 8560226081394077073430) (lf 8523817073) (lf 8523817073))) (node (node (lf 55528894275619) (lf 963864884029014060) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 981886979388637242) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 8560289126291302236172) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 7674638256163890004000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13624254603) (lf 3359091) (lf 7969849224932702535736) (lf 13624254603)) (node (lf 1062946280693907596) (lf 918833285130780718) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078722576) (lf 1144034160575987796) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 83572884127876) (lf 819754097288069172) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638441930775) (lf 8412535051706494795828) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 76972458213388) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007221) (lf 8191327227616722354196) (lf 2007221) (lf 2007221))) (node (node (lf 6241624097) (lf 9060679764) (lf 6241624097) (lf 6241624097)) (node (lf 69823216672815) (lf 7896125297933001785398) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 8191075021639542636556) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 738675005310926874) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 9371756731943835041836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 8855419042361449857082) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178821) (lf 7969930276531855818784) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 855774093315112996) (lf 1597587)) (node (lf 7046766629) (lf 9371783753541599313964) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1008918473160163404) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 6789122473134578204686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3473791) (lf 972891874627551292) (lf 1171471)) (node (lf 16174686381) (lf 981886979388424238) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 9371927891819419615318) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 7010501419716539875348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 1144013270459334708) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 918833288083767348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 5903597691702104670220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147449) (lf 7231844335302459260950) (lf 8121147449) (lf 8121147449))) (node (node (lf 1812127759) (lf 1080987063388209157) (lf 1812127759) (lf 1812127759)) (node (lf 13624713411) (lf 8486484158687564480566) (lf 13624713411) (lf 13624713411)) (node (lf 106389051217826615441096736) (lf 8117396131735627300876) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3408159) (lf 990876586591354906) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3440987) (lf 8560262118987189125158) (lf 1237127)) (node (lf 3959791659) (lf 1144008871808499756) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 981896877006602316) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 8560081961807954444302) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 1008900883591462956) (lf 8191345268403510935620) (lf 11879456911)) (node (lf 12550824099) (lf 123151745450030) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1026940569861783642) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 828743699323617300) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 8412697181293080428596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 7969660049559096819724) (lf 51133398294605) (lf 51133398294605)) (node (lf 16376496348) (lf 7674638250666331865110) (lf 16376496348) (lf 16376496348))) (node (node (lf 15100813465) (lf 126452897874022) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 9372026953419035902006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 7969876222341210996748) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 8191345245313766752282) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3424615) (lf 8117450194722365145136) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 9371954890327439704108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966907023) (lf 981902372551442516) (lf 14966907023) (lf 14966907023)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 119855693643822) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 125352379449390) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 1035953266674679908) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7969849205141493235732) (lf 1859795) (lf 1859795))) (node (node (lf 6241394715) (lf 1144026464464650316) (lf 6241394715) (lf 6241394715)) (node (lf 4094124085) (lf 9372026952319524274228) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 7969687071156861091852) (lf 69825498701911) (lf 69825498701911)) (node (lf 211114689167456) (lf 8191345243114743496726) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 88253503491431971867082756) (lf 1080958476085477420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1080966172667183162) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 6124985643284297842702) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 828750296393383968) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476885643) (lf 3506547) (lf 7969885253729721565240) (lf 11476885643)) (node (lf 26941189316623) (lf 1026919677798285358) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948553) (lf 123153356161108) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 8191048004439824875540) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 98964972666932) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9371765743541136310324) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 1022424877485293588) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 8560289130689348747284) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241624077) (lf 981902375437156438) (lf 6241624077) (lf 6241624077)) (node (lf 17114325179) (lf 8855355989767643299894) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 7969732107153134878732) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 792718200839471130) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707747) (lf 7896026213243641315372) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638143177) (lf 8486511182484352008250) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 7969669057857863204878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 8117540257918819696672) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1138821) (lf 3375437) (lf 747687702123823140) (lf 1138821)) (node (lf 1035920284480454790) (lf 819749698234925100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 8855464078357723643962) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 6493947546356924235790) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3020038157) (lf 3424633) (lf 882809985133166652) (lf 3020038157)) (node (lf 91277957943850287122137102) (lf 918834384642424878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 1144039658134208596) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 720657308266528788) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782161559) (lf 981883683739484212) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 8412553066105004310580) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 972862188551864346) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800631) (lf 7010456384819777716246) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020239884300) (lf 117656670634070) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12819308705) (lf 1008906378532257846) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 8191102043237306908684) (lf 6510338137) (lf 6510338137)) (node (lf 3326229) (lf 8560081968405024210970) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3424599) (lf 8191210142822503530532) (lf 303109)) (node (lf 11879653543) (lf 8412634126500250615852) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 1144026463994544204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110232232) (lf 7969714093854136991758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 94567060062252) (lf 1044953867785797692) (lf 2214731791)) (node (lf 1466419) (lf 1144016568389681198) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 8855464093750886432854) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 8191093040436098662420) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 1026920779659116598) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 1026919677798547508) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 8117206980551277395980) (lf 121510733373595) (lf 121510733373595)) (node (lf 8120901689) (lf 8191075027137100775446) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375858203) (lf 123154362990688) (lf 6375858203) (lf 6375858203)) (node (lf 55530505150531) (lf 8486511180285328752694) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179297) (lf 936825693676208140) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 8191210137324945391642) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3375457) (lf 882802288551755824) (lf 598041)) (node (lf 12550774955) (lf 963864886311043116) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 1008918474770874444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 990869989521588238) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 94566926450732) (lf 8191327260602071187536) (lf 11879587985)) (node (lf 29140480991253) (lf 1008923970718318638) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1144034160576233562) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 8191183112428646236180) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 102263642062906) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 8412724202890844700724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 5903633720499123699724) (lf 6510321741) (lf 6510321741)) (node (lf 140204310257855) (lf 855766396733718550) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 8265060181606887161914) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859747) (lf 8117504218126684389388) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 738678303845810208) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646761) (lf 3391851) (lf 8560289146082511536176) (lf 1646761)) (node (lf 97318390292621) (lf 8855473077860397006892) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159822) (lf 117655797940308) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177933) (lf 7969669061156398088212) (lf 16175177933) (lf 16175177933))) (node (node (lf 3556941843) (lf 126452897726510) (lf 3556941843) (lf 3556941843)) (node (lf 1098979476296319140) (lf 139646433427502) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 1080990362460094566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 8117450179329202356244) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241345549) (lf 123154228576340) (lf 6241345549) (lf 6241345549)) (node (lf 34638576148527) (lf 8264979114614571089974) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604059) (lf 6789122472035066576908) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 7010483408616565243930) (lf 3449251) (lf 3449251))) (node (node (lf 8412490009117514285188) (lf 7527082324569524437036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 8486466146488078221370) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 8117234003248553295886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 990879885126238240) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 7969786163542802956324) (lf 1204359)) (node (lf 1384489) (lf 7896044227642150830124) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1035930176930496570) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 7231817309306648477710) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835723) (lf 3187075) (lf 990896377800671292) (lf 112711552835723)) (node (lf 62125695688749) (lf 1026920777309929518) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 131949449314388) (lf 5839167571) (lf 5839167571)) (node (lf 2089199) (lf 7969714097152671875092) (lf 2089199) (lf 2089199))) (node (node (lf 963870386017198214) (lf 1026919680013271092) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669463) (lf 9371783757939645825076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 990893079735795768) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 8117261029244364079126) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612443) (lf 1080983764853276677) (lf 6375612443) (lf 6375612443)) (node (lf 12752191648) (lf 8043744286519220420662) (lf 12752191648) (lf 12752191648)) (node (lf 6510321753) (lf 7969786150348663422988) (lf 6510321753) (lf 6510321753)) (node (lf 3293463) (lf 7969822186842263846938) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3178841) (lf 828753594928267302) (lf 1351813)) (node (lf 12416524453) (lf 9371864818334892130348) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 6125057700878335901710) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 837764097751072812) (lf 8117540274411494113342) (lf 3288473613)) (node (lf 12282405043) (lf 1008918473160097838) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1144031961552978006) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 8191102047635353419796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 100064484589622) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 1144013269855010868) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1007707) (lf 8191093041535610290198) (lf 1007707) (lf 1007707))) (node (node (lf 6375858191) (lf 1080989263820882020) (lf 6375858191) (lf 6375858191)) (node (lf 97926090784102505085681668) (lf 8855464076158700388406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 1044912086343712780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 7969930273233320935450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3391845) (lf 990888681219260464) (lf 1253511)) (node (lf 837764100167843978) (lf 8855419034664868462636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966988999) (lf 1026932873280389196) (lf 14966988999) (lf 14966988999)) (node (lf 1859755) (lf 8191210130727875624974) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 98964972404782) (lf 8191345279398627213400) (lf 1543675923)) (node (lf 33538661720085) (lf 119854821228590) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 9371972933313251541088) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 936830091722719252) (lf 2023669) (lf 2023669))) (node (node (lf 119859250946194) (lf 963882479369502796) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911211163) (lf 9371954894725486215220) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 7969669056758351577100) (lf 14832853197) (lf 14832853197)) (node (lf 140204243140798) (lf 8560145016600784257046) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013854883) (lf 837764092583591980) (lf 12013854883) (lf 12013854883)) (node (lf 14430036163) (lf 918836586618650682) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 8560262104693537964044) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 7969741125347505913888) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 972878680487854136) (lf 9597722763)) (node (lf 130303739076749) (lf 9372026947921477763116) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 1035947767908483156) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 6493947549655459119124) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 139646903238702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 7896026217641687826484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 666609717308719116) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 8117504222524730900500) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241394709) (lf 131950321729620) (lf 6241394709) (lf 6241394709)) (node (lf 69823216705583) (lf 837769594302578742) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 8117288053041151606810) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8412526040109193527340) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8265123232001670463546) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 6124994650483552600078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326269) (lf 8191210140623480274976) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335435) (lf 3342673) (lf 828752495416639524) (lf 1335435)) (node (lf 7046766631) (lf 8486340038001930223660) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1144016568390189114) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659657) (lf 8191048001141289992206) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 990899676335603772) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 918836583665713198) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 8412697199984778100822) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 1144013269854748677) (lf 2214797335) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 8265060178308352278580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1044942873944719428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 6789122477532624715798) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128783) (lf 119855828107354) (lf 4228128783) (lf 4228128783)) (node (lf 4765294659) (lf 963870383869182006) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 828739301277106188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 891797393312808986) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3342681) (lf 990883183661121574) (lf 319495)) (node (lf 15637881001) (lf 1026915279752036396) (lf 15637881001) (lf 15637881001)) (node (lf 130306960662733) (lf 8412697194487219961932) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 792711603769704462) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 981879285692973100) (lf 7969930296323065118788) (lf 5436219409)) (node (lf 12550856883) (lf 1144026463994478638) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 1008926171352268890) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367650955440) (lf 7969786154746709934100) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416458905) (lf 102263507550266) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 963869284357554228) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 7010429357724455305228) (lf 53332555817045) (lf 53332555817045)) (node (lf 1999084) (lf 7969741119849947774998) (lf 1999084) (lf 1999084))) (node (node (lf 270361) (lf 1144039658738401380) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 1035927977907241014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 8117423153333391573004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359023) (lf 8117540254620284813338) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3539301) (lf 8560145030894435418160) (lf 1253509)) (node (lf 26941055082509) (lf 8486511174787770613804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 1080976068808933452) (lf 14966988943) (lf 14966988943)) (node (lf 7584194661) (lf 8191345238716696985614) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 8926167086) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 123153356161070) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 1080987063925211232) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 1044916484390223892) (lf 2023651) (lf 2023651))) (node (node (lf 2214813717) (lf 1080976069815566412) (lf 2214813717) (lf 2214813717)) (node (lf 102816283967642) (lf 1035926878395613236) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034775) (lf 6789095450437302304780) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523817057) (lf 8117540252421261557782) (lf 8523817057) (lf 8523817057))) (node (node (lf 29140078370853) (lf 981879282806931500) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 1008908577555513402) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 5534689832924518449166) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424567) (lf 8117360113933724549152) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403045515) (lf 3391859) (lf 8191210153817619808312) (lf 10403045515)) (node (lf 1062944631225090188) (lf 98961684070446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 1026943867054456916) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 7674539170375017906196) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 8486322028001467220020) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 693635713119502356) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547829) (lf 8560262109091584475156) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093812749) (lf 139646903238740) (lf 4093812749) (lf 4093812749)) (node (lf 8523341879) (lf 8043699250522946633782) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 8560009903114404757516) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 8117306067439661121562) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 6863008545114027376684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 981886981401952314) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 7231799294908138962958) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 8117504229121800667168) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 936838887815741476) (lf 1597603)) (node (lf 3825606697) (lf 918828887621337132) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 1026932871938080844) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 720654009731645454) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154255887) (lf 3506559) (lf 990906273405468732) (lf 3154255887)) (node (lf 132503030833297) (lf 1008908577555300398) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 7231862348601457147924) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825410069) (lf 837769595309211702) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 9371864822732938641460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 639588116927201292) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440164409) (lf 7305631311597431685142) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 4228079639) (lf 1080987063388209159) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 8855419040162426601526) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 8191183108030599725068) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440927) (lf 999883785980313626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3473755) (lf 8560289140584953397286) (lf 1368199)) (node (lf 3959808043) (lf 8043744281021662281772) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 9371927886321861476428) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 7010591488410552565774) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 8560280149878373056580) (lf 14026940559)) (node (lf 12550824083) (lf 125351037141038) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 9371972930014716657754) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 7010591491709087449108) (lf 974947) (lf 974947))) (node (node (lf 483355) (lf 1035930175722176517) (lf 483355) (lf 483355)) (node (lf 1531963) (lf 8486484157588052852788) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 8117234002149041668108) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 8191147084731138834454) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1144014369366933558) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 8117450174931155845132) (lf 843875) (lf 843875)) (node (lf 3522863) (lf 8560280126788628873242) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384593) (lf 3457383) (lf 8117504237917893689392) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 8486529189186280128556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845455) (lf 1008923970718318676) (lf 16040845455) (lf 16040845455)) (node (lf 7315693613) (lf 6124994653782087483412) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 123154228576302) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 1144039658134208558) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 9371981942711529554020) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8117423157731438084116) (lf 1859763) (lf 1859763))) (node (node (lf 1812111373) (lf 1144026464598868044) (lf 1812111373) (lf 1812111373)) (node (lf 4094124077) (lf 1144013269855305780) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 8117261023746805940236) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 8560289131788860375062) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 94566053429292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 102262635135034) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 666610814203101198) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227961) (lf 855771894291857440) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13624369291) (lf 3539315) (lf 8191246182614638837816) (lf 13624369291)) (node (lf 34637904994319) (lf 1080962874132037678) (lf 34637904994319) (lf 34637904994319)) (node (lf 16175079633) (lf 1144037459110920276) (lf 16175079633) (lf 16175079633)) (node (lf 8523735143) (lf 8559982885914686996500) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838921751) (lf 98965106884660) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 7527109350565335220276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 999880487781253140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 5903651740395191353366) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164982626674442252) (lf 981902375571374166) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 17114325175) (lf 918834387595395126) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479638) (lf 8117306059743079727116) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 7674638252865355120666) (lf 3244301) (lf 3244301))) (node (node (lf 127004935774371) (lf 8043600165833586163756) (lf 127004935774371) (lf 127004935774371)) (node (lf 8560262142083443769540) (lf 8855446063959214129210) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8781695141208057757862) (lf 8117243010447808053262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 8191327234213792120864) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ee20490e68ecf1c443a541cf8d06073c8dd865322b608e44f9876706a646fe1268913028e1cec07c854f0a460de47708099237b36e40bb9090a37719441a851b7845608942ef476796861d9c5ad872d0cca46da8dcc1bd06720e3a8dad1b50c7921963b788650c79219e31e828310ce224c3dc50eb811636e2870c65f0b7a1cb41bd8a8115f608ec875913c90832104870913ca36f44fc39d8b530a6a16f432f8b2d0c7a12448dac86b0a2a1dae3b58840a367224c41d51b1883246928d7c07f028e469620b8020881f103c2058020a25744ac41d5193803a05328c8c67304e5460e2e285c700412036438880ca0af154488547678cf61cb43b38759227e2d345a9865720ae0d441aa86d5027a1ce439b85350a9a15443398b43163a2cb44f9808b080a12441d6851b230a10aa82bc5bd04721914123873b13e614d42a6855116862c74596808b080a0eb431e842b230621923dec705166d1d9e3b3870706f62bea3b3c76716ae415c3de50e78cea456a3dec365232222743b487bd0b86073c87389f3048e19cc32950e786ca19ec0f791a71501415e1b2919111321d9441d84010812104c58e8b430e5a159c596885d892214f428a47678e06415c1b2919111361d9c42e90e6a32319ec39687450eb215542b48567169a2cdc5a190ed893a07fe20981fea1cf1c0c2df867b03de17ac302913f16a5415e2f2891520ae43b487351878cda194a82bc5e50d2224541a8913f048e092c3108b5313e62a041038605051e0de41139056a2bb1704379866b0bbd43b6114822707191efe04e84648edb1db43df41cfa1da073c3478b5f0e061c1c5ab820115f5073e8cb81cf21da0894115918716a616f433b81ef122a1a245ad868d16ae0834540919303fa17ac586885d11120dbc3dd915c83ff153429641fd856e46820e7d191039e43b454081fd15f646940ff8b570e160894115918716a616f433b81ef232645748d6c5eb23571eec8d4c88910b946961b283672349457687686770c9618fc0f791a722ba27ca8d3c23b051e0a0a876d0ed150146968be8b0ca327180c302918716a545fe325863f04e545f63258350a1db43b48cb517990be21c441450eda1da2d0c2b3917f234a43b45a1872f039e071c0f789150d1a1a241058b5b232619dc8bc91a1161a0dbc8ba5179847e45e48be51938c9618fc8c951a58e061c1c5ab820315f545d63a291750505468e31e883f10e221a28d0c64b233f0dec1a8519385160a3c8c950eda1da1a345ab519d855a0d0a8cdc23f055a0d2a8ccc12f021543b68768703232f1a3c5af51958ada2d32876c5bf22fe071c33b81ef21da17ac301918716a618148c851878c8e18fc8c3519384e627ca876c8590ede2cb487691918d122d6a8c6c49d0a5943b634885e50c8e18fc8c6919116a6177c87685e2a32321342df863f0dda181432b85cf075a2c748c7c54f0e69463642685bf0c7e1b943798b530c0a195c2e783ad163a462e2a7873aa313124459651878de6177a8c2c8392307225c40351818d3e1a64833517f922a1a34103517d8c9608fc586917b856e0d428bcc37b161945de43887bca2eb1ef4438889c840b00fc102477790de1dda2f7c03f0bde081a177c02f044a071c0f442e585ca1b541775173807e089c10240d581ae0354371517185620d428b7c10b0e3204328b6c2af063545ae36d86e109c113462d486b4899b133426886e2a2d300b409980688bef170c2fb8652a2cf071c0f381e522cb1bdc1745163838e079a8b0c2e905ca1bdc1188624a2bf00fc1228206a2bb089c1128272a2b7091c32951598d1a10243295157807e08a403440f381a603ca196c21f065945560a5814d069e14ac329515381a604cc079515180820fc40344ffb8d361a7c7fd514f8126025433a8272812700ac04947a391221e8a8a5c225229545361c3838b2089452e01f81c70411452601f82270415451e02583c10ee21ff644787fca2371cc4202814322361dbc3f18839228b0d24365851aa2371e4c403911b0305450e123827704e60d5c03880c3012945060ed8361226144fe33586f30e6d44f6396870706ee1d1289dc3fb00d144e63668343226f21e444487e6a26b034407c50fd8ada43f2899c72d06e2442487b8744a26315241d686ed011616f42e988510ece1ec440590f50c7610aa897c05d0a1144b644b87e2a2571d9444c51298dc214ca86bd0d70a65449e1e78020a24b421c6d1841f2115448e1238354a1eb198487a51218ce609d2877c5bd0dde197c877511f81da12da88ec64506a1446e2cd8428a23319c42a9511785620bb288ac83909220eb43b788190965444e2de83ad0dda10ac2e9808303a209da2eec5c10bb91cf61a983550daa191439e51118e321b8a887c40d0a614436338840d0e7a1b4c298510b8ce21cea878d0f119cd44263968371027e0d7c11e8346a20f0d840ed910581da3a6a881c1450695440607f81b0a1ff12742bb90fd882614b287dc49d0aee43e62098532a1ef22643f2c8930fc943d60458262a1e70aac1a150f18eae33a2877c1db0ba543b61fb8626a1d718f444c889310cd43a61568348a1cf0adc15e8208a1cb1cbc0a28346a1c7225c44a50e18ed6227a86fc5310dc20d5a86ec08b0305436e2a184b2a1b314c486bc4a3094a008286ac7130ea5188e11f823d13bd188631080670c45) (ReplayFast.packedGroup 6 0x11fc23450f3847e43ca912c28b0505488e344847f0d69488634286b2a43f125c2b18516a43b424c2e69086a43748646b4815f1ec948660ab816b1ab1485e398823f06ce0d0a90ac2d310a7214c43887cca427214444487b0a4230a7413c520f8c961ad2906d1770fd144de89b86cca35b15c42dc42878d021c2c0f991ad050d1ede44b87b6a4171a2423f86b0a4131a1c3a652078d0a17f2902c87110a51dd64408775009547d623a91f50095480e09680688f13223c3c44877912621dc366478391221e0a8fed1fd00d1122624480688faf22243eb51798dde21e644488790d991f2644987c8902720243f445e98e1213248bc85e88efb204c448877ca40304e40638068a3ff032403451fd82720e528fdc559192d47e640c84b6a3ef1f943ea477780961ddc41951f58eea220440a51f3936a26dc0344151817e01a20a7c151002a053a8f7c2a3054201a28f4c119024e132a8eac347232a14728d8c32106320364096810c8ea71a3c20987530db214b28d2c7650a62194c25284a304920914010440f857e0af420751a18e5e0ab40a291030a2e46563f687f310852256387868b0e991cf6386873c904f2224413486990d22c340d98b5f0c8a18fc1be883990721d32434c67313e608f43358b530b7a19c458e866516b61cc432a863f112a46545af87510e960d94387871316ae2bec33c82ad23422d0c202863d10d221c43f49102a34319945ad866b16a646545af863f112a1d2c3878b570c0a18843b38b370db219cc4f986430a5a2cb42a68b4d0a0e0d7c27790a6a32b22543388b1d0cca2d6c3218759169a465420291d9168546563328b5b0cf619cc4f9823d0cd62d4c2de8671163a1cc432a863d10d221c43f4883f232a2d0c1af9144a33b032c03451458e62050c2a09144a32b19945ad8759169a225432191d8912b19945ad8895168646745af87592329467644a857b168522563388b1d0a8222528c4c7f30fd922563388b1d080a155433989f3047a19ac5a985bd0cca2d6c3988655112a18f44348871107e051428c48958cfa2a0242fc7d9101321c442f47bd8e620dac8ce476f892e155c28a47698e6205142ad85188ecb193436e85308e7b03fc18141b383662a02285c3510daa1cda274c6650e6d073e04583ad085506ce0e78b4309d21d9439e81b30ada4752274c1cf16860de4341872d09d2226428587bd0e891cf60e78b4310121cf432a81b30ce21994339866b165a2c745ad89f316a60eb4045842d08de465239ec73d039e2d0c0d985230e75142e2bb81b2839f1cf409e872d09d21dbc285876f0e7a04f41bc86830e5a13a43dc88990e8a44f436086f90e061c1457d851716ae2cdc15b883f0b861da44349189112a2d343ac91a107a22d6c30091a503de0d440e782390ca210141448b1d013a438623c8464912b15c40d9476f8ede19c48f7476f8a6a1cea39ec8950a6a1cec44a85350e7a1dbc5a1868309d219c4339866b163a27cc5a9840521c122563b78b430e5a13a444a883b0eca22648d851cb87ee01a28d8c68309d244f48d28afb056e0d4a8c4c6550ce219cc3358b1d13e62d4c202823b0b7a18f244ad18923d11dbe489891521be14d42a6854f169a2cb458e91cb0eb244fc36a86e50e662d6c5a9835306ae16f432e83ad234a192c123889513e61dbc0458807109a10b42e7846d0c061ac286fd0d906ae437c15e82bf2361447639c873b0daa44728f8c77700954366328824b049a43623efc8810fbd47be2a08b1ca3db08c431351eb906a1f8642287e0a3d3050428b51e3892e132a8f0c5f50c49444e3b787aea1ab199c35848398db60d420d9d1e1168606cc27491e30a6a154486a8b1d165a20e4202876f100e213489f8b530cba0eb4215808b13e6091c3399112a3cf21a431e51e58d0e1d2a8f1d1e1168606cc274913f0e761ce482b8b530c7e191433286730d9e1b5458e8b5b13e61d2c1a8840516be19ec87051e18366477e2a691d90c861cea8eec6690826471a8ecc54d0e7246fe369852ca34b0df48df8b5ea32f1b8415e82bf234a14ca86ac72f0aa22c74596840510b942d644b8838836706cc5af879d86fa47320d9d0d5216a465c5a181410e5e2d340dd91d509d2472c3ac86d516b62cb42a984910a2e20ec3b2879d113206cc8d0809d237e0d44328847908cd46fe274837b15022bec341913ca253052420c912923b5465e85a854f163a2cb48cb84e9122644fc39b8b530da21b5437285bd0cba0eb48df91db23b2091c8a1835703a2149c2e98653109a1dbc44a91a106fa2d7a8d0c67709d244f48d08afaa3b32c745968b53075a2d340dd891313e6026404591d8a3b709340a48356a3b335d46e083bd2393018403281c0a37f1cdc36a86cf09d21d3c1a8835316be091c8df8a80a32f42d45a6863f0e66472c8cb8b5ea16b2d348ea84e921aa42d41be8b5f0e761d648e451d78cca1a2435851d5969a151459651d38d0e1d4286ac36521a94746344915aa1ab2a041b9837915f62d7c15b91a121a9473e06c8110a39b1a3c3a851cb8eb21cdc8e4c66516b5470e27784ca8a171d9441d91890a2d141e28380650a1513a627491c316be15548cbc37d0ea113a68e1919689c713a436c84e2a38f1a2432951c5882a104401051c38ad22cdc2aa85670ac22d0c8768b4c8bdb16fc2f651c18b861a341e887150c01)) (q (ReplayFast.packedGroup 6 0x42a2f4c56b23190e861d685ce8247048c1d0914b207e2eec5da8a910d0240c431f86430caa19ac33886730bd140c609183a1229640fc5dd9149176a419c3038725175e40cc37985750bba143c81850678246452c81f8bbb172a419c2ba8ba90a1e13cc864859b2002453e06381c0a0cf048c1d09066a297048c1d09083976a2a445de83791102227444c91b323362eec3ab8ba920ff459c39d43a1972a24b42aa85690abe15945de8ba9173e1a3c1d08413017a4952819d149176a469c81986cf0bce1774495907ea0fb08fc1a55067824640fc5dd90850e4e1434869503f846a189a231c64908c5048e5ca81230aaa157c2b28ba9173e153428685b28247420c5dd8bb515221a04091863f0c86195433586710ce618842f4cbaf16fa2814303823b172a16fc8d0874b210a118436c8727077e434c2f4917524ad048e5dd8bb50246180c3038baf0de617742ef914b0a1a40c649587230e4a40c42f3907c92570e6c1e94123a1061a3c5da8b950e1216fc091857b173e1cbc24b873b071a1cdc29a837d0dca1bd45b68af903e30aac0a28879107a145a091cbbb172a2ed45488681125a24ac3a583a10dae440c02f80bb24b2082c3139005207e433484290670b36048c0f88727229e17a28d3c68f0e9546862bd8575173e2ea43978497080a14e48da5083976a2e545488681177a15a41bc8881113a226c413908323372eec9028bb50caa19ac3388baf16fa1b9c30385cf075a2e228bac52d0a9a1422841cb950ad22ed4384892b0e6e1bcc5c48621175e2eec286848f0c0e13c43ab908320c617a4864821f23d2453a8b3c5510a9a2df45c48b9f10b3101442c511b8a82446a8a7c03923e9451639891d4a2631cb48ba51038076494a879c2bb248117a62df85e8a1d310148a248a386d2468244bcf1d2361224e0179166912300ac8a742878b7e0a1a447c661226122263989102910f1cb492d48818e5a492243fc16d243121f639890f290f719a490848758e5a487a3b7c72f0edd21be33e91a690bb0d9c8cd48598e5e21721a3c731068d173e2de85ce83bf009c0ef41dd804e07721d7c029075d0ec601483b0811b008c0464101806a0402077c02501dd07de01b81f683f300dc0fc41f5806e07d21d9c0290765078601381e083f700dc0fd484f8e6243a21e1c03907850f1601c83c4878300e41e043c780720f1a2f5c5bf0bd5206e449881a9097224c427477b912e1dea411c89710b1200e44b88228fa7225c3e947f990de1fe23d2c86f0f49200643788028f5722043d547f3910220023eec7f30fb91f463f987d08f6b1fcc3da47a18fe61e823cdc7f30f3520ae425882a9043212c410480f9096203a3ccc84b0f3121c643891e690a3222444347cb91121f2a40ec88910391fee44488508fe31fc43fd48378fe220da40bc7f1102d218e3f888a2900b1fc44024845908a218a3e1c8450f851eb642287ac8f4f21143d3476191221d823fbc8910fed1d7e447875e8f53223c3d446cd90fe1b32436c87d0d9921ae43d86cc8ef721d4366463d90da18f23bcc86b0c79012e3bd804a8ee71de402547718ee6012a3b1c771009500163b180048ec31d840025263875a1974376842b010609dc0e885d28fdb1fb43f988a10e8920ee2b38371028a0d14365872d068e18ec36186350e8a2264449883b0a390d0e398834286971cc41a543458e620d121a4c73106911d1639687448a331cbc28c451d8e5e147228ac72f0a29145e39785168a371cbc28d45d18b7a17422e9c5bd0ba545063309140a48f19a49235199807a4662903c5c3240d491623c9244a46f199c91b52298cce48a23a9c57b0ea545be01e916e8bdf089c2f75261844a08128dbc5c1236d497e1239190a39f00f48e75163844a458a8a9c02d22a503ce01680f2840f00fc1034209807e0822106c03f04190f4e02083d2841700fc10541e7805e079a886c54f221902660158098812b00ac04a43a38b8a0e8a07cc02d01f103d601680f48c03170c3005135805a44d2086c03d0219044601e8110821f00f408740a18076028204bc02b012d026e015809a81ef00b407b410b807a042a07dc02d01f5177e2e085de8bc317042f045ff8b8617fa2fec5c30bf917ee2e185fa83cb00bc0f241ed805e07b20f4c02f03d107ae01781ea876f00c41db43b580620ed21ddc03107750ee601883b8877b00c41de45e38b82178a92ac57507424954230525d86fa053a92dc3790ad2492292cc48f1711495e24b8b9e8ebf1d7c00251f5816e47d292ac0a100320f4a8fac3d923e9494e050807900f6194a928c523029d0e86234846707420f4a040c6e301c60202927c64f049a092c371849f893e1284010509da13a3f8c2ca8fe4a13b166c2cc909c8103193c326808123054936816904105ee3cea925c65f03b60972924c6810e061d12923c29f2469491634492438812119a920cf1d003603641038320a47f48fc0b781731a8148fe77c816b1ba13c7601e803f0641388e7118f1d033a3da291ec549075a3eaa91dcf6f1e4a06747145239801a003c0a64fab9dce3eac0af8dbea46f1a2423c86b4a46b1a2424186b4a46716fc340870b24651f8e44b87e3221148ce0f985eaa227444c3f15231a3560a0a917d21b1ce548b614586b2a4571f343d9c8710f6548a60158031090a112a6b2cf611d06057c6b252278d12) (q (ReplayFast.packedGroup 6 0x49c609b81c100be0cf2920c05d0915487e09f8344a31b0ac41744e539eb20644729503d8256042a7c7c2ab06912e5611e834695f3091c1a84887848e45c20f8c0730125048e7c7812303e213245de921f110e1b4c7c7812303e2490437286d30d9e2eec5c48af909da13c45ca83d109c12be6248918c910f048c0f884c9177a221c2b38569173e2be45ca48879f1e2eec443903d173d221e8698b7d110e2e225dac5410a31221e2488859107e481489f8737110e2ebc3918bb4a17b0eb42a490bca3eb1e640c1514b87a2118257cc71515f13e3e5d4812303e213249244af98826170c24e83d122961382264c70f0d161d2a0f8c12309921b942aa81f1175215b42b88b9f172a125c5dd91f5171107c637285550dea1bcc5dd8af917122ebc3ab85bd177a22542be857b06fa2e545cf8b6d092e1bfc397853703e1200e37888788fe71fcc40a4503a40a173a264c4c90ada15c45cf8b95171215545dd84970a0513265d48f8f24910efe376848f0966207c40c92051006173c2648603077e17ea7c7cb89175215542be857b172a3e3c5cf526f8ed6145a936c1410a2d072e0e581e4a4cb0eb42598425101a207a90cc82b10d94766373849709e2082a869c55124c94306345870f0c0217ec1158628a0cf08643e14f5b845608125dac6ed2431220606c916e8247048c2098bb521824762091cb9f2182048c2b285671101048e5cf8bb51776048c5ca84971712140e37491f48247048c5da847b218201941e4850320621b3c39b863f0c8611825dad0c117762ea47ad8bb50eae2ef483391a71712141c36784f50e6e19ac5d786210c0e434a935c3af0fe2012a92ac66b0de61cd290cc6550ce2173c1d68b7ca423440c23250c18aaa43045de8bbb0eae2ea45c486e90ada15c45cf8b95092e47d6278918da0ae44fc5be820b175d43b643b8898a18315d42aa857d0d1e15ec5ca8b9f092e1cbc5d48bbb09e62ed438485bf17121ba429b92550d9e1bd43a68af906fa07c45b6507f8ed621b27c7c49709de221e89f8737175e19c43768b7d04170eb48c6407780ee0282091c123110e41fc1058bb51f1e2e548768bb50246082c83f888721813e3e7c790c197762e2482b913f16fa2ebc1de8607075a43028cdc48f223d41fe1058123176a221c5dd8ba91eb61d5c5de907f0e6e18fc3358767175e2e5430384f321a604ec287507f97762ea43798baf1712181c27a90d302761442443c2370c4d082e1058571172a47d45de8a91176a1554443889d1132466c8d9907ea3eb15d41055167904e20f281ec54d0e71346609980f68fdb0dc43f6883a84172ea468c8bbb0eae2ef42be820a9a332ea40918bb517761d5c5de857d0af61a3c81e86f50de60cf45d7862100be08a468c503d972a2e7c24b8ba909e649523e1c7730f860a4a091d1f5207a486409150ed8aca15a45cf8bbd21b7469c36c81fe9f1f419c5de856721d9048e8fa903d0246018c5da9211172a1c245dd8627210a420409c8b89091e1ba49358b7d1f1e469c5de867f21b61d1444e8899240a46cc8b38baf23d3181c1d0c65d07413e3e36786d91f1e4902842c7270e464212840d1e921013e3e276813924d62e245be86e91f1e463629e918d10b149ae23b85510b6d48465da850520ce2eec5de86fd0cfe06f42dc85b521b611dc2a6874516fa48445cf52699132494e8d98858a3eb155481e8123176a2eec37e85750ada2ef45cf867f037a436c3a288992366415c8fa50db86ca0e3a831c3ad09de123c37690daa07b494c10581229f1f0e941d68baf0cd6177272acf8f0e4a3eea105cba917761d5c5de80630c4e2ed402e820b0d1e44fc5d78d198c0e2a445d48bbb0eae2ef45ca84f30a0e40f468c92690ce21cdc88186cf1caa06ec3a6827d20020e24831526997122ebc5be83bd075a42ea933c1010f121d8a929cbbb1752494c3ab90671779494e9298ba8a2cf1bcc33591670e6949963388734a3eb47d45be525d88ee1024230476f8a7210143b750dd8376437292dc5cf24b312cc92bc82110a949565cf8ba91eb62e2429b86e923622df442c883d103a12cc1d68baf0cd6154c39a52538afa49265de87571775463e338918e8247048c2aa8f5b1752486690c8bbd243f15a42b38b9521db43b45cf52199eb62ea42aa91a720ce1b645ca856524813d6e2aa85610abe22065de90671729048e7ad812308ee2df45da8a912432487c5de8379110222648d991f523be2e7a90fcbb51522048c7ad9219234e1b6490f924183fe2e7a90fcbb515222eec7ad812308ee2df490c868f234e419c5ca810f0dae12045c4850d243e13c429e90cf1eb216bc0c88ffea43f2e545dd8b890a1a13c48408e530e4a440c869866b0c41486623b8b7d0aea15b45de8b9f06f22204908c899236647d642c8b889eb7048c5d48bbb0eae2ef43478f5b0e961d9c3678b950a1e1cdc279866b210218848f4c72521a53d6e5d48bbb0eae2ef45da84570afa15ec0878b950a1e13cc89f8baf0c42181c72a8f5b03520674859925d1f75479e2028514a3ab1a3c2ba874a85870b0c25b51b5845a07b28d8c6710e6d468614d829700d146362599175903a20f28a5c49d0a661b8c27580df2331419e38891a68247048c83390838e2215f48d3506782462ef484185550ace15845cf90ed175140ce3b987c3052940c627184e10942) (ReplayFast.packedGroup 6 0x1b7c36b831ca64701cc0628094a64308b40f4531f845e079a8e5c03123954c7637686ef0dce2cb298dd13710f94c66397872d198d4c5e05480a71fa94c5605a80ab1c35416e1f283df20b54c4e0128029004e3a7a988c307021d184e4228612a61f4c3c5af86f119254c3e37486eb165d4c3624f84e4a60f08fc142492b87d624aa8fdc1c303b929fe65491fb193d041e0838523107214d42a6854f14fd444615b9110994f04d407d4a7fa5ee4bb4091913f26064c1438393070aee4c3453f8b2b158228e464192fd04760d840ed889d0f6643d253fc707194e03fc8e1881b104e29fc44d92fc994f2cd4653914114894c366178c23163603fc40d530b82721424984c06103814c1e63d8c451696332c8a08a58a60b324462c8b5d19c645045375303a562091c36a8356a603022c0c352ff857e0d5a8cdc4ef23354bbe060809aa0ff04ac08747338d1a080c3004107820e4bbc2a88c3b18e2168c41c8cc5227e32ec9808733056e0dec83f8af925e11cce6388c99091e1c1489f8cbb0e5a048c97f8551187631c41d6865d0dda16f429a889d1136481440e88790ba612e415382a903a203945a0873305d94c062b892ef820e20e466292ef19694bfe56692fd86f24bee3418744a5f3067471052f78dea0ac439b92f58c8a0d5a979c0ed05a94ba61be92e8903713bc24791c30de203b440d47339876264436a86f50e66450c978cb412282293a977c75719854bb615b837b06a54bae24792a2a5d30d4c1aa86db25cf192c3a652e58cba4ada971c40508554b8607684b8a5bf42d43c952dd9696332c0ed8a58a5b74b6463284f519554b6627984ef191d1df63be808ca59b036408652bd85520c021c0c71307021d3294ec23f21c949b615b86e2989b1654212479b83a2132e1d285e2820f132c08385350f36168c2a8926d107e20f4406881d259a210c8c4883d103a20fc40692050a26053c89f92bd253a20ec09192d9189a4a9e1ae8b2a989b4a9c9398b1b16a231345ad865d075a1c8c2e752d9a27e1bd419982af25620e5417482e7045a079c152801b25a7017407a52bd97ba2f346038491080a4af2966c513029e324462c8491080a44fc67192bd8dda19741d684b90856020c0bb921aa56319cc39b479b820e1e6c96c85130a6a05042a985170a3219c436084910c664b145ee8b2b06ba1fb23cdc1070f354a9e37892cc989b124458d820b16a11e6e28985530ce24b1428985530ce205044219189107a207429a87370dca4b4c626927317fe2f740dd84910f3549ce1ae883a8f37210c3cd883d103a03b425b818106ba2ffc27a8c12989b2d2c3ab8b5a820f14d408385a30aa249cc89f872f107e20f43b5880d0f66207444f92b10ae24a0496d92c50e6e1b543728c4d02464a9c94c92dd05522caa626d28106f6467c57c839104720a2c62692dd190628e495e8b2aa5bb4b7407684b9096e0eb465384f119c144c63419130989b313451552dd966a2c6c5a891d916b54b6e32286550ce6467c091913d0c661a0c5598ac115b6073c4ee52cda59a2caa953c72f254d467e15b919e989b313458d92bd86c2492a958c83d103a20fc9028c9119c6316424886ed0cba0eb425c85d301ca03b40e88b5d21db1bd488b41078a2615fc8768513020e048c96c872f0a2614d42a98671258a4ac43ab92bca5b314d495d8c90a5af1a3438a83d10bf543b6289857f020e43b40914107a27e0adc1bd81fd06a60d44322824d0e6e1b4c38c8107029a0cdc06c90f307a217ec27392d587fa18a2969c53519b232445ae8ced0922447e27a911ea1db144c29a911921d94b460ed86ef0ba14b363768b50a1db44fc41e872f258a1cdc37292a5259a4ac43ab8b5b21da323a966c72f1922338c5ae84910b7a4aae1548878a55318ec1a5526d8ae214d493652738ae249b6940926ca0ff0dec199838e89974b3429a8839099615f483f81452502145a83fc53517d2125c93644cb90721cbc29a88432312132c1b482ad028a2174444823d0e5e277433987370dca4aac83f8ac0899720f441388390afa15d45f480ff0e1a125c95484ca90730df493988390e6d4b3e191831aa59b048c965c71325930dfc347874ca58f1bf443c410786360e3c1c68107229d4b1637a873685730ae410352c386da08fc44452c1828a0d2295fc1db05a54af664792bb82824ae62488516a56f0eb42e9524f8562493c8b8529d855a0da494e4769880a1da295ad1c50ca54ace3ee86cca5632d2c8768c7aa55f1c54371514b8d1a452a956c6370a29206e25b881b104941fe248907ea5571b043808ae324f2304a954cbff09e6304a953cc2321da2c6a952c7070e0233b2951c0ff09e2132a943c2ad250d4a8627884b2a53f04a4085529d90861dac8c4889f111218d489e529b828a228c28b8635108143b6248870705521bc494c85150c6618dc876913ca5331c1c41e876b10f2227c317913ca52f1c2c0f9923310bf217c17f52958b7e1c2c43c529386d23052948c24d06a94a3e11d8864a0ff0514156907ea51b0ab439e528b80ce018c2885289a432132a8e1c48f23854a1e1548b0aa50b03fc8f1507f9146145c31c907ea507194413a5281892e1244632527f81fe1c3427791e2a4fb0ab41a2527b825e043a93cc23f114549de02f8063038149d630185de907318fc3228838a4e71b3c36a917d0e99)))) (q (q (ReplayFast.packedGroup 6 0x6c10a902d041217cc9a8932d208e176419180d101b6224c1288eb301b23df41fe84df271f055c7e9477d81b2055c7be4311a8324d42081c20f01a211a4172801b01b60ba437b81e704a20074a309053265a411c8208215205a0b0475980d91efa040c18890450efa06347e9477d841e517c26fc00f001201a4314941f017603243488d891c6e1df48254469a8c2414c234820f1a12137c1858717205a516c108900c89bf04b423480dd1a124e3c816821109be40329c7c20f271d518e0608092a8c311a406e8d09043a085c111900d205a4104185812d09bf0b6c38a810e88d3083c00d846920a6085c111902d27fe4102234c2c101a23acc0248045041e033400a8d0909be4d4437b84690c49137e16080d11d6603647be80db041e003c00486cf05d204b4a2f806909be3f4c05d914d034638da26fc12d031e511426f9050a8bf012402280cd002a11a603083f107f60ff41fb90492096413482384af01de1e143fc846928bb106c20f80951b11516e06e801b26a20b6c9985459841240b2a2bc19103163cec06c8f7ca8ab12bc1da9046a8a70e6c1f583b4a8a311b482986b70d32048aa27c7110afa1d3aa26c3d90781512e11b8068a89315fca23c68f0e261d32a22c189031a3cec9889044a88708541975441832250fe2258e36817301bc05c8094a87b10d404a543b81a20432a1cc3f90b62143aa1bc2150422410416e900ca86b01c4448541381a6504aa19c009001e01a2a18c007001a01a2a17c0d501e90b6e16f82db0dc550b602e80610a2150ae21e83b4a4d700e41cb926aa85308dc31254278d1a17f2a12c4770a0d508e03980750ca547ae28091eb06614cb61fb932ca76b08949da408d872e179c1e1406b80d6107c046429f8cd20a7aa10c0b90125507e01580c100d11df61ef80ab083e01ac3be8472873f0e7c1dd541d87aa01843fa846908360252a0dc5a3038150662ec82eea82f136c06e810ca82b03648cc5413826a03d2897c061225d077e10881c303bd44ee065913aa82300a41f091f0a81f0b849e6487f90fe34ac0ad8d34a81b1bd437981e8a81719cca04c6d10e6d501e139827701860252a02c5d11097212c42d53fb8c9e09dc9fd8274a807182464054018c0a314a9ffc30b04114ff6017802b04ed4fee2e085c726414fe61fa83b8a7ef04a406880f48fe70e5c3f953f58872025267ec025005233f29f9c00d009a02529f8c13b07de14429f7c8710fd20d229f6cc7302862f7a9f5c13101f54fa61a293e783024f963cc87eaa7c732143028c8a8fe712fc3f953e181a603e29efc6070c12332a9eed12d0f8d4f6e00a8094a7b31fe43c653d78dae1b74273844f09c94f561fe8624a7a718ec28d53d1846207a28bad175096d496e32e83ad24b50a7e14f86b4908b21143b953cf853208dc35953cd826603ea9a2c0c526894f2e11781e8a793089c10344038cba0e9c201842aa78f210c8c48344a3c30fc48f047778eee13e29e2c32f23d613f23f9c3e50b0a0f043f98470a7870f6c1cb84af078a13f49e0c80110654efe09784d707de14328f0c22b23c14ef61cd83b8a7771fe441953b98bf208229dbc41308cd4ed60e381e4a767030c0494281850240b29d8cd8305fa35229d7c1e905de08c42fe53ad857a092c1a853ab826203da7adc6011eb617ea9d4c5e3046217729d3cf751af6057c74d50078cea09da796d01d200e0bf479653a582924a429aec6e726b94e8e6d6902304ae41429d0c9d3157e076c53b539f9b4606bc0cd8d1f1ad24e7605d8076a32f1ab435386528dc31b848cb539b8ca2092c12690d6a6e30eb49b85399881211e48a5524f8e2a493a9c9c68727254e5e33292c48d7347bc35bc6b90c7e1ada9cac667090a1ac286cc12b021914a6370851f0a5243641ac539386fa1d329c8c3d125ae4e2c2758601233208ac9c7c01b04094e36096810ea32f14cc20c9196a7170f4438a84e0a71314a486f538780e20d528acc5c322b14e161038318a6b74d6c2e85383856a03541765381884a11b4358537f8c2a1a14358537d8a0a16e29bdc6870ecd4de639184b2a6ef15cc26453758aea13229b9d205107d4dc62e7842526df203c42a536d846207b29b5c3f707794da6154877aa6cf0abc3715365847a0d0a9b1c671258944061bb9100a6c30ac488b82e7026603d29afc66f04e54d7630585cea6b7212c44253598c0a173a878d0f119a14d5e91981f310c21f741815335891602fc235530da66a0ed2082c01b002a0414986535581aa4d2a0fac28103e94d4e8ac83d2a6a3037406d86e2889701bc05c80a0819f12bc06780ee8887112c3218442a69f10fc2188652a69b0af41258356a69704c407a5349825a08a4185833c83f30bf42f381f88be3008c058876289ab17c426a83d28d470fec24586a90d46194a0ecc1d907612016402879088d312bc1cb83ae88c7118c23453478196122a9a2c4390915490e3479242a68718fc3248446a6834d0427a84f314614d0651d84ef148d4cfe389874e8877190c3288272885f19cc37a8734863f10bc21d8652862f0c7c36d8316a67b08dc96a533b8242033c2628100a6732024435533785760ad419e533588ee1422999c0df0dc50b8e118801b01aa0b8c998c5d903d14cbe06980f49fbf3a240bb8fdea65b176c1dc532b80e20252994c07d02994c9e2eb83b8a64b) (ReplayFast.packedGroup 6 0x12bc08a8035004a011400a800905820ad40f180cf05d21e143fc91f10766028c20d9151012e04dc6c480ad1fa507ee06b90490206411c1f88eb3022a00d407e8025008a033400d81e905820ad406787810f0a1e243d491f10bf245842f285f5205a493408081fb0986027c18a45f98012028c8a881371fa602d405385dba09616962298e3681af3acc00e821501ae4134189946e864b02c48254313898a045400d8397095e0c3406782c103d217241d882e30fe90c36262878105c71ff41e040d7842a035c75983fd00360b8ca198511037e0c42171c2f101fa04ec16fc205249908561eb8103208d035e7598115006a009402280d7209a0ff40819047072e0b7c17184c720a20c3402587f1042a17241d884b1209e167c2834215803608540f4430d801e0024051806902723f4c05a80a72096115c71b42e3842e0ff401a8045019a003c00481010f1a47c405191fc85bf0e5c06684bd0625085e1fe8035008a033409d943309be028c25e9266842b0ad475980d7209a040c823839707fa0454066801b1a12079c10a91610bca18a43348685042e12f4263850720a2169435a4217820220141e24215856a0ff400a800f0012006c26f82df0c4a127c9574103803a4cb206bc01b003a51bc99d878b0f06045418680cf0b920b040f44049822a00d4022801507f60fdc82590470be250746c440458036083c02481031e76035c820821b04464034829821707e20ff41fb9049209a411c0228eb30bb60b0419281e90b920c32022c1031e76035c820822320a6085c1f8904907fa413426283f7208e0e5c10d900d042a40b40248045041e033400d8d0905c617cc10482f1062704043c688010781085e06b90410446414c10d900d042a40b40818f3b041e006c684821701a60b8c7be85f304120c4c0cf9044842f035c8208215205a083c00d8217040d0ca60ce8e36861b12bc1cb933b27b20ec210bc01d01ae410410d900d0446414c99690471d66085481681031e7601142f285f52092085c82685db098a0ca49e1421781ae410410d900d0446414c10a902d0036083c18685f32662040c79d8d09042e143409c8fd327761b8c07085f8a777040c79d80df0bf306247be421781ae410411190530436403400d820f03d2175499881e5042a40b40818f3b002a003c0048d09093e085c371827501be3df40c48fd3099b04e4a0f430d81ae0ad415dc6f505d1085e00d915f0be6081415d86e283b309a49a7809481af040c79d820f003a342418690490bf20b0415a821701ae3acc0ec82ed265a411c2ed904d0276137c1fe84cd0a2250cc82881bf05c306547e941d98bf20764107801b05be4034108938281af085c2fc82b503b2083c00d8d0901ae0b84a1b86e3205a17cc10445db898a011406787810ffa176a10bc1d90036085a9dcc01501254cde9dd84f88bf307640818f3b041e0cf409981371d660c4637b8fd2842f083c829821727050c3618693b91d6607640818f3b041e00241888fd3026e453499b85f9205a085c8299151017606a471b45f982063cec107801b1a1208242fc9464a7730764107801b1a1204cc06a833d286e4ee4816431182061bdc79d430d83b2083c186833d026e3f4c0818f3b05bb0c4416e5383840a40b2188d45706211bde0b594411b110c3636986cf1a120b6c37b900d0422087481691e120a50b760ca905083b3342416e900d042240b418682bb002a006c004800f003a087482981d90bea511424f86e30de647820ecd04905ba4034108902d061a087482982bb05e2040c79d8049008a083c0668015001e002400d801d1a1207641fe84df097a127c08086e30f1a4c9c400946b208d076682481d92099176e02483970781076606681031e760bc402284c502021e2c3fb878305ba4034108902d060a4114186821d20a60aec2ed9383208e0e5ca368049008a033c25781d8a707040c79d801d1a120fdc1dc85d728c9176e16e900d042240b4186821d20a6040c79d8045003a342416093830dee0b8475980cf208e0c3e1fb83b885bb0bc40818f3b008a033400e830f0e2e0c3438c902d042e414c26f904d288a412426281010f161e0c3fb85db05820b7475980cf28df4cb482345db8092083c00d81e90b92176c8238397076212bca36d3cd1d6551161f883d2861f0aec107801b1a120c3ca22940d0dc551ae1cb83c50bca081aa34c72309f951168298217205a0c148228103288a3ceaa33c15f1b12030419ac43d01290c3e15d81031e76083c00d8d09066a07a418785d928cb1b8ca22c0e1033e3df226fc13b28890cd668482e31d660bc400e82c105b60cd425080e1265a3df482384df209a51161fe850c89bf040c79d8045019a033c3c0878902024cec261904908d3067418ad0510623117471b430f9a120aec107801b03d2176437184a101c23df419c914d288a3f4a081c20f1a1211a4081904106160c3c81682170422414ca2d900c820711a40818d09042a086c111902d201a414c18a831088d3083c26f9041025a11a419e5461801e00241f991fea8bf106ca0cc0c10129137e0688eb301b23df426f812b271d137e1119053041e006c10a902d041217d4824801d0436403468485f326a250649969047072e0b042f280d11d66012402280cd09be413425780ef0f021ff41e284bd021d137e00e821b201a088c8298d09041e)) (q (ReplayFast.packedGroup 6 0xfa400a816b02de0c340f08d89209e0ffc0308334819f3cec00a810300c20fb41f5904b208e51741e181fb209a3acc25780350092414c1f48043004a011400d91f10ee21e143fb80cf07670ecc16085c90b9a07a480644cd806a009426784cd1fa5133e05a84ce899b00d401283c30eee16040e043c381620f0a081cf3b006a012482981fb209a0fa40218eb3099a12f40f08fd30206136482841e1804a011400a801d02ae05ac0b7830d1efa3624827904b03c20854267c5970eed040e26684bd1e76012475984df209e133c7be815f033a040a267cf3b003613dc82281a9099d13de9288365069e467c8a68205089e4934a28904a89bf012482981fb209a0fa40218eb3019a003c00d84ad02f23624a0f813720821ca427e882f05c31e2408082f1040a0b82266cf3b006a012482981fb209a0fa40218eb3004a011400a84cd0eea205426c9051089e11748258e3728ae06740d48fd31efa411426f904f02f216346c4945f08e1137e2d1852324a20df42bf44d9832a06840d58fd31efa133e9ce8e36899b028c18a9051034206ac7be832f80ee38da18ac44f08ba0c4682580ab1c6d04ee09d8394861b05ac0b78d89209e0b7e06293f483f73acc16f8fd303f61bdc75942df808601248298eb3004a01140078009003604e4023904b07ce0c3479d8035062241442d3831500d2028c05d87731c6e1f840d4914d20821c9419782f105bd0c5609c930886230c44824830d1e7600d40249053008e412c1f3813900863acc0128045098e0c541fa9047072e0f043fe84738ec617c41e1c0ab02050c56007800900d202ec0d58e3686230c3479d8139001e00241f78069017638dc18881ab20a10c461f78139099e169c284430d9d66078e06c8f7d011a03647be81390182058c82785ad0381010e75981151e7603647be8043011b057c6c4404787f2078a021ceb3022a3cec08f90410242413408e8fd30086011c089804920a60054007801b283e0fbc1fa83f92092411c825945f011a1ff4408869908e502361cb808d078640b42f293fe85c304ac09b924c85bb1aa431442db895e12b4823904f07ee50aa0efc2cd0661021e00a80a080d74d4426c850c809301ac8068eb3010e03ac07682db05ba36240af81791efa413c06c80e101be3cec02481df209a08262d681390a21077e0248035004a011400d801d1a1212bca2a904708660ee482585c90bae02c41f286e323e21dc43c687a303be40b42f9820905e21c6499d944520910b7600a800f0182025416e904d095e12b4823843d209d0b761fe84cc85b73f4c0ab816b1efa362406c94411e7509e606284392646224210ac4af28aa10f482340879d66085410b8f3b010e0c420f0c0a3016a4cac21c904a810f3acc10a82171e7601ac80682dd1efa0b846c48179209e021ca1981e105b641320f0c0c92096028c08a8035004a0114066801d07ca47c43c280ef059a41042ca8777097a130c26290512092168c29183d3070e22542bf40879d6601ac10a82171e760b846c48179209e045401a900d004a01140668139026e413482082e5059a03bc3c287a5010e07740f091fb00061724816827923c2412213cc3db0619021e0228087011647c4a0883e5208e412c21985af162e13dc58e427184e2191413c42e1822a403402280cd002a003c00d941f0182024c09c8137112209448269041059a03bc3c087850f121e948fd902d040a457c17885f52676412216ec2171e7604540228015001e057c0b18d89209e507c0608093012a10e4a338139026e094420d904b208e4134820905b059a033c3c287a50ff2077400183ae842f003c06c8f7d02ae057c7e98d890256507a10ac06107aa0fc41fd83fd07ee4124825904d208e048402480d71e7501261fe904d07ee411c1f89049072e0fec82583d5098a01243fe944c81af0094022801501b23df40af8d890896025471b841b05c101ae7598025008a0054007806b1e7603647be80d7042a3f4c095821705ba057c0b18d89209e507c060844b012a10e4a3383f11c6e106c825904720920b86055926a85bb04ac00e932d208e12bc258904d209e0ff416dc5ad0a21085e6848121023e4134820945b09b2137a10aceb300d607ee3be8f3a820750fc6c440d780d63cec1ea82152092040c82383e107be4134825812f09ae50cc240850880d7035c82483f10206411c03583e107be4134825844f20a20b840f1c139019250ca035c0d72092040c82383f11d66045401a8025008a003c00d801d03c613540fd805d01461dd43bf821705ba3f4ca0f80c9017636248258e3700d609440f281e7056a459210bc015001e002400d8d09042e137c178849f05b60cf20fdc00922a204e416e8fd283c7035c8248103208e0fc4759801b209a12bc0fd85c903c6079418a90410bb217542e484af07e2045401a8025008a033400a801d1a1217e41d987f50fee1fc43c488310ee21e1c06785db04d202549a984bd02020c9c27e45db9b1202c405285da8bf300d40228015083602546c4841f2096113c22990511c6e161c26180a50eed17662578115006a0094022800f0146012c3f885d907650c562e483f1022a00d40128045001e17e402587f10766106c18a85d986220174a0f80c91b12107c8254315802a00248a88095026e36240b58fd283c707ec2ec85c91d66035c8248103208e) (q (ReplayFast.packedGroup 6 0x25c0f086cf18ce1ca4820822f201a17842e68c60812f01b482680b51e760344759800104520894820900d05ca1ca41668b3680db000c0359048808f02d479d80db01ba00040318067003a011c825806d20a60fa41f1904d208e135c986406d803a02d479d80dd01b6011c82581f901a23acc06c8f7d0002017c02280cd002a08ac1188237205a403482082cd00d6413410b80ef0f0a1e948fd825102be0f846c49047086a025a035c0b5277e3cea001c0b51e7600040318067003a342400183db07ae0f74826904720a64c9c035400383f202d479d80d11d6603647be800100be0054001902d044a055c0b1815f1fa6413c6c4946704f2411c82580d7095e078c82640038002017c00a8003009100e605a8f3b01a23acc06c8f7d02be07646c44003816a3cec01c81f901a23acc012804500da000c1e087fd0ec6029c0558fd3209602d479d80d11d6603647be800100c6017c0b180ce80db00e40fc80b51e760344759802501b23df4000805f008a005403683c70782179c1cb9053208e08c411b900d208202943b987a703f60232052c00100be005405580a505c101b605a8f3b01b23df4036803903f2034475980250002017c02280cd002a1ffc3fe87610ec60e5c05580a5208e0b86825943d1b1107e605a8f3b01a23acc06c8f7d0002018c02f8067002a0484826850d09a6414405080df834a38da05ac00100c6019c05a84bd01be046c0fa40df816a12f4000806300ce037c0fac50d20990786a1383d281c3038499940df816a00d402284c509864124828831508ba113c71b904b07ca037c7be80d31d6600943ba881501a63acc000806300be515c0f08fd281bf02d42619051098a412422e8328816b02d47e980df03ea4102080c0a51b11037e0fc904d0236037c05a8fd301fa000402280cd06460b8c08082e1249a49dc7be822504561604069900d20a63acc1f48729042e0b348f542e38f1e0b8c3c888370fc207e4826811b01be02d47e99051008a1c9c2c3833109f60b0410b93eb1d650b8e06f80b51fa60004031805f06490b860ce81a11c6e115c82842178002019c00e84af095a5154170904683f302d47e980df0b6249dc00041f5a29a0004114902d045e40340e1823720a6037c02282fd042e1e3c3d681f903ea16948244217819a040408a819f1d66034c7be40df816a3f4c82580df022a0464759904101a63df40cf914c81bf037c10b8eb284d309a4329421781a6085c7be41d98002017c00a8d0902c6024c0ec904e83f70b348fd82510125037e1e182171efa038406f81fa842f000402f8015033a01220fdc0e5004a02d47e9803501fa0004031805f008a007407180470eea20540818e37035641440f0d41b209e07840bc8d8883c3017c99592770836160423841038002017c04340b58002017c0c48f7d28ae0cba021c31f0129000602180d301a23df479d800103123f4a051c3ef00d1011e1ea83e707b2414c8248d0907be0f9482380a32099000602181310002011ca1940a3a64e1354371404781a63df40688f3b01760ca2000c001209a0184021813101a23cec0698f7d0382169c0d090508003010c0688f3b01a63df40009049034211a2000c04301a23cec08d83d5008e412c066801b098a040c82383f720a602d400083b101a23cec08d83d5014502d602180472096040c82383f720a6034479d84c502360f540308035008a005405a882f0be2362419a904f0b1a0782081c0d11e7613141ea839705c600a40688f3b0236028e01a804508e5011e021813101a23cec01a8045001e002402380c928c24134034904702360f541fd83ed0052414c82484c5072e02d43fa8763014612ac067d04f0b5e070205ac04301a23cec066801b0ffa1e2418983c4814700541d7841b012a02246c44043802a3acc06780d91efa02d40fd904d008612bc82384ad28ce413a024c0a11c6d010e05a80a3019e03647be804920a607ec82683e900863acc0128045019a005400d821702be058c0308d89209e50642258335083638dc823803323e21dc43c287f7076603ba05ac0cf01b202b67be938f1d65028e06781fb209a3acc00e8103095e12b4823904f01463f4c05a80ad209636241f982148147028c00a812b28c20cd41884103819e3acc10b81030786412a081c065061a412406780d91efa012482981fb209a0fa40218eb3008a005400d83f3208e0e5c0af8d89283a1ff426683c50bce040c81682f10616410439493c4899b07ec826830d2092028c25f905108ae38dc0538fd3064b16a40e04311864a3622186c0cf01b23df4759815f042e362422583ed06210b86219904e820717942f39458819f3cec01a804920a607ec82683e900863acc0128045019a006c0679049098a040c7e9830d208e0b84051876307631ff43c483c7062704042f382f127050c360fd904d098a012482983e900863acc2578397062640342e683b10fee20c4a3442e18092414c0fd904d07d2010c7598045002a0074170904b28c20fcc09b90410e5250f46c48179209e16bc219945509160edc27e86910b92184c41a42e18092414c0fd904d00863acc00a830d00ca0b846c4833509be413a170c04920a607ec826803507d2010c02280cd00360b842f8430d806a0fa40128045002a1334256904f066a362405891f1106607042c081e18e4613fa081d053209a) (ReplayFast.packedGroup 6 0x6400e814aa667102422353318d9221c2933c53d24cd4aae38092aaa65b022c3308260a347468c98453279da636ac0b58fe6a6433f647b081a11e29389e79181ab1c4d3c960bb81791fcd38a67148f250356400a98fce5d1d2606ac6ed4d479aea34740d58d46a62f05847b15315833237c2370d39b0dc20d5a988c6d90a653ae675c8f8302be3642986c5bf0ef5499e37683ad24ce4c2624892a2a4c748144069262a5d705b40b88d42a547101428d529ba846025294cd40700e209da8c9c53d232549ae3bd884ca4cf4dcc2e952618186026a8e8c63f0c9211021cec39d0775464e37686570c1612441d684050b9e4dcc28d4fd79fae49840b79266a2c345848e883b488e300648c9404b8096205c2385267a4c2058c7b052619cde05747414fd79fae3ae40ab8f82a49b08a410352318552458a868c53f09e24342908d1a30a3547fe325864f0ca248428fec5490a7e30fa8fdcf5b0c920e8a8f8c2e927ee45b22f9c0ed16b9177e9da85f30bbd45ae8b59199a33213aa8e8d16100ce0fdc8e851eb840e0c5a8e8c1e50bbd459632d8260a2c71cbc248887686b34e6c3708358a2c3178c9d481e4a2bf199c3448409248a118403784d7088933d667a90dd1a0918f6202863d10e2462441f90e8a2771bd495892f70fda4212880c76b0a3143760388098a10b0ac484280d3222e4c7c174508585624d840f38063045e03d41745081853a416e33486b48fb308fc15681f305fe0a0c8bb87d8825304b4087812905d141261568145092e44dc93e5047984a022c51d50078df61c1c5c54d0985161ada251c4a3082e14b2630c6890ada119a449c669048e09ca42fc7ed269921760f992310eed20de11f8681103520ce332920910631b3c39b481b8e624fba40ac2370c5120165ee814318e12006332867314711ffe32e85bd03b608ec1b088650f5e43d23fec1f310be1fe630392328fef091c8bd47f58cd2104c8e847f18cea401c99082748fdb005c00d814c8f5b19f43418c908f531cec39c863f0f4f1b3c3a647a58cba197c50f47918cba195c611478fa5621b3c339868723ca0a742d086b48f1b1cb4341823f06de21c43f4883f06961b2c28d473386b61cca3c5c017048a501a3c4c08b06c235ea3c3c09900e64e1a3c2c673048e142a3c1cb23080a2c423c0c6570c0a50143bb4489890e12223bfc56718e11df638581f310be1dde30292328eeb0aac1ae921e8ee70aac1ad93648ec31bbc3f487e7240a1f2c2e8872505a51cce155823d06861fa43f387b30f961bbc0ed924b05a60a2c37bc32307191abe305940283c70f840f146a98a8a206a309c70d254517e639692988beb151c86e44338cda10ca06bc56901ad041602b81048be31c2c9ab451f8a3e4e222f7c70d25d5179e2b3929a8bc3159c3f6420b8dda082a2edd085210117661128892899b0ab426641f9807a07e2077c33301dd175e33493ce820f155408345d587ea143216dc3fb05b5169611893308b2f04e4a1c458d825250ea27ec65726b913ee32093fa89f3198c9bf44f78e2e1cca055c0ab262d137e05b9314825b04b498841ff8ada07fa26cc73110b901be037942089af0fac9de44d5838e4982267c02f22c5133611e836b068512f63f5876b0a35129637a92b088e7514c2fd44338c2a4dfc21985dc88d31bcc27443c7878e195c32f865d18f628d460e8453853a48da21ad19506910f66895874487af13a463d43c7a27e31da1e2c7170c010f0e1fe8510878308b40f243b387f61abc1d8c2350c510ebe43b87d505fd0cbe099832e866b031404d433187f21432197d40f285d0ca625f858506524f0427c4329897e0f02192c64308cd0c56061806a862702f403b4311802e17bca11430d81920702185c0c508724caa171c139038101fe11a913a80fb01fc03e865285c3032424542db8d5e40fa13cd1b7040d085e34484090cce194a10ad3dd05a907ee86b8147004107e609591fe83eb0ab418191f70685078e99b83ae83c31c4490441d98cce4914081c0bd220503be15782e681bf19f414240dd8e721cec37a886881af44043d088a12279011e0238440819f0adc1bd8af8819b129429640b58cae4d62053c49d0af214b2052c33322d9025e36a831a811b0d741a2406d818201ae03880928093199c11a86af23961102023c6750126110a022c12d060e042a01cd1f1106613fa001c3b528a60e7423040018002019c0318003097a07d405a8f3b01a23acc06c8f7d0002019c00e8045007212b48278215011901161ed8047209100e60018039209212fc82880b51e76034475980d91efa00040ab81631fa6413c2d192768073000c25e81f9016a3cec0688eb3004a03647be800100ce0114066801d07a61a3402481031c6e00cc8f8815700721e147e9900d01de0b340d1914d20810126000805f002a01ac82580ab009101ae2298e37016a3cec18a905101b206947be400383f202d479d80d11d66000406680032092011c0369053046208dc035900d20824134166809701de1e1c41b872709f9025e036905300064124035904d016a3cec0688eb301b23df400e82db011901b60369047016a3cec0688eb301b23df4000805f002a058c0af904f066a3622036c003209202d479d80d91efa01b426e90510206037a036c06d209a02d479d80d11d6612bc1d28603000641240008067003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd43f487e7240a20743e583a109761ca416a47e381da0aac37481db05b21f8c3e355078a9e14d433292c50dd227b458b823d1a121fa48844d0981160eb432f9205101a1ecc1d0842d265a180c2368d08996752a42e48cb50cca4b1459d80ed19662fbc8cf92ed019e092c9f08a4b2a0b07aca81c1db06c23a6a659ccb50dd252a433292c5167603b41ae8cb314960a74a77d4e3246e154a659c2ab047a197c0ed82d90f9a48143d985d1299a492c3018cb30516488237bd4a90b9253bc37b950319b220e45ff5503a972199460192c506f6033c88e950194ba153ca5346f78dd21bdca6c8cd88def52e433292c5169e0aac1ae80ed0b92538c2a78c49294e297414e92b715b2213442b823f225a1f441a182d506ca1bdaa7fc6f3231d53f625d872705a953ee076813f221253e69f28184a9ef1bfc8fc54ef997252e465a44cb85561ba41b7887d0fce20743e582d505b21c9c0e884cb097552a6a7b94f908d253bc2a794a919962fec620866503fa0dec0678279296629545a38ad301160d841bc8da2a953170437984e917fe31141bd80cf04f244443c38a5916963284283808b06c252a2888c49d222153e6a7b86e908d253bc29a854f227e332c62084e90dea2d1c07682ab06ba04fc1b883450fce1fac3e5879905b206140e88083011621ec52a51f98dd2123c278877b23f153de89f8ccf2972332aa7ac56724d24bf2a79c56725fa44ae8958516a9e30dec88e54efa4aa538c6654469996a11a465854ed8ce61cea195c35b06554de632f9378a9d7196c32c8a248a2b21e441e8514a9d31d5465a52b78cba4adc1d081d10c0645fc359537985560d6c3b981db0ec1183e1d6937907410cae155823d0df61cb42de865f03b621ac36692050f661f448c492d12496098c16983430c1e1834057832b06de1f0aa73d13f199d539637a8738a9c7199439d54e18ef621349df910b1891537e1a494dda25a21329c3c1450e624b0c9ab87e7270e1472a6dc6890d6544e66899138a9b31c4ca3b54d789221ba415594c501da1c6c38e84b729ab4fd416a54c5892203b437482ab02860d74a62851b0c7618dc89b8348a9a7192c13a54d183a221eaa64cbc706de2aba13cc887056e532419991710d9e1c5c9d68353210a1914174827927ee0c5aa67c66904e94a3e202928ea99b181c96850b186f242c22f6c67f0bd9532e9d68206a993033c15b85d98666029418c93f70bb1531e27293f109d5531615586e9107a210c3b5881d0f96462425b82d506921c7c31c886ca987195c43848378b7e20daa60c0c7297f089c15254bda53a2b52a5dccb50bd632caa5cc71306fe482294ec36d253952de04c90dd00ea14c2a5acbad29622ea2a59c33524c21ad2a58c57926f552be33287348fbb0c043ee882ca8230ab42f7848f28222092a56c49d0af214caa55c0a70c9251aaa54c4f11b51529e6248ccf22822d3aa52c49d0e324d9aa51c02f005a0bb29b3c6f526cd52862bd874ea93f04f487d549d8aa64952a4dc3d10e2a1a347ad549987a23d6aa4bc4f11b9511ce342847290cf16fc34081f310cd525633286730eaa2962a49c61525ad17762b191d888e7185423985dca92315a464a548f8c061caa9c0c65d075a1014343866523ca155442c883f240a20349c083a087e74dac1de83f30d614e063019380a91b153c885548b8eaa2d2a956d1b32559522683a93cd1db9504639887e52821521e56a860b15a5521638b9206a86711e4a199332844b0894103526d8b821bcc93642c5858a21e2a41c28b246d52060a0912b257151fe3aa8cb883b3076491b547d8292051c8c1547b8e2251e62bc874ea8ef15ec8d35475960a4aac5b3547389e22902a38c6f5231d51be3019206a8db4f743ba546b8af21d9aa08d41110ed4cce3338479266551a68ca92b8a8cf11e4a32c409088951861f983bca8bf0eb49e7527583a21bcc93a545d82ee354aa2dc5bd22c54da63809368a8b31a2c2fd5457a10e4234a2ac3f507795146379866b0bc54dfe248937ea89b00c401785e2a883155428a543f8dd20eb492c93bea87b02ec881420b8922082a9acc48f26b150ee4068424a58f16fc96354398c0e3152a1bc6dd042d50ce0378464a857508c04c542180be1892a0fd4530bb9193632686e2a6634cc41a4541d8286146aa08c6390d920d0aa03c4130a5d13062608878a80b03b448c53c3a25a42d424881432785500e01f80410c014ffe0f9886e8bd719e430486fd0bd54fee90293bea7b701749ed40d581aa03e29fac8210f9d1a4e1d686ed0b7a101429e8659240a203443883a10d2610929f7d36f279d4f66259882110d917662ec82e4a79f14f497153c5a3661f949e1c51b0c760d1a950c48f25414d963749364a78318ec1a453bf875a13f20a9c15910fd0006000815702d63df46c4807102a54ef60a193089fc33f840b58ecca77701940318628a5bf4c2496f8184a4af495c25c4435886a4c229d4d357271f1f9c9c4c51b270f18dc43c53838922050c9bfd35726114d962df86fd22c5468e248867d047e1cc432c930923461afc3649356a6bb1a2c38785fca6b313c425b53578e6220f44218879231218e41a553098a7a4c228a2c1452289468e29e840523454d4e2ba874ea6a3401471681ab1e514cee321865104ed4396017802b04e112f624881450a7a101425e90e4a66f) (ReplayFast.packedGroup 6 0xcdc19c94cb25ae0f441e184e6a3e332cc195856723e153ce3aa8bfea3e32b2c65986fb065647c43b5889f25fa2a7a8f8c53f257532ce56591f1044a511c65951f195961c648f894e701da53cc8cf8839019e0adc126824b135226ac52e849f24da52f466754f39596513c60154e7960a20e45a751f1855e1bd419991f0a9931a0c2b381410df644ae8958744a2e345c432292c4a97b0d4c9d693e12a0952962b3851695970cac3978513067e2b2ca528507028614fca64837f29795326195853f028652942838acb067e1cbc2899447297b52f437d94c5166613c42b1814f0afe3ee2a5ec53f0e5e32945a786ff29895296565832b09221cbc0a1853f294a0dfca7386fb298a53cc53d54a5865614fc565872f294a539c37d94c5299252f45a554d78a7e050c24893bd0a2e4cc458b54c995960caca52875529cd52f628994e30aa6050c19f8513029e0dc47c9835f08a627b2a52c32b0a7e050c38c8acb067e124439785130dd252e4a64874f112a17240a785550c42145c41e8843231252f43058fa929fa535ca5254fd86ba0d049638b48a97b2d2c1ae94bca9cf14fc3978b4f29a30d74a6b54c9865614fc0a18719159612443a785550a2e210c8c4913f2941529694e8a7aa9432b4c5a3836d0ee951e643c876b0c6e146a565c33f0656144c37a8acb0a0e13a4112837f029e15fc0a194790eaa328427885631f7151e6289857f0a0e329492bc4f10aca3ee2174c1310381089615786f506660ba49fb822505cd2b2e37a82af0e322b2c2e4833305ce47c492b831d094a133a998c55522bf11e48af5257855e4fdc18382e895971bd456584e90eaa44fc6654acb8e321bd4157833323e20dfca73499f86be08f432d93308def17245f28b33233e4bb406780ed04964f84a828a4086570cac3aa94790dee267c56594d91967300c067925695970abc37a833304f20ba460193f70e260dfc18d499fa8f22b2c2de86e90e6252944cf836506fe32945a78775091e1bfc1559136933f52941958acb0c16172437b869129420aac076835d1966267aa50c6f7169e1c4ca5054a5a8f20cac565860b0cae1ba415786f506660ba417380e527ee07442e88855104208941bf8ca5091e13c425b85350e71089619980a5062e1c5c0e3c1c7044951e619587551596172437b94c9294a51e46018b4f233e4bb406780ed04964f84a828a5ca9930cac56585c90dee51e4a528b4f01da0d74155899f8dd2195c305885314ba19cc39d85350a9e31249df83ad133d529638c82af0dea0ccca5282e905ce502c9fb84cf063952a632b828f25a244e6909924a95971bdc19591390ce6033c89f8bfb2952141c64f84f115960dfc38987a9258a1d3c5a3852306ba04fc7cd54a9a27e1bdc1958acb28f31c641bf9478a8ff1dd4599543380e2506289cd139227e29545fd883906f64bb413c8ccf27c22b4c5a380ed06c20de476552578a0e2d3c6018a5d194a03b41b092ed09e24f84768427986f609e289cc6f70656495c89f8a55168e0d7c11e82ab15961cc4374837f112a51ec5698cc90a0e327c1b686fd091e13c489c525786560abc37a833305d20b9c9fb913f099e0c5c1bf8acb8eaa333a37bc6f719622b2c5f7919f06f64bb4067827904964f845258b3b231707ac8834acb86561bdc658860b0d222b2c59d80ed06ba51fc659c37f112a188476b93cd27d60e3a565c4a506561bdc658860b0cae1ba4525835f15962cec07682ab10a7076c968885305b12b2e15786f506660ba417393f7099e0c74389947e8def0caca3f866b0de6170441c837f0e262fbc9628acb167603b40a7813f06da035473a432b8dd252a42e486f70df632cc195918b0ce6033c5ff84e929c60a7436786d30dea14d42a78b05178e2a7c07683ad256e213442a90e3104212e425d848f09da2f9497e85550e461c9c27084e509ae0f241e891351dd650a4760518b8656462c92b8bff14b231141bd827927bb45045a552578cca4b142e4925701da4f748cf81fd06f64bb412583f327c207aca818a2513b20eb41bc8ed8a7bb284c8a08bc6a4af199496285c9160a27b458b81fd06f60eb404583f3296629ec1bc8db0a3170cac2e4899d17fe29648cf837b04f2092c5a592dd15aa07ac1b0837920392676332918a8e531a2423c943309ae1102195c6e9065619cc394899d169603b41ae82ab2316311456a836f10fa1fa43f392050f960e8439282d4933b502c15786f5066610bc07794a505d214d42a781d11942039462292e5091e0eb492b4729a81619cc37d872d0b7a1ba414e84e929c64b14369854f0e520d7458b8a7b0cba4adc1b78683047e213443290e308021d142aa8689248e14cc32986b3265609142d2887a8e531ba437d8673053a4b14a71854f09d21b4c29a872d0b7a1ca407682ab23f24f744ce8c2aa7bb0aac14e86e9075a4adc4cfc85510ae20843e894fc933b0aac19f8aaf299221f43f387cb248e43ec16c932b29a11ca639685bd162e29ec32e92b706de1a0c11f884d21c644b44328745068e10042aa813d0a650cae3748729133e267452c835f27ba2d2c076832b22821f8c2468c45027a10342a78530a7bb0abc37a833305ce0744447918f18891ca639494e28fc70aac11e81db06924f7416c47298cca4b14394835d06be27b2394c54f0a6a1ba4a8380ed05561f8c51283ad06e2)) (q (ReplayFast.packedGroup 6 0x10cc0f0828519b232d444a947b0c4233442838ca127be13c41b490b28ea349ac9df443383c203843a88755227e078414286fb086632d43988ccb133a296425285df1695267624882ad0dd21cc437d85bd10f21f9c17d443383c2038421987518eaa2ea2399c49d255d17fe206854f237e463a219d13f03c20a141b5875508662964339940b258a4ac45a586cf064e0d740769069065e3b2a219c1e1050a0dac3aa8ccb0dd21ccc17d835f16961fa4a389205188a0e841d6872328ad0c866658c451596334217dc35f09990786142873101c2199496282fb086607841908bad15e62e9c5cc92090dfa17fa190d13f050a1c040f080e121560bec33286910e621ba43a8899d24120c842ffc6cf0bfe1cd24cec1e108660a143988cb28ea30ab433292c50e622d2459d8491252a20f4a6b41e188660bec33292c50d220a1439880e1133a07845bc8af3174e52d42a482ab0b7e1bf45c880ed23f1078689f81e0899742c43f341e1850a1c04219899d01c242ac33292c5090607841b492f28867038433292c5050a1cc437d843309961d4457944cba27e0a141b584330df6038485582fb1a220ab433292c516922cec5a3936510b61fe453d443381c242ac17d8665258a0a14374843315e62e9c50082ab06b603b4a0a8ba50de6495429a84cb15195056303865f10a54bce14280e121560bec33292c51a2248c62838b3316922d1c91884f10c0e4dac8594433a27e10ca858c7cb25e510ce14286fb06d6038485582fb1a2210ca855c665258a0a741c8838d026e0cf42ebc22f22fe175a688c327055a34446648a5515a61dcc689c1f30fce1f5c17f4d11864e0ab49bc8a5794ae1ff44ec4433933a0bec33292c516922d1c58b860715962134411923314f50bee33292c5050a1cc4070889505f62eb45a78701086632ce65c85df8a7e5312219c0e1112a0bec5d686850cca4b1414284330a0e3294278899d0bbe312466783f3075a4f4c8554433912a19949628715133a10cc2398483a94e297217dc665258a0a1439880e10df60bec57984830ea32e64a7185ff8a6a53122eec29d256d120e14280e10cca4b1417d8af305561bec39884830a0e2e4427894e30a6a0d740768d1123f1120e33292c515e61c54546836f133a10cc2398a0126f22e92219c49d0d0a0a7484094e3072211f4104857727150bee2ff82fb0de64954219855285f70bec2ff9333050a0dac15686fb0d0a199496287310dd2344c3a888790fce32cc3b990b108fa120c23c85dd25620a748728391071a1b3c09b85d7280601a22eeca551482177451250b1a666199484086b10c0642c2999c491091e3252858c28506d6344c19382ad0df642c43a84d138a0e16f468984f1193d42c639886e922c621e444287e70e561dcca394cb38a0e1bec5998b3b14f632cc2b1868311361d122ffc2fb0d0a170c33292c50826194c11c90b12666177e379861508e64ac42ef941f0bfd4cce283828506d60ab437d8665258a1cc437483f324624ccc3f487e7240a32cc6158c9f075a0e8439190aaa6670a141ae87bca463141c5998b17168e13c41d690aaa163153c23c92372666420415181f085f7505438a828506d61bec34285c301c21ba41e886011eb6073410b82fa986b093c414c01b02951d4614282ad0df6199496287310dd22cec65883270b7a0d7437bc0ed0ef642c217dc6f7186a053c2a9813f0a923e92142c0e10dd22d9c38082850e7e22545fe947517fe18249188be509e2522417d8751153e18fc91992c51012539c44583270e550bee24785bf01c22d9c38086e90aaa15ec3098bef10522094404916305f617aaa44c6e901c22d9c3808285112a2ff4a3a8bff0c1248c45f284f10a0e1cfc85986210cd64b14a73832701da5222918c89517fa16fc39f947b0e222fbc3a68a9f0c7e48cc962885b2462539aa3ac8330509284e1bb8b66850b03845b38c0306ee300c14294f2875f04bc1e142859806199496283af17de12440708b67160a0aa4193872d0e021ba42b385f92a0e0a2c14e8a9f14261a0c97e823b113a226c8bb87d728ea0a141808637033a1472a83c567092217e442c9237178d0ebe1d78bfd153e53f60708b670cca4b1458282a9064e1c043fe913f17f50ebe0708b670cca4b1458282a9064e1cb438086e90d0a50542838be5091e13c46898877075e22140f7872b0c0617f4a64c6cf09d150560708a7e88e71994379847294ff12742bb8a7f21f54f4e1b38ad8a1ab11e486a52198e0207cc919872505fd204e26c8813246532ce3748cb2864332d40f091d30a0e32542aa8320a3e3050c8f4d3d30695478e9f080f9057e0d4a8b3c60323ad42c63e382d499ff03fc2b2814123c6459c28b4cb3891e13c4689887895971ba48f44a7f8e2a0f449c5941509d51bde2b3832b86d20ab43988491028a0b1428e863b0c6e44dc4444321855a13c424787010dd20da43098d1324310b161b482ad028a4d5a070c32b09222b2c29f80e106ca0dec1bf8a9f2992300a070d1f1233e191441891f104f24bb49f0813d233e193c15b80cf064232cc37d873f065614fc56584910a261ba444b857f26524ed407086f3216203b416285630dee29fa162c72f0a2e33fc7538ed5058a20f2858c5130e7e15fc2838b3314f613c42b190b086430cac28991f1233e4bb415b871926520424250831b0642) (q (ReplayFast.packedGroup 6 0x53f419382a901fe2ff418084c90fb6155441585ee877f07841b286e9153e29ec56387310eea123c95587e6865f1c041df832f0cca19c48f494e8865f44fc1df86e9065e4b143aa873b196a2d2c29a849102820aa43a9432fa55e07841df885f0e5a1c041b280e109d2538c96286cf0da214d42a98885111a0aa4076899d0b7a47e41978247053a4c0c3f882730616169435b432f85520c9c0f5832f14ae3eec520432f86c2540c0ed832f202d267656991691961223659d916914f522163748701255e0efca718535113622643e5888d110a0c9c07682d705aa07441b082851496516c52a488d913246cc1548b3b0282159c95c48859676516c5a343bfa55e0efc332866b0ce2221444694950eaa4f74665488d8eaa3112442c6650cd619c433986450c821cfc37486f50562476c1ab809901a642140e8801f07761d5439c8ad51996311444281070a4a0eb442592e50dc6370487888570e2a15a43da888c877f44fc1df488d99422b1c6158a4129d608ec147808b04bd0efe1df81e10e7e1cb4380836501c22234962948b064e03b43aa873b15aa332c29a85bd0ffa47e48788a7f194122361df82a9258a522a399c5c30e650efe95781e10e020d9407084e929c64b1489f86cf0da21b4c29a854f077e289458b8327111a276452b8247053a4c0c890830b133a4caa4ecc685169229fc4ec92fd0ad229025a4d3030a4e456a446c0ed064e1c040f083650dd20d8416a87cd0f8e1f3c40487d310420bfc18089ed03de03f45a486830e8a155444692190c061c8c90384bb19920eb4621488d85aa1f44446872b09da139464f8c2b0cba214a5a4caaf22822b4a58bc70101c229ec5a38b1725fa212c2aa856916921a249c88b32944b4abc27486cf227e078438083650dd2227444d92050f961f5c680832701da0b5c17f82d503a207bc1b0828503c20d943748a2514aa295ca3783a09a03226c3eb889d1012481438081e106ca1ba453d8b47162e4c4490c83a116921c94680920694af1c0452b8a54877f1c0407082a914f62d1c58b865d075a212c5a48685077e29fc5994811892a02dc203875f102211d2265c32706ba132a998c2ad167629ec24881430a7e4ea426c53118c0607841b286e90ff61f5c8d483a124322d1c30a8b48a5e70c9c1ae80ed28da0b528dfd1bf0e694abe39f81e101c20e0a94ac327250b03b41ae82d4a46308fc15687010dd2123c43c87e709b20d0c0b4816123f147a68f4875529ea31128f4c75515a945a62b392fc877f13c42b483be90971fe44258aca9f771a147dd460f8dd2183a800c70109e215949424fbb8e2a5262162c2ad0e5e05141628ed9a71e47a26d8c57b08264c44a3b4d118cd21aca680c1ef05fd224e156813d239e1364680913688d31f2c16941e181c207842348839175a1d545d490ab09d245c489f8a010daa2bcc4498ba4974f0d840458d3493db1ba49ac499d8d6e0184a10446983c220e42344877a46e11e418984648a1708cc8b4446983c21e142348877169e078452e91e301da0d84765837315b10bb602e82a481a70ac417680d326c111a60f093ad0e0221dc8f187550f0a447489f81eb174e1994274850b0daa192c1a9899d06ea11a486e83f313da325452a8a2501da0eb476c49ed93da2d1c58b83ad011636c2234d1e3275a07ac5d384e90daa0d4c09e85350a9e11a4248868306ea344499887449a2322648d98cd1a662145a64ac0ed06c23b2a5d3cb4b14b2441c665499d94f627644498ad288d32cec2348a4b112703b4a5e4885811629623a9c5670ea521de8b881e08ea717e428b4433857e051c1a94341826e0702195c51109cd0a1614e889283c30384142873108660cac5d68895174e1bf40f08b990a7e531457992c522321ea20f0d13f065603842198bad28f62e44278848f0a0e07845d48895174e182437e85bf050a1cc43748ba50c4242cc1a0877b109a4efc5bc854f0ea50d061a090a6865744fc14282ad0e0210cc0f086e910ee0cac283899d199e332c64f889509e2188466493df26ca42cc42d88851f7617aa4cec32b10ee124414282ad0e0210cc0f087310dd216f48b188790ef6216c442883d109a267444a8cd10ce21ea439b85350d9e1d3c2aa8c9499a3188428387010dd20c8430593bf1856310c27885eb1f7642ca4cec491055a1ba439887010b7a21e43f3899c865721dc3808433050a1ba46688ccf0e221d3c2aa832a99a321dc2488285055a1c0421987310dd216f443c87e7107a2674388874f0aaa14fc64ac1430a2d26760a184d915b121de14282ad0e0210cc0f087310dd2267466885071a2232e46589333192a22542de860b10ee13c4310885b110a42cca5d8fbb85e61caa688cd110a9e14d46688507050a0ab4380843303c21cc49188ccf193e22542788621199216fc9ef91f9214e05b40bb81612002373ca198fbaa46334442a7853519a2267414284330c1642c444a836903c218842838285212642cc278835d06be48c42528a40a16332946248fa9891e13c4a1f4d1199a2267414282ad0e0210cc39886e90f52333c65285bd091e5382668c99d086607841428cd1197232c444a860b0c42053c1b4813f1f5133464ce8285086651ec6678cd10a9e31249df884d225a2b64a4f84d899a351ec21987390e761bd43398671090532ce11e8c4906be4efca6e8342933b) (ReplayFast.packedGroup 6 0xd74592421583a61d5410a92a70eaa074c10a84030ce61cec2a6905706d61c0415686e906ba2c6c9c18b4088070d7c1ae89f0842b074c10a835d29c6153429a9057227e2c8c3c18b11164e050c32e85bd0f1a29da10ac1d30eaa0dac38082ad042a0d7417dd4e30a9a14d427486e520ae44fc39882fb0b7a1774201849110f220f48f84403a9c6153441589ea85f72cf49c18b18842b0d7c0e9cad9042a1bd496292b109d21ce429a86710caa44fc3aa836b0e020ab40e98a61149e28ac57988010dce4dfa0e9c755099a1fac3b581d318e21d0461141d38dd213343f5876b0fce1c041568731155e1ba426687e7103a1fa440692050eaa1d5c61d898f1976264c1d6888f05f6022c1d0860f03a6100c215842d0c1a204210acad90eaa1d5c10a84bd014e31eca71855308a628d225ec21515b244fc3aa836b055a415c25e83270dd62904400873b0a6a1dd43f387eb0f961dac16987a5067e31c46118805080a1dfc28c47a583a2292c51b8a1f146616f43d2840502861e349d04a4b853a09c48bf8b78948312f4525836b0ee912f610a8755097a27a44158b2a897b415c10a8ad9227e1d541b58701055a1cc437484bd148217763f487e7240a21e4248913f13d62c5459e8b410ce6177210ad13f0eae0ab42668b47099a1fac3b58ad9227e0ab482b821514f62b5460f874118d92b562668a4b8fce1f2c4424215899a1fac3b58215164e2c4459185bd15a9085626687e704a208545254ad98eaa1d5c39f833f05e20f5c37a8ad91732029c63d8a3517cb0e0c8554b998eae1d541eb8b3b8da607fa1ebc7390a9a029c1eb4ad9899a44fc3ab82ad15b229ec5c88b3a95b31d543ab8b91014e2d2c56c94e2972315b48ef4b7984e64c8c8404b47967629ec0538b249677029c63b4b339f461c9c7c5482b853a20aa58bc66524452bce0a18a4e8e8315040a184050e821b1c28d4ad98a9a2c9256ac5410e83050c11e8731080a198431e87410a312b4e0a18ac78a824a8a281c86b0e46140a557c49102864e2253dc1db0cbe1d8252bc68921a9292e3748701055a1cc452587e70fd61f2c3b588850eaa2d0424881430a7e4e22525c36b24fa13340a18755149d085637487010f96221410a4a41827e49f210ac36b055a1cc425e8879092227ac59e8215162912f62de8639167a12f458c4a25a8da221637482ad25290bee11e888505f52806446839493b3365c7ee81591f1126768fa87ea912711fc2dc488d80be017419e4885a2264cb2132c26504d6194a415c669244513ae38a83d109d520961c183908fbb45cc1ca47db890a1ada3e8c5bf267248ca1e6c6190e2a1a141e685fa83c316f41d693d881c3029c07087d117321cbc241853f15e607845d6883929a22d9a0f0c53f0922038405381e106ca1bec54686830ace050489547d181c2029c0f083650fa22eb441c8b67151a44fca46823f174a2de409f87db17524efc426912d0eea0d1c579835f0dea4ac450047db814e03843e88bad291a2de489f8ba5075a20e45b386910cca1a1ca5a92c507e6141c5c88af309e20d7484a47d181c2029c374913f291a2e945bc83ad0eaa2ea433294e3258a14d4579914101da280414e92b710aa215c41087d1097612e439386cb05ae0b540e8835d24be2d9a3a8c36104760a3c9964729864e4af2362d0010aca494c41245ef82824c222bcc6e90b7a1d42265c53f09221c042788cfe865f08fc1af808b051e0d0c8899164842b152417d823d1a121fa2053c70103c20d94070832f014e08541be8cb915b21cbc29f885f227e120c6678b4f0b7a0c9c15480ed23f21ff4652949b19a90efe33384090e51085689f81e10dd20d94380832f014e0efc241821517f62fbc58285bd0e5e14fc84182a901da47e45f24215855a1cc438081e106ca1ba43629331064e03b41ae821510f9120e37a92c522321ce21dfcc0319721cc4156849102860c8629f93571db1029e89f832f03c20c8433286730ce2029c1be8ccf19b231242418ad90a92212c37a82b1077d029e19086710ce6199431f870103c20d9407086e9099651ac28385790d8a029c5fd8c9f0e6204fc24784f101fe1f6c918457983c20d9437a87390a6a15e45fd8ad314aa310464f8731027e0d7c0458cf5246115e60f083650b7a15e42f78731246230ac650813f277e537426c45ef97fe2f1c7d48be48af316f438086e9153e521c5578ac70e620ab41d0848f24d5132e19781e106ca300c6678cd914ba0ab46594321865e1c040f083650dd20c841be89a915b2333c2658b4f064e0aa407687fd19aa15e466c873b0e6e153c36a8c4909064efc8a1885703a21f4416b45798b861a14a718b492a01132e19781e106fa2b6437a82b1231e1cd42748c490a6a336442583bfa1621ccc66a432183c203843748383258a0efc36280a717f62d1c15684cb2941029e0f083650dd216f42f78731055a48c4415857928d6132432494ad014e04f42a784d90fd2481440483210ff24efc62145ef865e1c040f0836529ce0c9c15487fd17fa1a2c264946b0aaa2f942f780ff0fb91b160f083650dd22a7c53d82ad25e50efe07081e107061c04374868728d6141c1df85bd0d8e1b145fd8ad3193e04fc27880ff0fb7224c68343bf81c207841c183650dd20efc3ed8731055a48c4415cb33099651fa3edc32f0e0207841b294e717ca)))) (q (q (ReplayFast.packedGroup 6 0x203440e913f180a1bb41d6865d0416332430783a1279e12e4212821d07d202240758699108a1842664c85926e620b2659ccb317fa332460885690ace2f9c0ff8bf2999332cc5fe81d719922fca659c55f0ac232cc5f34f258ab64aea76cc68f08c1344e2308d0987de0f4a67ac29d299d33561fd944a999315948418be6942f285c8a08bca9967420c6084c978792118a630c2271883073410241ff893a07fa079c13101e52fee04c809b21ba4984977801500ba03dc7eb4be587420eb49f74b9981324374126835696f306ec6b443db86c2061a194c3db06512d1e2a092e2967f199c6204aaf880a21c22ebd15d276a17f214cc2990bad291632f94cc944b05ac792488588fe3182082c04f020920b637692e48bdb1c0c2f647c58cce519a1d0c6ed07411e0e32f92d08af30cec5a342fb80be18a20c3c65f25a2076c90a40a7830e15e405387c509d1029e89f81870af2075c053878305f61c4441642fb86be17d417d47a1891e140a17dc75b0f420bec6174783830e15e40eb80a70eb61e842a28701055a1cc43c1882d0d9e4ac451289f0905b15e4a3b81868f8b1b3ca3b4783894a4b145158a610c7e140ca35848f148915e62bc80a709ea074c19f82f10f8a19949628be510a21e0c44285f5105922163c181d310a2151427a85f5110920b60e98665258a0bc419f8be510a21ba438082ad13ea0c9c41687e70f362782442c7a10dd2074c5178a6513ea0eb4076888527ea12ea428c35d06be27d2416c7cb10a20b4c93a872a8f8b029c27a875b0f42074c2a28c590f8a20b42fa8a6e905b074c3d08c590dd212949588b5d0de603b44428ce30f9e0eb441084ba8f8b0d741af8b5d094a29ba2bcc1870a9a538c2bc4613a47e400c74981791ae915e60c3854d29ca15e430987838f42074c5128b1e8c2720040c3854d29ca074c3f487e7240a1f2c4428b5d277e2aba2bcc1870a9a4954a7287a103a61c04156873123be1cec2b586731a12100c1b48cc9091e15e41ae8aae85f7157c5bc4293855a344c3cd41d78ade436a0c3c1d717f6061c33292c50526029c51286128527061c0eb8665258a2fec3a08293091e28945984293944a0ab4380818703ae0a4c3a08665258a2fec3748731166220045bc87e70aaa4b1c2648b3e85271994962869106ba0d7c419836505f5075e5fd81d7014e120c3ad87c483af0a4c24781d717f6061c3d08a2519662e6441692c50f0644fc31f823d1f760c8464b4b9999322e645a04cb398522c545ccc573258a18fc3b34293944a2e6439882ad0e02075c659857917f60a4c89f8b3c85271cc4156870103ae2fec3d086e9094a0a4c0458801027e33d489b4cb397f61e843748701055a1cc489f8c370b7a44dc4004b9997f61e8438082ad0e6230ec2a48503227e32ea3e2ca251681075e5fd81870f421c04156873106ba0d7c149848f227e0edc0eb875b01c21e0c8418cb28f0712949628a3f0cab18fc190c5730ecd0a4e89f83b703ae15e452684a51679075e51184a51629061e3d081d30f061a441908c3f0a9219945cc865514a608f404592c5168a03b444291410f9a1f1c3e78cbf0f6644b43cc925521ea4cb43cd81870aa6075c059858105261d7443187c48cab074c1288a250ca92e661ae835f0ca90c863748701092233541908b9899ab1e0c0e98cd506ba0d7c9cb89f48f073b643c187a103a63d646628c3f14a608f47dd9001a27e32fa7ddc549011619641d693bf10aa215c40787b5085a1a7c9964f599db21e0c374870109222e665cc853d05892e6624887a10dd2074c38082ad0e6228bc11e91fd02862e6276cc7a103a609441908cc5187e1954442913f0f9a4fec65f43218f42074c38083210e6212942ef8b1e8f071e840e98701055a33543c1835f14a51e0e398849106be44fc3c14d0986be28ba66ac7a103a6094466a832106ba1952190c1d30e020ab439884910a7a140c19083671a0344fc56f4cd5894a0d7458f4cb3967a32cc5984cc983a632a45248469167132ce24785788a071ba42de81e1075a19742814cb18e1e51623d0c7a1144b0da45124c9f8e62177a621c485088e110c9a1840b061e4e523d0d36317f61e8482b80a7291a184e1b4813f0376184c416d08316611e865fd936303a652345a24613891e184c07f855f105a1e840d84c41890a1ad25fdc6e90e02124429f82c48c7320f44218879231218e41a44b99909e1f9ca3c87ea8093199c35880490d692de61b486e90e0250425a3c23105c92c662af80ff1eb12bce387947695b308b41ca4ad58dea434a309c55f0c252abe92a94e516a929ee156836903120d2a525c491091e3272520c66b289917d609f880127ca17d24c9d11321e9263e8e48208905715ac24e841321fe4e2c2d5914a90230ef41d14801855a0da490f47a586ce2a0a162c36905891e6e15692168f0729bc5328579145d1d062b9937a876f0edc527465594a612945a243b7894a2d021cdc39b076d14763f291b30a39183634484648bbb1a2495a408d8286023228ed2a90a3911a637382ad064e076c3b9835b08d21f9a266c79b21e90c860a187310dd2124419044bda4d21d121ebc5710b6508563348a4a83a7085496281d30eaa0f5c1af880087af085496286710eae1d5437a83d709d24ac40e9836b0e020ab4374835f1456293c579937e842b074c3ab8215014e) (ReplayFast.packedGroup 6 0x2b5c9768bab19a607cc9a6820d0702103c52d83612069269e43784e919ad21163db8ad725da2eac1078cd303e61a0c2078a5b04760e04301923310c246a43b6889b05062504145835307220e3415881370c2308dc19e420f841e2d343db92f686ab08c40f3420f8f6e2b5c341835512822274902889b081e296c89f8ccd0b7a4bb45d587070e5a0aa4377878310f2180c10794270e2a4a8c651420fa27e3334377840f14b6197c3db8ad70d060d544a0889d240a076c2e9878307c64bb45d582a911361f5c8bb85e50e0e4d341c089a5134207bc10289a710de0c0c17f820f013e184408c884486ab44fc66687b7269a0e042078a5b06a60d5436d82b10c964ebc5a68d4983b60d8480e49a78f6e4bb456b8683081e296c11d934d070207bc10282890452089c8bb889d071a25063db837b175644f42b48567194643ec65b47b7a2de07446c2834f252a32dc4d189a7028e05248c1840f14b60df41bd8cdb17562b5c383823b0f6e35240458c47042e335c32d828f04ba17fc3d78555128135266a4840f252a32dc0a38d8522de0dec26a87b7231615dc2ff4d49881e4a5465b8149028e36148b7837b09aa1edc8c58ad717560d3c4d189a72306296c65191cf01fe352418a82171e760a3c66b518b95ae2eac86e8d83254e07cc6cb8cd305ee352453f91ce8f6f103c52d8d8515ae08ec1be8cdb06f62eac383916f03a24a5465b838106c2462c5a68c47272e19840458cd7051e097c3d790e30f6e4a24437856903e6328c53f8cd2a2df361494a8cb7028e103c52d916f188e4374045837b249e0d845a686f526c1493e5d592a7256a4a7c9a5924ea56b365c6bd82e51a6a0b345a652a7808a0e1c927cd691a9203fc0ca8ca30aee36b28b7d295254d36161c0840f14b636148b7924f169a0d8495a91531d9603b463e52b5a52a32dc2078a5b1b0a45bc9278b4d06c2051c1c0901d20d20b3407c8ecaa49f0adc37a833305cd45be6c282791b0a103c8b78337249d45be20793b51b0a0adc94a8cb7028e0c6418b916f00c6493e0f281c9233d462e1b094711699361694a8cb7081e296c9d68d85231e51c43798c7d27c2462c5a64d85a75a4ad45d58381081e296c4d38c4721ba022c6d18361169a493c56b8cd3041a361295acbab1072336c94a8cb7027a0e0465191cf0ad203fc7a685231e96538c66b867b01ae05d47a35295a52a458a957c6f5169936160f98d84a52b159c289813d0702103c52d9295227e311c66686610a8210149548807039e31f2954d0b521c6146428b86330d821d1294ac40f14b64d8c89f8b4d18fa4f8466680ed2a061fb40f54381a52a1a3c1c052a3891e31f21c0cad706e60e045d5529599b60de456b518ba3163332207c40f227e3332873c6f110b703b416c482381f24f8497f440fa606103c36792b0881f19cc42d8cb718fa502c41c8cdb019e2eac38384a5169a0aa4396840f188e1bbc2de824725320744416884d10461dec24694ed091e148c65187f517e64a5242dc0cf175620e466d8707081e311c56b94f518f9103e4d389a318fa4a8c36a82a70dbe0adc2078bab21ce216c8b1c83919b5216e33a84a5169a1bbc2de82470e0e463c65b916310b61a248ac9295a52a335a951c4a5169a31f4377824706a20d5c09e837d19b6033c5d582a925464a9ea468cb6a54714fc2488752a52b2b5c3bb8cd2a5134bf456b527f86da2b5a93ed1f519b613bc65742eb8dea00bc01682eaa49f1bd415894a3249d49e6267860117fa17f293ac37f267d02961bf80a489633b4425890949e4b1514792526b814e2a72934d08318bd497ea3b8c6aa4a70d3c9cd523f8d0a3d6a2cec54503761672918c13f0691487e5de80a7182948761c2835090570dfc44a4183837202240c143afa5ae4e2c41583af09d5485e0458be4a42b2f5c0e98b86a40f159c2b48c5ca3f31a2423051f589ea03826e0c08b07763702105c859041620fc3919205074147c609f8346910b104c44251e9830212bc2ce504f86da0d1a81bc55b127d391e8278e4704fa40da8ccc14f2656091c13a51698a66168c298515d95260dac55242538c76094a8adc4eb07a2452c27b8109238936fe0458dbea26f12bc765512b8c02189288fc465020648da88cc6c325f9436e31286b69eb3123c7ac50d589220eb429e84b8a16319a48bf86b49faf487480e4fbb88a6457a7acc4ef0965345636986cf23321382659d10914d91ef639682ad226e1ef2626c53f2571304634791a70e9a2b5c2aa837d06fe300493c8baa980b1b3c8ea8c048f4f1a3c3d34c0f8ab649fa606c48f09de1cc415680ff0e1a4a22602d477196d2ff61f882310c512fce346939097cf437c2d186e097b71fd45324bcb814e2fc25b5c54b221d2c260538c0687b3158c1ec8874942f1b3c8ea46af8d5e4f8a4a0d0e325f9094e129842a81d7250458480eb0e7603ac92a8c0517b619c43398a1692835394075c0eb227e3012075cbdb01d62ff429a89410a9e2fcc792883d103a124433886ed0e6e1bd4584911f181d25066078bdb179644fc60283ad0b7a25040758bfd0a6a13d43ad8757181a304433292c50d0e52e4584946b07e62dac0768be70a0e345438682a923f125060758552927f216441f880d080a0eb432e8c4d041503ae29a8cb317b6250449f85510a9a2f2c5f9849110b2101441f883d240a)) (q (ReplayFast.packedGroup 6 0x2d6c41182a901da1cf465590fb0aee4a6426a8eae885f0d0c66184270ac2157c6768cab0e2251da203c427080e33b42b0842e89470d7c045899d15ad10be1a18cc3085e523462b442f885e0d0c661841b0aee43ec2518a6d21ba0d7c43744a3885e0d0c66190fb0aee323c2528b5b27c203b41ae8ed4886f10dc329442f991e10bc37684a2885f10bc251d13f19c110be1a18cc3085e153c62b85351956323c247842725b2101c67687050e620eb40f084b3055620645ad912d094a32ca217c42719564b642c08507191e1514851835f06ba10ba203cae32106101c3f387d70686330c65594770e261c3c5dd8ce703e620ba203c3431986101ca6c8bba880f0d0c66184d9027a36c21a1c8411072304c0a185570686101c421918909462d322abc8411072304c0a1842706ca2d343f5855b14b50d0e42084270aae0d0a203c841084e14ec20348419082304c0a1842719da15644d0884323122d341b78ae2969b050c56b8a6d094a2d6c046c2ab01192b5e1af8b94908333b456b913f19c221049d691710f0a2d6c53681eb1a912106213855906f62b8c5dd81410d0621044d04ad799da2b8c1ba8bbb019e29b41b29171227e4eb45ad8ce103d6323c8f1910694b71dac4d0c4270a764ae4647451da12e3b4c25790a289470db45714427892614746098371084e00e42518cc3191e12442b3853f0a2e210c8c4877522122d6c2528a6c8a3b14745dd8039019e29b413c89a116b5269e2028bb48a3b124c38380390946330c5719057191e53d462b44938072128c6618ced134e304c0a2849317760da4156908326ea32ac6738ae3092e15940f9851d0faa20ba249c37f0925269e676803906fa26962ba91cc884f00e42518426841f1a0410746f78e5e124437886f6934344fc82b8ce1191e450462b494184660a92251c54d09452286676884586f22b8a251c56d094515be0768ee6894715bc6768845094649542ff8c8f0776338485e8c5690df022c6d648458ad243fc655442f94da10bc5ad456f882615bc29686d923a9124e39f871309251d3e2b9874e905f0da4946480382d6368a3dbc0a100ee4a422e7c18b1c9d13fe347846a892b18d43a24493a6a633b2213c1411985101e28b84970687513c655428d9b6a161c6dc4119855603b4a7c83488073046401c409f813e30041b88039884e32dc01c918f084e32dc01c854f013e300436986e50dea1bcc8878b4d199a31f409e835d01da1f8ca768a5a80730a34410880f013e30044d289a1188e173c5a682ab06ba200c1a187e90fce48143e58c7d0a921bc4076928505b2086c3db86f3199a19741d681d5074212e425d83e9091e124c24a812709fe00e441780890ebe101c21547b7a562311c52d808b013e30041af87b719b631f42a485cf29f62d322e7c5cf272e335a2e7cc47051a203c04f8c010b9e296c11e835f011621145a694e5227e14d46668c7d075a0f7434f8699265a484c1d048458116027c600835f047a0a3440787730fd21ecc8b290f50d3e07440ed8ccd0de619ac2f19255074a14d41ee45cf8cb21edc66d867b051a208404f8c010ce6200c25292b129da211489f8b4d0da61b9429a8c7d199a0aac07683ad068612e425d87e923121b0424784ed240a22843a28ca30b9e1554302938b19a5200e04f8c01047e2b5a3dbcad70f6e335c2138cb7013e30044378a5b10062d34a388c47065e0a9c15683811755200e56b87b719ae21bc52d809f1802109c65b82ab065e311c40185fe90df109c60292b08f6f2b5c3db8665108a027c600823f23e11ede3328845013e30043f48ad7047e1eda422c09f18020d7495787368f6f1edc04f8c01100613248f28cd30e261a041078baa9007109c2bd8cb68f6f20242138cb70d0e199414586b30c0615ec26491e519a61c4c9198baa83eb03fc0fa464d8c9a14ca315c7030e890a4e3858292884f31f42138cdb051a1dac04f8c01028a159c62645ed8922200a2ecc35d02863e3a213c09f18020a343b584270ce2311c8418ca30983125c569442d8b7a530a213c42714b6420c6518497256253b436785351821109e213809f180208f49628b4d05560d6c260842d0bb21f9c96045d9813e3004398868f2106328c24b88790df21c343a6837f1755130604f8c0105561cc414688210ed618dc8418c7d1946050c076853f09220d2425b92b909821f9a216c28d0ed616f42df86c7199a334c92a84c90a6a5102213c28d0ed6027c60086bd084e2b4c6234427a6c62d343788c7c881f08fc82743dd885a18ac21343998b861704312428d851a1fac04f8c0107322d342528a5b047a0d7c08c834287331fac04f8c0102321dd21c0c37f094a1c4c2ec428d813e30041558b4d0dea0ab45d582a710aa4b149b183330cd6311c1738ccd03a220b463e42838e0a15a43a2420f86ce1e6c0f9920d0505046604f927f1801027e8b1840f14b61edc56b823b25da2eac1c08683041e334c0f98845013e0ac41ab83530c8a192c4a0889d22ee21bc141922d19ad027e3db8ad725da2eac1078cd303e616fc38386830e5a103c52d823b070226944d08b4d0552269c36a86e506a6250444e889b22ee20243eb887905120a0c91985ed06060bfc39e8399013e0a341ee8119228d269e3db92ed17562b5c1078cd303e61a0c2078a5b070236144a0889d22ee269a6c2cb4d0f6e) (q (ReplayFast.packedGroup 6 0x15bc2a6899d1225443e015802f218943b6520802d005643b23ffc08b0d062904396802d00561ffc876c96b121e03b41b08d348fff10140458661047616f43ff877911fa203ca2f4945a72e43b44a148cf93224e5c48348a591d2229446f875711d5229688888a5272e233c52088e311ae450446a832f8aa248a204fc75511d6027c88784a50dea1d5469490ed26c6231ca51892f128a25641538375065d027e52087590eaa1a4402a8059054a19cca7689b3013e4ff429a85510a9a16f432b824712b226544a2840502861e32887c755221e43943aa88c6a21f0a3c520802d005e26cc48981db1d2e03b44b95059a21e252a210c42120b144e616782cd1b2d33861648ce0a24f03b44f65111805600bc43d50ed805a00bc87650e185524382887c0ed11f542be0768910a05700b401788fb220e22c249dca41117d073e33081ce82a700b401590af24363a1c016802b02a524964b58925014e24ea3dec7070f7922a6338802b006210342a784488e7b25cc016802f220915be01580310ade22a439e890e8adf00b4018902b075a15ba815c02d005622fc04580ed1a7d3a9e016802f205612bc75350ff921e182c48850fd87a21892875c609135926364c8860b131943862de9178a18b076c3c4501384b2404a85ece8f1ae2057c7b650af805a00ac91750a3834a0674793504f9c5606846f64fc58b3e1d2a7c7cfc5059e3f7276fcf6725f23c6a757d3c70a2d36fe1b081430fc536de1d6808b1b15369669a8e8702b239ca175c2af05d5361e3c1835b227136168a088ca94831bcc5204d298dea0abca514d15817a52fa1cdc3eb07350a4613e829099db089c1c4831699d31c4c8ea4ce784ce07c2670c2cd1dad1f4638587d08e9f0dfc3a74cdb8cba4dc266cc7270071335e11b91ca99a71bbc4294ccd8d361c9406b4ccb82560702661c72301ad191e36b864707121d3265bc5730381271e4e38038996b04840254cb381820702655c4390669328e9b185529943328406b8757199532863aa87591999323e303860501ad31f69cb8b2e8fb31c2c34083670fb1315e962833c952b2a541b48aa68b8b170c2e2857707a52ed66718bb516b91e963d28b0e988f32340f98b8c98272e046138c5b014e2f42608c78329ba1dca602d43101253006a1c8c5a97ff0bbc18c4bbb991a181c64945c78b86171c9e49324976b076c5374bab85561bbc11e81db249648ac1694393844e0e4a320c64128112e5634683d10789270e4e180388be717cc6484b5b847652a25a6cb5f01da324a571cae30b3616648624ae39ffa16547fb4a6d8c8a192c3594a5b9922324c3058c86938f1d6406b49c381c231fa4e0c3f9091214420a8c3f902a12686070809e864b18fc192499d8eae259e070896680070fdc00148a1933a2284508499d8ace159450e9083141d228687e90ff0db2283c2b491d51439221e23b846290df00ec020922689ff104c27f48458d1e102423546e3809e014c288450980a6013c284455d8d12010401d840921c114a6345870f280510be1f783f908c1109e213855d0ac632d2213cca10ab23262022c4270a520114217855523be21ba326c3ad1b4910be0228555195a157c8ef8cd8808b10bc44389c5138e12742aa8045056e49b43268ce319221bd45ae90ff0a9e31648a080cf14dd011606b8887138e271424e855502461b8c36a86f50de62d746488ce301da0c9c2ff86e118b2051c9f091410a920eb468a8a6f28a62be47738ec10a9a0114a6346e3910e27144e3849d0aaa43ec0a381492306211437148878e32048c06b871519d243fc2a78c9118b244fc671884b15c910be0ff842e8c9b4444a3e864c908b0af48938844885f158463d80e1085d21be2b485611941211636d916a8a53109c60a85290ad22fa239ec3ad1b7d14a60ff8427182a15845ff44518eae035a213c42703ae2ffc2af908317d1109e1be8555239910661b892fd21ee41f2203c095013619a4a11432b88a2113432940d181a24a7a051c0410145042e085832a86b30ddc1bc8a928687156c2b08cc681af109c0dd80d70686330c1ac85ff18ad035e1a18cc30af633b442280d7080e304c0838343198615dc65584270b02323c28392d90a8a42ba06bcced080e304c0838419027a0d0c661837b15c62eec34180d70aee32aa20cc9c10686330c4e1840721be304a1acc40718260d0c661842706b210bc20c837d06f633b45718bbb0d064a9489e889b104e15dc65580ff2386323a267d23b282e14c220cc55714da133c0458418899f155c20d840718260d0c66189c3138243743704419885e0d642ab8a6d080e304c1a18cc3084e270c4e081bb1aea0e246c986e11b5a2b8c9ce82551a52360413e913f099e361a1acc359080e304c41c88a086b3101c60989c10686330c4e183590a52155c20d873d21ba026420c81070a611cf62ab8a6d0116109c2a3840718260d640838db686b3155c536841b080e304c1a18cc3138627041ac842f21ba43aa2abc41b080e304c1a18cc3084e10bc2ab88870e7a2eec57c93a508661b540dd886f133a041c7f7909128324eac6dc81771dc12676339873490df0dcc5714841a11e36dc0bb8ede8e7b101c0678c128aaf101c60980cf080e304c1a18cc30ce6323ca058bbb06ca10bc123841b107233b49528ae325fa226c3eb84130ca61a3467381f3094a) (ReplayFast.packedGroup 6 0x15c48940098056001c197890d12221d6c4894007865e4e5c2528007117623143ad88c6800f015404f86f529461b6c39b863f0e9a00b4017911705ca0024003800b070e0a3c4a2814b06be054a02ad397065e237c474875b11d5002e37a94a30db6027c39b863f0e9a0d9402a939700b212941528d291482016c11d86290016193416880d70a0626ba168c56f0cfa26cc497885d1375015e47980a711f900c601885950b323a32018ceed0b363a3a015c2c1013e015c02c802b0e6e18fc018833d058f1c4c1bf874c806300ac39b86650ce6015402c82a5065e015c0e0839480570ecc163802b005e0b4401882cf02ee35e2168c6cf0582027c02b805925920cf2018c32f0bbe015c02d851107660b1c016802b005e00c47628e991d8234cc12d82d10eb647d44b7911111650ece163809f065e015c02a802d005e00c402d82c905963a7c28885df1d461c9c2c3859912e63a9c74084ef196e261a163c2c707660b341978057005e016c288873d0e4e40821d9c2c706460cbc02b802d005e00c402d8ecd1d361444768872705a10b1e160809f00ae00b402c82c707663af2163c2c1013e015c02c82c707674b2c19e42c7865e00bc018906b202e0b4416385de85a32904016805900b626cc2e681db0926231c8888628858f00bc80b82d1058e00c4835832f1482015c016805b0a2241bc2578723076625ac0c390e511650ece2ca872320da0ecc249464d805600bc80a8d9504b6414a2efc96713450bae0b581571aa9002e0058059112a4d74102830505d5083e11f820e8adf140c87545578dde4afa254c60b16b5124e6709073059e3b2204fca41013e26d4249891913920cbc4d4875b138a444446581db00ae00b4017805b12ee144427a94051d45124e04f89c9065e26a49cb875b13890cbe520809f00ae015402c805b092647cc4d984a9065e1d044a9896b1306143427885570116444449d4557948225ac016802b1a7a03b49cb890e89532904249809f00b2015c02a805b23e6415c4a98629135e26cc471802b09520a9445f9375051e022c4d686091b2912a604f805900ae015402d8a4123e619cc41c92b1124a1b3c9fe837f25cd124e520805900b6124c47584a90c52155c82b88d48aaf12a4474809f11de075c46e88d70c16195c016803123262f941d6815f1dd512a604f88ef03ae2374373832f0e82235446b88db0a92155c24884f10e1e496c30388e48927290404f805900b612a44e481d7132a124c332832f12b225cc3768900892712a404f89c903ae26542c08a41005a00c402c805b092618a432b89730dda14fc2b784a5122603b482b8959075a101486a8eeb103e1a64a1d456f8952027c4e481d7132a160424989730a7e016402d8a410c5201540178031054a231c14785df12b215442b7905d0b9a40422efc02b006236da254c09f0952415c4bb85df095216f441c864d0ce6129447e93fd12de252c4a18791126e0aac1ae8141047219f4202881a8c9b12a44a584a91166197441c85df095216f411d896f128624dc33e835f0c79177e254809f0d220cbc4bb894b10724444a5c89371166248411f83670c9912a604f84a90bbe4e5c1979111123236144ae45df813e2904016802b0062016402d8629138a182c2ef88a51dd6370c0bb909a8bbf027c016936311521544a028951133112a65208055005a00ac02c805b0952129456a93970c520a942ef87ff075a182c458828f1d7636540bb90528bbf12a42528059272e016c520862915aa075c02b8031210614342ef898d11f625f22efc05b00ae14342ef84f1130a253c45a89078cae182c90b45df80b2016c5208629006242ec9ba850289531b9c520805900b6177c1d684a90cca2644480c5570e1e189490544a9a10612a2281c60b0c0e26e2254c05900b618a41d68057005a00c428689010952182c8578963130912a61d6802d005e00c485d8eeb2052345c25484ad0e360b1c2814901806243fc48088fb89e242ea2efc1d71482015c02c805b0bbe18a4841850d126643fc47d890712021544868493380b2016c52085df0c52075c0168933130a253c4be860b01da15444a8c53f1df524ce02d80570a1a016452085df0c5213c482b802d12aa41643058ef68bbf075c197874111f625444a788390e5e1bfc2ef89329323250c02b802d0062016c0eb8741120e14344be80ed12c713c47724943813e25dc0eb89628c7b1cbc31e48cf8cca1a1c35948b78cca1ad2452c09f12ba0eb44bb47ff92de0eb44aa456f805a00ac6ca8ebb02f241922abc53d2701027e04f87ff0aae15bc88888b1065e2674463456f8aae1ffc4aa88c529da15444ce80d68aaf1ffc452872d0ade231433984a529da155c9fe89110df6091c4ce896f128615342ef89908adf29049cb9111118e1bec3ab88bb116615242b7854d29ea22da3ffca41005600c43ff88cf135e1f144a948cf8ffe00ac01888cf12de1f144a548cf8ffe00b401788cf12aa4d8c48890af2a05233e128802b00624e5c3e2902a8fff1984452823b04a21a0c520872d005a00ac003800b01161ffc19f836f049e19344d7896b0cca4e5c487877301da1fa46788cef10e210048e3464d86be022c01580311326233c9cb864d12dd264e1af81db13261dca467c35f011600ac018864d11f91ffe0458251114a29044a287ff21da443c46788fd0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec1478c490cf231543998c330a0e49f40948b188f13034c97b41478b9215542ff82512252026441c82c106c2076c4bb81eb0f12257c370814701f24414613497786c215542ff82512252026441c824b233e25cc5c0855f055230cc53f8c2701da3004477497383b60d8416085c90b020944045878903da49dc5bc48fb86c2106c1288fc725de1e22436c08b01da152469f484780ca49023d2d31d16a61bc464246c38f4a0dac1ba8a728c6b08cc11782708c5f199434386b08ab30d2c16882b30409010ea1180428a2b0d5c9a686df057e17721d7c49d0aee0eba25cc6330c5e1452226c6430c9210c4a11941882ff05fc2ac926e86970abc168434786de4bea1a2c38d045a0b420bfc75908a219940bf873a8403050c44f87eb068a1b2c1a3417f82fe156444f87570eb2035c9cb8b2d0876322c1008c670fd6215456186830e8a1b0c8038ac329264b5c64286030f0628ec96180cf17bd08062ac889f0e0a1d143418757158605fe0a08635069615643ab844d0a6a4aa442388190f26124489f849518124e5c3768b0d10da2dbc10080ed097212dc2ca859923d205fc1b0808314360a7404f46358eae113424a93970a6a18d4067913f0b02144c2a9837b23c623ec5318c9516a523ee24a93970ab21d5c89f837b23c64bb410081ed255220644b983d911f525ce540910713bd23ee9cb88fb166e0f4443b48fba72e478c33287370dca124407684b70b2a11e476d46358ab2227c3ab8491092a4e5c33287370dca21b489f87cf0c5618d2436c89f0e5a1c1c3a2862f0d0621b41548a808c6b2a4c5d88afb140e1a0c07681db06c21d1436182d88c57199439b86cf048e0bba226c34b0ab2227c21d80eb10aa160439f844d0d061d143838759176e43c489f9397019e33745ab88fb14d21e0c629860314ad11362ac8ae1087719fc315434b8fd610ec31a86830cf60d2c155875708a2199439b86f5150110ee2ac889f0fd61d1436186f90e061bec1a5907d047208f4570849513be0bbe33287370dea170c4758685227e0a74840843b05de113430044958eb211421a3ceaf068e1b0c24a474b8c7e1d2a4a7c6650d6123ae34286650ca5127e14788ea8403080430d948485bb24fc35a42038e2e1a34a018b9507a24b5c101822b000e127c20a914b08d60fec05f807922061a8c33682dc800f4b5c5ca822b04060f4438b868d2806253c27084eb021204bc49b800708d51cae373935b0e551336045880d0f6613341ee496fa40a32a44b78cad272e2ce43c190ef18d2180c1d68a57186525be4b7860b195d25be902878316724d8c61983a118d125ae3978aae8747102c1d149678132026c00a92d292c7008c0138029004a3a94697843d1d3d257641e8f2492b31bb405a43498cc615c423f920b244618741a4937d127d255609f87e282a3009c01486ef0ba5001e003815092a7001c4e040a3800e028a4a8c00724a5253e003915a8d73001c35c494b800e2f9a2eec0070bb91b8600386e08913001c24441f9800e07e20fdc00703f501fe003807e8a3f001c28f449f800e127a040c0070101251600391a09287001c8d2493f800e47ba49dc00721bd24de00391c49267001c8d7492f800e435a492c00722ad108e00391508843001c8a14021800e0082034c00700d10f6634183d8883b1074210905f083e4172210c423084110766c88d8d083a362a490cca901fe2eca48cd15d06ea0dbc5b74913a81a1cda488c00707f24672487c55f181921de2048876800305b4000490da27e44ea2f6c72f0bd90a46054829092031bbc6df48fd847a264a129c62d04a523ee29b903691ef038490a43d98e0a0f621edc6ef07b523ce29b893e9177502c45d48b58e1a22d2477c65f19a51cf62a2873c8e9f1c443a748eb847a361a474c6e92541239637690d491c719745f2429386ce0a4a452c6f111491f8e1ad87e291bf197493340a58e2602921c0c2af070113fe2bd84fe91bb1bd48c640ef8dea03ba2d2c6f50b49236e398904883c31bb40f048778d1221da46bc36d270d2356398899e91971bd484248c780fa4552462c667188522fe3759414917719cc5a448b5892e33fa459c01f23f522c632291fe90bb150496f46798cf221723fec70b0ff904a637a812891531c545f945f586be17d20c3c6ef030d034e37a80d2914b0aac94247e38dde1f8a42bc6eb26d1214e29f93c290371bac95546938e5e1a4a3ffc00707fa08d4900479b96be2d34538950319c91cf6378919a8adf00ec020856f0e75103e09f840e8c9b062c6ff45df8eaa00e22b7c63f0c8611922abc19703523c82288c6cf0da6139a1ccc85926e60e820ecca57246e08d423c8689081211840ec83f10731117e22f81028a07186c91044bb800e335225ac335012a09b4a11449380e2148c0a643b380c2017c3134349800e06f48f742b9862e0ae418d432f9dc237840d58e62863b321c0ed86ef0cbe0aac11e835b063a1e0c429884d10ae44b43da834902be098a18ec60306b6321c6498a5b1776199434286b305161c945d542e785520c9c2ab42d18dea0b9a0a9c4bb0d7a12d204fc67304e209d40e481e880b74f2418e4059800e00f4901405798fa324202ac6190d6100be31f864b04ed00b66a281911a3500ae11d835f265a444c3cd400b8ca21112004c4970a35001e04f802b000e20e447b80092972) (ReplayFast.packedGroup 6 0x37602b883907b6037465f8cc703b6197c1b08129198a199463a8ad101da08ec0848ba305520c9c1738187117e1f343018cc10f661a14916825c82130b048cf837b0496478ca8240dd87b620e406e82a902123394193870110720d841608c8701da1bdc67c93cd1a1904261ed85bd01ba1cbc161849102120f6c16182d501b916162488405075a20b4664873310aa1614407842485ab12440ed86ef0b7a0aa439782c110722d341b082d911de1f343e386030ef61c34385896f25ae33aa084c8570f8e0422161c0dd1072324c38083db0dde16f4154872f05aa206c42b886b107a2134161878318d2180c52d91d708f211fc613876f18fd0b561ed883901ba324c24b8c6905861f34084c36105cd03761ed80571072037435e86cb092e124464381db171a31a48cf837b25da0adc38c82c30f9a4ca41b08109259e0b4a161d2050f06180c96b8bba81bb20e41618c8705860f6c41c81db0d422e341ed865f03b6037429a8839233e4bb411c813d0f022b141b082d519a220fc3d9948304b90b5616a8c908f03037402b85528d430b0441c9057184e2e348cf837b06c2022c125878703d635ea161c3db01ba20e43508bb30586415c8a08b8085872ecc0ed8bbf0de21cbc29a82c123ea0b0c5dc8733170219c41b091590496526c0f5850720411cce1d6925910591a861ed883901ba0dec976919f04960b040f5813d0e66270c378853523c61a843cd42c38cbe076c2de86f10dfa181c522872b109a21543bd882105851cce160883920ae478c8838c510c570d84076808b10b90f6e06e8057107229945388a530b7a1cbc1ed8a5d20ae28bc51e849101da239440c90b510ae4c24504813d25d90f6e41c8a650dde015c52983db14124bb409e862b0b0214d451e86a18ab647d428b80ed22e918ae2488a3c87b720e453287010552015c41c8a530b7a28f42f6895c81bb20e406e8a65060220e453883db221628ba254c72f24210f6e09e883929c629bc02b8a53232628f206ed4e300ae20e406e8cbf19c633948858c51060204f488e8c8706f64c2429e8adf176620f414782a9064e1c042f68d0f070a342a180c7390e761b5497a40dd9072076c06e813d06020f6c39d8c930ce2237c62d43db8602037409e81db29c620e41ed873b192219c446f8c5887b753c43058783109a1cbc32f81db0b7a538c41c873b0ce20f6c248885711be2e021edc72f184e2b143d6928e8603538c02b8839198a331c1b081298c162d6c56840dd83b6538c160805710724d3497681eb025203745d18cc505520c9c30583da81bb0b049a681eb03b60372094ccc701bb05041b08f7480af0374a71925500ae0b0441c948d0e721ceca7686d50c8a2e64411812909520c044368ab6895328bc5378a6514e2152407683ad0c163bec9b58ee686030d844368c5118b212a462d4129947a0c0456240dd80ae20e42a6854f01ba309c63f913f190e04a451e8ac5060213a436a8b9912e50c066488361190e0b5652d8b5a8253037441c913f190e153463f8057019e1e1445d8b8d19260d9456282a9064e1ff464686850eb6324206ec54f1072037409482bda27e3142094c0dd107204a489f8ce48253015c07680dd0a9e0b0441c81290daa1bcc15e8bb3019e0dec5cc8a6523c62e9a15ec83902521bcc56f854d01c247d402b80ed0de20bc415483270e021d6c1b98ce305aa0bfc18081f31242337c15e948f25ad0b5632087d50f920b541b08bda857b0dcc445888310121f4c90c83af19bd051e89f8ce2825313a42a680e1107244fc3ad8ce281bb17242a7854d00ae0b0441c864101da03746248129145e051c31586d50db60af406a95048c5728bc1b081db0b920b040dd862b049607aca8193eb1f8d18ae41183570a463b52094c54f1072153406e8c4900ae033c5c08c5b05520c9c3ad8c59215618ac1b28c5518024a5c55b40dd80ae03b4378854f0a9a20e406e86730252167636a92b0856347241de4129819e0eb429a86410842074441688551042054c8fa927d15ce2efc1d787f519d61e0406b40dd875a015c8a080ed0a9a14d441c8a5d01ba29c48fa8153103e2074902884907422b2c3018a6b23ae4b5c2368a490abe167206ec8390a9a2974069ca6f0eb629c202bc839067e04a420d913f00ae034c06e82b1272e539497b84a5008a338c08388cb14de2e641d6801f1b8103760698057227e04a441c8b5d16aa13a4a7183ad16be1b3c36a854d23ea038454181bb01ba091c06782ef15fa212c5ac40dd883627d45cc808b01ba51541de91c91ae103766de898f1ad9034e02b913f025220e406985490d422d3c5aa91df0a9a15ac06e8fa916711a86069883929ca15344e146798a9a5392069c83901a612943ad8b5e81a704a402b854308de44fc41c80d313ea2d5404583ad0dda0f7440587fb103a25647ac8b59075e2ce2069c12900ae150c89f88390dea0ac413c878903a2034c5048a6513c20eb4376882d0f02215453588210e663d6452440d38a8611bc04580d315be0eb4416825fa6de0f72069c65904760a3c12f87b10ff620b43ad8ce480af44fc0948839165e015c9cb94e525ee129432c8ac50a9a034c51e867d18fe0744045823b051e11bc12f87b510e6296c35041299072523458f8c270dea0ac49cb8279156e31645c08373256245c4a7292f7227e28bc2a6852318a2)) (q (ReplayFast.packedGroup 6 0x159465c48c1918237446a081631ac123064608fbd02f239f2460c15f02ce3be245fc4090d1a119245dc0ed10d5222e11e82ab2461220e045865b047a10149de81430d2f20fc421880d0f664624214932d0d2e235243bc55b028a51a49604873807e08ac034486b837604fc9f3923090b703b40dd813f27ce200242bc67b0d062772424c56700ad20be8a08bdc8403050c1ae910104011d4e0a08752904f03b43f1481f8dda4454984480f82ee05c47494803890211ec03447f98c8618fc01d804108d51f4e37686f116a91f462b394908f9f4e8c3e7825504b6364a3e7d0131b010bbe8de8ee080570a3c015410982123f7c6b5410985de05b408447cd8b36166486347c9855a08f444447b59b5a3b540b58fe88f630eb441f883d101a20749e7817711c91b0e3618ae88f5b018403382a485cf0b9c50e479f828228423c4c7890d3e1a6c7da47899efe1a647c3478184ae36a23bdc69b20c118f61af863c863b2cbc51e831d17c10dd62b0855f0ab63272173c9cf06ea27da16ac2d505cd0dae1b58c0327a62eb21b5ca1306de0dac546476f86e60db41bc8b708e6b2a9c1bb8a848e6744fc5e446f78fca1dd2365cf110322385a35ecfef1e9a06247d3463d847a198431e46a18ef61f1c42d45e796c20aa457f459d96060aa45b2453b96020aa45b1443b81da2402173ca0906ce278216ac36f06d62732159c34f042d06c615989ef087629540d882d485670acc1738a150a760d3c21d8a5505820dec0d890571406293451b8a2723be1534411856b01da152452191cf01fe39a229dc53b149a06c60d88a6505660b9c50a837b14061c1c2b389db0d0610ec52a836520ae289c25e8a368a7710ec52a856d05ce285446086e0887706c421d8a6485cf06c453282e714aa10ee3ab8a6285cf10ec0d88a6505ce29342a694e2887710ec53042d585aa539221dc1b114ca1d5453143dba03a41a41668eca856706c45328a630df60acc50a87550eae298452a8665272e27bc51b8c9f149a0bfe2a68b3b0e690ace1598a6285df200c76542b383622994159875714a90ace0d88a650df60bbc8bd89db0c8a415c39d8a37144e1534a7a8a4c83cf0acc0f342ef83622994501870714c6074c3aa8757142a298452a917120ae28dc4f784e929c6478c51382a901da1b542a68353149a276c09e849106ea2b1c67d85ed10790b562a68a4c8363276c1ed8a5f0e1e06c4a3b8a4c83630f6c52f873f05de420c52a85132596280c1b982ff148620e450a814503620b521edd2cb14060dcc17f81f32106290c2bd8a4d1072285411f82ad111247dc41741b18b2606c217fc2ff24ea280a17fca63107228540538a3685df4dd453242e7946e0dc40a085670a7e124495c85e710861dac5019189113e023421d89ef14be4e5c96282af06661c5c31f927905a106c607f855f03621e7c4138c0f146d0b565218a4d092e276c52a855f047e228c501837f28910376302878280af0b5406e8839165e015c16bd13f16a909765af875b16b9015e12e883901ba2bf406785c925da2d7c02b8b1f20ae2d3c3ad8b5d246e0c543e284d710ed015e06e883904ba2bf45af837b223a14d402b8b4509224bb409e9309107e20f490282e684bb097441c82d501ba0b5c5979057163e44fc5aa8057168a1cdc17786d513ea108498181d1027a237a12ec83905aa037416b8b2f20ae2c7c89f8b5500ae2d143328b5d02820972177c0dd05aa20e416b9057163e015c5a28b2f0a7a1244202913f16aa2d7c0e7880b0ff60b9e40e860e85af44fc41c80dd05aa2d5402b8b4f165e2d7c5418b4505e2217c79284cb107e2ce440487f929362d6216ac05712190b0e3ad8c5a850b079c19d8ad884bb015c41c80dd168a464c5af424b8aa6538a06ed13f01b9061e123912082133a240b88d3681bb20e40848c87021220e40c38c5119ca03740678bb3064e0aa43758057197e19cc1239303027a4a64076930903a220f43e582d6830f20e40848ce501ba033c5d9870105521bac02b8cbf0e5e19cc1239057190e333c8fa84910a7603b425b915910324c3466f410981ba19cc06782470582015c41c86ef0212331c98c8bbf0552061c649849108a62b9c8ac8ceb191e1f420c3c83918b620e402b8cc7080a19cc1238c930a7a498c40f8b4d11c9042606e80cf048e015c41c8109049609740c38bbc84bb092c0e880cf10721bbc32b860b0ba221544108b8d1072015c5d186ef092203b429f88e5096e09745c0424b819e20e402b8ba30ce6091c1428277177a020c5c6860b11c62e0482b81298eb62eb2084c6ef0b7a0374160883902121cbc09481d1050a092c64885f30a7e124442b881911ca12dc62c825da0ae47d2125c59d0ce6091c41c835725321cec2a8875b138504a606e81090e5e1c0419382a90dde16f406788390252195c30585d1109a1e143e9885706ca0bfc24b8491158a07bc62391c118d104a606e88390252092c1428c908497091c02b88391922061e27494e3053a4c0c890830b10be169435b412982121cbc19382a90dde16f424888570f8e03b416b410980ae20e409481d129da31d407680571072042432e8657187e114c66241298ce6091c02b8839050a33143ad93031972415c94c41098a6a0c9c15486ef048e015c41c82d70f9a1f3c90288210ba227b4303860b193a3304662871505dd) (q (ReplayFast.packedGroup 6 0x2654189887e932b2f6c8d384c90d9e1a441f78b390e7112065ed84c916f21a445ca850f09022ee403b8063132a1a6c4c94bb98d222f6c2648b7909bf018c26f4b9597b613248d386d70d1e0fbc52a8b94963344bc58c4b798d1e165c1f780bb0142006420a8d12944f132403189b90d32289a5b8c9b3068a05e44e444df89be1a6c4dcc9b926a127064e081b09327264c5bc450f87f2143a521c78916e2290c5dc4b3987f216ac2874a0389223aba016c16b0059137e50184df262a3cfa309c61317ca38a40ca8b3897cb2f940cc819502de375a5f2cd4702f24c7a5b8c6990d3e46047a081ab1c792d5e4c7869d0d32264a53fcb5702b2055c69942e594fe39dc1728f6a94ff29fc17281591a7529fe53f8e8c944f2564513816b17c926564ca932094cb2dc45324be59a9a06446914a0994123cf25edc5750a0d2e9e34c869f20a52d6e17683948c9b148c51245d596b63fb2223c5d5088505ee0bd815d02c63d92205c4430ce24954223840b07710bae1758d6482eb05d43c48ba702ae19325b8cb711d620b2474b40818da21b7c36e8080975b05e40bd8d5893c3057c0b181611b55271673f81771ac502ae05589e08d3b1a745d6818b13892eb670881891bf5290e5d68a42977b38b47b9819d1e512eb634d819d1ea925169f9894524c12cee0b98b3b1fcd2eae04d887e94af00646844a498d3e292251bc15b02ae3b5a4d9ca370d3626ca504c69b1ea9143e423850e868b282434d834493932edc5d649999c46295c0c581891bed25be4b78bbd13322eac4e44bb78d3e2eda5dec69f12dd2ee671c869b1ca12ede34c9064975b417c34d90ca9757062c0c4869f1bf5266634f869c92df25bc4cc818b031237c24ccce1b033a3c5234ecf211c4a06747b5464d94121a741a240fd933203f4326923a974f1e240ba8ba702ae1a6c7784ba79efe3ad40ab8fd494273bbc6e3815f1f6105d67fd8a1282bb05bc0ba815d1ce52c6634783ef220602843218019085e342458c4b95a206028432180191a252d6e6d9816b1db52d26037868f08ce490c20a8098937326e45ad8e02801719140054173969205cc6d581591f392d660b4817d1aa52d260ad817516912d3e0a7887e951b2d3c54642eb96b20bac0ac8d30971b3e8476b815f1b5d0b960ab816b1ab5079e15d81e705c92e0e0b08f6e96f33ca480281a11ee52c1657f846f16092dc653282cf0596402a52fc68f085e297a5adc1951cb12956030805d0a19018e1fe862700c614324ccc0fd1e1d265652a819503123e1243fc87f132a2664a2e8e6c96b30bac7374b579aae05ac7384b4fa5d636bc0b58ed682e705cc0ae8d58969305c46af4b3b9ae605947b74b399aa205ac7344b198d1e4cd476c4ae9802e07a2570c26704da194a023c04701292b7e76781571f312b663219282955f18fca694a2595b22abc5128d2d02fa3a4256ccad902e205b40ba8d3e95b34c9c0b781731a6928960bd8a251ae52abe6b48a251d0d2a367f58e9502ee35da541c60b0c12312a53fc15f1add29a60e481ea94cb403482082cd1d65290e7bf8a431c7109be7a1906905fa40ba134c26f04d129365268e811d0a0b247434a6394ca298c76782cd203d299653182cb05923a82531d01b1d860b3c8364155802e0552530c3fd23d9008e0128029004634e252fc3d31db1296e49b84609327264c0c4818f1ebd264e78981951f810fbe23183ef016526464c9899082ab006c0aa4a27944e389201bc713057100d601a803694af383c0c88f08882306646f540b38d1e119c231841107a502ae05980aa93233b7c4c88e0503523bfa4f0c9e101552956780818f1e7d064e0c48193032a3e9a4f0c0b713c100de01b80331bdd29367c782cb059a3f1a3e6c58b0f9927be4f78a4d031606246eb4a4d9cba06746ed49939322264c0cb81931bd5292634c8f409487067479e4a41845a08cc1724a379b2a1a646c64a15942a3892513cf2103563fe250ac5571fd9137e0c881951c7502ae05584df1c71284e7ea86991fb5282675d86991d69280e70d8f1503563f6246dc70d11b5045608e811493df376473681911cb527860548e2493b701041f58068939338444e2c1911e152706305860514d126ee12b81b0937306640c88f5e824b06640c88e6a822b048408a8f22822f045c0928e66936b09ec13f8ddc93671a7c6e443458d3e3bc219dc33b068926be6b881651ed926b62c885891ba1086e16582cf2031077e10d81de93531d6401c49a3934231ea43fc99502e221fa4cfc4052289267670f8f65033a3c624ccc16102ca34b24cad21b1b49264e7838f67032238324c8c991034606340cf8dec93233b7c0c581891be925ce4c789730312063c700498f931e25cc827498f9c0a3bfc0d58f7090ef14dc43b47698a721da24c6d2770729261e8418c189283030c4a049858de24b8225dc137019212ea28bc4970aca145a337c5c10cde194a4c1c1c903c925f61d681b092ef048c19380d692e7062c85142ed80c60bb24b7ce071ec20644780495d8bea28e2107ca3118ca2e0c55c820f18c525667328e8d0322378a141c77521ee0a0a490c7050ad244ca477c54d280d238e2b1885885cf0eb442687af100e0e841ee82530d3a459216ac2d505cd03f607e923b0312064470a420f851e083a46ac19f1e4d1f4609f814117dd0dd61ba87d1194a) (ReplayFast.packedGroup 6 0x309a68bcd1714a5349e65e91411879346e6488c59103e338a5edc68900de49145ed4d17811630fa684c7051a11296e38690e08d77200c52d44a98d7612a2350c6f106c21a82689d3b11b4534263838d089a231d545e7404b8162012a25ec67b09791ebe5c78c5d014e326a34bc23d265a1ebc85a912d21d1196e32d823d028613042a0840501161a5a31ec4050c7a0d7c2b148838a7e220a5d1ccc7014e2e8a687c71f114918e61ae82ab0de218e2686c5bf19d91a862de81db0d41220e1af88829a171bec64f46c79646129451945638d761b1a1f8c46307e2192225ec7050ac612f25bacc19014e2dd2684c6fb172d33fe37d870517d5072e0e58cbc8d8f1b1c35f86c90c72146a67dc3ad130933e639882ab0de24c6a67ac28b1a2133b61558cec99e301a449f850299df0d741a34ced81da53da675c4c3097e3d42670c67504d2111266fc67319bb154c39d4cdb9136226495685ec99ab182c3c14cd38dda336a0e4c68909d2502c27a821503924772668c2ab0dd618e6398863894ff1c8c3929074901f29fc4074cc180ea11025d6cbad0d6928de51b815b02c23a5251bce7f02da3dca43ecfa1146e3faa1a3c36f068e21f2407ce851ace057c7b147b58f6a203c6ba816d1a8110be3448b390c9210bc35c46498c861924358461f8c3e411265bcf931d96057c6d14caf9dc605dc6dd4cad9b2e3af40af8f8892e70d144b989b29953190c324840d25351af67b281a11e310aee15d86bc994b130c25f8f1e835b32547b381ad1dfd318e08b81151d1d07260e485a489eb0a7468841a99a6a44e46bd419f833e39347a5819d1f49067e0d48e15033e37fa279c4f309ea13bc59b44f3964213cc59647cd8f9a318a645caaf2816440a63ec59918f91f363e68ca498c71f347ff85891fe926ee11884b48c3f3f5c80e89bb1b45187630f861d00d1235635686a70205173e2cc8c8a8577318c46a42af9c9e3e9c0ce8f4c832f0abc15d418d832e06342e741979f4e065c70b4c6398c6064c788819b1e0d32962ca85871ff132560d081a71e35322e2c38f7098fb16547b54c63831a06247a64c4b9aba3e6c12c8f80988f166c7d74a618d120a8c03b93b6824b04946f4451d848e33d2255c4ab0a391676530859c988700e44e187551345303e6b481671ec912c69f08a24895712c425584ad1d990996132854a8b2753b439d86710b250c7e062831f06691e06638875518e5095612a90210f02413218fc1f1063d235646a8f70981b0c541c84c019c623cbc0c88fc884eb0a74334887b04ea18d412281e88807100c50c836116152fbe5f780d697e72b8c5f942fb80c20bea5f9d29302452b8e1bb81229487292452144498ce20ee4224425584aa363c12d900e84ab096412a8d7c8b271eb49a34591845231020f0c48f03c1163e2c78ae28b07160c60085870b163ff22c7c5910b26163c7fa45838b062fca600d0cf0b32400a5f9c58f0b263ffa5f7d21f19212f9e0e980a719212f963448479223d2f6e0378099066a01d42334393978a074c5bb403786fe225401b8393062d29261b88a4897731a2445b4219844208641099008936b26d4756827d1bc12eb63428b7921b52e56343905a8353068c0d48f0e97073c0c70481911ec52de61fe83f90d6d2d5e1938292967300ec02084629633190c32486b49507199c35a4a61855a0aac5784347a1ee0d1a52bc2ab117520a600b882894930de45514a43982a0db45724a278eb631223cece290f3a3d740c88e5694130694710498f87f20822094c129177d23ae1e888be8d9700e40708c1c882323ac4c786cb032a1042016c1570059280e0a28a02932b1d6c3ac8b4c92e7057c3c449199492282247bd4ab029d073e2a481ce9153001c45448eb827a25ca0efc11f03bd207e29e881e8f930da43e4429184260a42433c33719d904760988cb2822f047408b452f8b8623aa267c4cf0a5d1cd61bc83710e691e760ca81991bfd1dee01c88f713851d2e8c0877b21991b5e92a83f5081651522dbc9190b6e305c1b38bbe8b6f246457344479506111a0e5c1d3173505ee9da81cb063105762db817b02ba3a440ad8e7a82bb05740b48e6c82f716dc0bd816d170516de2db8e8702ba3b4a2dbc17b1fce055c7ce434d869a0e0a2a5c22d0969143e18a8a248a1b195c32d81b0896b079c0f644159bce349c0af8e148663058c5d6406397b6132403181350d1e2954198850d07de10bc20a80a0888f500462740cd8e721cec367874a80c7018c5ed899480c7111c5ed84c90d22033425a850f0872112c0318b570f3a053c2a585068a1f12d42238bdb09921a4459c844b07dd137e1fe903e896b03345ed8867088e137c06180cd17b61a448d3868f0a1e1b5c25a85b68a1f469c36b84c90a1e2c6226fc0cd088e112c5ed84c90d22137a433d4250b6e141a2cbc86701d503360668bdb07124732066ca43088e2f6c98585ad0b2e01c43ce814f0296103406645978d222f6c26480630b2e289c2234a4397b6132422380c10d2202549778073148629849af86209487111c060932b17b6165c513c44b148512061a289c902c61e22223cbdb132a12045ed84c90a0e295422380a10d1e295c92e4447888e141c2d585ad17b61a44513444797b612042838b790272165c2234b7988ee16da240cbdb0902265693a927a89032f6c2648b790902)))) (q (q (ReplayFast.packedGroup 6 0xd0409b812d29720cf208ed3cd0103000410c8081023a0e8c0a7839516b203242738591a27e0bea273c97301ae100c3928b8c874702041ca838d0496032409687491505047608e8080825b032435b8b190176017c030857f246a183433190fc81030864000812d072a49dc8e482e301020e8c245814f16b244fc314897301ae100c3938da487470204125431f9d6e3e040af8d8e810348dc1ca81c1009e0b8c66591c924ee0c7c09682190002053c1c68b5906fe1d243a384e708ae113c2be84090102260c89f83a30c52430401c80d70b2235c434d8b8c8b2327144e0825506c213ca273c14f227e18a44b98d3288630d841ae8a1a87471c9c12a8da513c60c9c697431f825a0864000857f072a49dc8e48ccb05c653bc18f848b029e360c89f8627096a350a18fc0010afe09163388737227e1b3c36984e7089e135ca3242198002038a096c2e90729047602e80fa81c7263469b409192e6290a047d3eb07290006000811d063e053c04783cf072205741bf8749111a07c404d934f0da246c2047c395071a4bbca3187490ce246c4014c6d12845000608e831f029e094422592b1281653b4339913f0da61b5429a8553087a10e42188091011e2e5448c834107220dfc3a48da31a4e194c0148ce102ea09142c880d702360004841812c800328dc43e83e702ea02ac071803500420e8c9f88115213a08640004919863e53b42a98439172a024489f844b023a053c1ca92772392082466586291a660d1448c8789033a05845d38e429a67035c08d8d331aeb050409f8bf49a6739542ca87271f190f3e0608340823b04749e68394863f15fc6c3927723920474060834105c6332c1e792ef03e248dc338831f22b2189c622cc431a720d1406b8c450e4e34ca1e7cd870182332c1718341023a15fc0a7844b2562502ca76838d0d9e1b4c36a855309ce359c0718439079e35d26c3c57f029e0e541c8913f1b0e05f40ae8cab177232848e092d7060a349a6c3d13f08960e540a792b129da503c2a98453087223ac650c62110fa05d48788c8f1942338a656d247246e02524c1c983230e07b2086c26d01864a6c2048ae081b70434087801b01b64e1210cc21920652d665ac8cac9b074b5ca4e86288c3f290c201861e9b03100c65b431fa7ae115418f4d75811e10249a78465048a01040104d6788b6139c38c838285032e9c850869b2095049e09382809aaf502c339917f2845350e4b982909a73265406b87570be534de89f809e9a4f08dc3148065067932e6076885d86c22172623cb4318e6349c5284c459d8a1c8c7644b4b8c420d1259dcf8b1d7e0584834427ba27e28dc310887d0d32035c392827a94b31cec39b820907d109ee13d8d8093531adca0c92ef002e4f4485848fb848e07c213ec7850ef609f44ca875b0eb216dc6968b5f06ba3b2a36ec6dd0f571d544d446dd81ae1d5c96e8b4b14b223ec62240d38dba00e443487591a6e34b40698d3918b51b763ad8755180632e452e8c4910a21a5a148c0d708060a4496e93a684df2cec1378f4705ee40d236cd4ed0e7619c45fd427d84fa035a0abc15721790a463ab8a6f198a305469c8c5884fb1d5c5f742138b3616646e28159188d07de109827d052207dc3d587c081ab1b4c36c86dd01a934f6a1687cc9a671c9477b420d841a0812695c645241d33f634483250d69318e6da905504ae4092106c5030419303ea0589638186258a5accb5902ca05dc7384b599a6605846ab49c5938a05840b28d42967709bc17a82f31e65258e673929a82fb03ec07c805d2771010e062804282d305f40b48d2a84d3258c1348d6692c7056c0b88d568f87398475482fd1d7d09ee6c9816d262d09a60b28f62824f09ec6c6411f824e047c768413382661842000cadf0002056c737402999fa09a44b14025804a2b7c014903284ff360c755816b1f9900967e980251d0d045e019827e804b00948194115822e045213fc27f0f85139636984e087d31b3c36984e487c736ac6ba8f9c82e72cec0b98b59181d046e0708c7a822b0454631811b1cb90f861f483e121920f8c85b415782ae34f40ac8e7882af05ac0ab8d5c805300940148e8a95bf361c7b04a37946e2b7a1f4c3e507d136167f28d951f35278e4f289e913e6029c4f146c39dba05847d142d585aa0d7c1b086c287d30f7c1f390ba87c30f841f490b88b8736147f242038b86080a6d2cf9b1b52057c7684adf95be3f8a697c35d06c227da526ca4d02da05c469982c91a5d368e028804f067936560ac8da89b2739c40ad8e848437086c74e82c91d7d363613f8e349b173e64767815f1b4d36260d48257274d361e0b08e829adf05946b74d859da205ac6d44a37946e056c0b68e76946f3dac0b08e8c90fb28dc43e4a9195462b040538a909b033e2475e81571fb935f66ef81571c15041607d80f9194e04126bcd4c923c90a061408e369aef3e7c76a815f1b59339e0618ce7269d35d60af8ed29ae33acc6c4815f1ef935b6076904684c7076c32f82629ad7057c7794d6589e60d849a04d5b80c202526aac75500ad2ca637e8c9e947f28fc0458c2895ef2ca407580a715ed35465918b03014e2bc25cecc6f014e2e726a6c7571849351e8c281ce9a7743146414d3986be08f40458661223534de5288cbd218a30f2698c177214934b602b8c150eb6305a694c5450a8e) (ReplayFast.packedGroup 6 0xa7a00ec69b19850006018801d004a00dc0008031003a01bc0be9135004a0a8c1748ca702e61484274866501f24f3436786d10daa006c00a824f232e14bc329808100b61a1c3bd40d3811e1c9c839408f8e4a1c8c837401d80620004037801d000200c4012829b05d201bc653829d226a13ec096913f25624434339940f01f6211c22f8065077a020401c86cb0d3a2664393841f04d2365a040c12d213a084c63e85951add01be9f08031804a00c493b80c700de0a94000857b004a023c037c00100620094063806f0102112c0e0804f23920a74930840d03e2056c6558166810300c401280c724ee020415280010af60204012808f8062031c665838b07124ac436786d5063609f2040c02500620e244198025053a00c41c5806f16b2031c1718ccb0712000427486cf0daa0c6c3bd808105aa1b0c87d8d648103369465b87270b6d01be012806f0516494436c406f905249440188025018e332c1c5838924ee06d400094e329da07943d4913f0e72523436786d518861b74694831b01022102018c0010af60004012808f01a605740af8001004a023c069817504da023c886940b188601bc69c80310aee141a0bac15d053a057e2a7926081a70004047852302bd023e326887e804b034c04783cf279a009208dd0810d6e1a14a144025800215ec0128824822b0194033833c81571d5c98240739afa387a037c0c508aa4a6a012c391011e0834069800106fe0c24182815d0a420094655806f221a44fc04d8ca105f6509a037c15d195634ac35b806f00c20732037d23701350096000820d011e0574290830701a6112c182803500de094410f8273015628dc886913f00e6018417d942d077a05d443e83e1022a035c11080250b36046a039c095002e01cc89f823284e7057416f801700e611543378233a796464210fc21f0d12416a10fc339066e031416f847d28610836000852301a6057ea4694ed21b9034e069857b0001034e047800101a608340af81b524ee47241a080c9279a443489f8d3703da18a44b986dd26090836047815f23920d040648b191a561adc0e6d13f0a5e50a20afc08f279a21fc069c08f0002454c99b85231052034c0af927723920d0406494e3291a44fca768c43076a34e49e58629068a187a0afc08f22a60004291839101a70e1c51240ad8e461c9c83c408f800215ec1ca8001011e02b406980e3a3924434170810d24ee44fc3148c4481a70004069839500da148ca7640d38002148c0568395239249dc04780d324aa18a40868c4481a70004291852b266e02b41ca91c905c2495422440ad872a000405680d301c6057a0b3c60d0b8a085a0afd10d227e26a20adc765195214c434484070cce50dc4a181f081c703040e0804f24ee038c65582df0cd2005c00a80730bba09cc2e081e881c71d943448479080d034e0568395239249dc04780010cca038ca71910d09d244fc29082090d9e1b440ad80d3116d056e93b84b516b21a448e4830d0192115c08994db0aee1a2422786a30c4a18040e6820d05e2056c66c934109e60d846c48a6482b7369418f825502b6087c05482950f821f7c19682cb05923a8a0adce131a4a057c6f2411d866234d40b38e72821b50b417140d58d6a034e35b80c38d0a1892056c0010a46538a037c0ad15be056c0b68e6e80b31d5c08d40298376267200ed10d01f24f6c07d4001829e000400e838b00524f3443f4029800200741c2802900b220cc4a04059800200a4a05810c80530004061801d0716053c014809303e2026c00b800d002a34640ae843f23621b442ee8940805315fc00080c3003a08cc1c2838b029e09b414e93cd02ba00a49a4805909a613748e0913f181e33743108455087a0ffa014c14f0896264200ec001005201bc93b80c7054a034c00e87a72561034e13d806f0002031c1718ccb01aa00a4145814f0afe047489f8245236a33740698290823b0004037827b018e0b8c665811c84f7000403780c724ee00a4152806f000209ec323810d8d1e043213dc06f0002031c1718ccb24ee00a4152857f04da1cec9588c0f08b6144206ac00100de031c174406f871e00760148001029e0e2400e821902ba030c06a809b00de32ac21f827b0e920daea04896284f7053c2bf88eb04f503560a780010712007410c802904da053c0ae8c0f08aa1a3413d401d80020e24014814f01aa05cc653812d003a00de17680fa803b329c29a91350712053c2aa84fb023a00dc89f867319ba117c07c80fb003a006c03293bb0fe245cc1dc935d047215f44cc836b00721f443938b8286d74b6c2cc875b177a1abc27784a719362fac4518b96825b36144d7817102b6357208ec57f048a337a06ac17d000209b406a874904da303c39d40d5a26a15fc1c180d5194e171c39d8cdd1ace339a014c001029e0a8c08e802904320dac66582e30496199c32082450afe2254096436b829e0474014887e84330e2443f40298d12000414e82a30126026c333802909d104b63e2840912562f9208ec001053a05f4332913f19ba03e407d801d00ca0ee43e240918e4e3e22040cbf306d61d6c3ac8d2d06d22efa000c12d023a0204000814f10fe0d041c380c9111a512438c8091112a1d341d98aaf12e6035c2018b8d0e4650b46d24091829e21fc06492771a6e44fc17d897301223602096c11d010200040a7887f24ee)) (q (ReplayFast.packedGroup 6 0x2f4455b8c2702820db495c884323122b5c3ba8a2f094a2c7a0a3c2010aaa0f645728c91198a30545218351092208fc4cf827d028d0f661ec84ff18ea15c464e8a4b09e250fc80044ff8aaa05042028519107e210c8c4867d0cb215542548be109fe15c45f644ffa3b212f689f8c0a895308fc96186c912d50f665688ac50282464c68042018aaa035c18f8201156a2f3c61e852f10861dac8c4889f22324b0a100c67b0aaa080433d83d917ee12a42b88c9a8953248413d845f94a212945a143d98cb2155420281410a321dac44f92fd0d7e1e342b88cfe84032a945678371082e10144ef8201094a2a0218fccc718b6324c5738c170282101418f8659092219f411f84a9234500de2b8913f0a9a15441ec92ed233e033c1bd91b921ba4cbc322838f07224b3419b845f0f5a18a401b43d980ae243429a8555097a13fc3418d0906b21d1444d88992366148c297852107b2326a297cc25257630f2290c72d0a4214bc24b91e68a5f2d0c639848f14b50f66a7a814107b1148e5bf8b8b29ea2e82290ccbd29ea321225ec4bd09ff1d5408344bd86b2035c55a8ac9159e12f456142b385663e7a1e9c58d271a0faa03bcdb1239a420c264837d00ee007c1e984fe803f4cdc00f41cb83962fc2288c30b0f6911262b384488a1f3ee43938f9082cf19040b340318c8200c2106c641041900a632080288087190402140258c82009227dc641287913be3208ce689cf190457044dd8c824772132c64104c9136e320929a89a71904a15444d8c82113222fc64108bd101e32084068657190419544b98c82177225ac641237501f6320807c8207190408144af8c821fd2188c6410621085e3208216894f1904a1144958c82465a245c64126a911c6320910288cb1904463445b8c82194a224cf711ac211160b88f9e887f15d42dc443d93be27344e984cb13a90e8e1d180d688730504a5243d99586319c1bc83d8886f336c89e415f8c821a24322865102bd00de54681070d3200da20bc1430c79007e00c801f082e24ba0fcc1f9021110ce3b78a9482bf057c232407390fe02e4039440d89e227b4072815687f3074444743eb82ae1c9c40743e182820ce21dec37111f9034e0568a7f2165023e04780d3214d0ece4f784af13310e8e6628b9f03a62fd21a8c5550282145c28c84050ae230ca19ccf691ed6107c6a94125824a4c7a196c32d1c4e06640ca8dfc865b394c7ff41f983f21ed218fcae706da305a18dc73f0e690c2643e8699146d0ace35e818f032a3c120d6c6410c424eec387942e83270aec15981ad03263c1a0fcc19b035e07e470f41a7833606b20c6c309031a069c0cd81af1c090636184818d1ee2068c715430986120c6c5048f668637063c0cc8e0c861306347f743058666065a088c0b902221042170c26d24c1044608793db02210b564b7810685930d7c32d42958a6e0a52159c18f19290a7e072887e853718c425c42958dda1612142c28503d50a461b488da8507143c0ae427d8cba1ec213dc371050509ce291923884d313a4310424da8520e52124c5ad05c509161fc85ab268d08ce9fb80b90821087e1af86968427014c026848a839b07347d04175801e05d2106c0c50872101a0fccddb02ee34720f8d39700d507366b181711ee505d602780f482cf1c649b384db22d9057e344845702061ad2040cd4f1e460564786406f8c420bec314842307f622fa036cdcb1ad63eda035c64100d601bc000808106024bb40af86d5236201b20afd2ed17320d5c325824d11f6339ca318a0081030004035930280db4bbc04d9261140101ae0378071000201ac93b80c1286601b447d8675227e1cec2918493269e1fb415f917d03d20e24448406b80de0004040816700d6057ca76416780de0004067837b18190206000806f0102059c035c315140201aa0b3c06f00e20a746564081819e437418a923680df020436f806f0002193c1ab408181024fac0378173005200040afc10701c71eac02b408180de0004974808124ee01bc00092ed24e200a40719123071a04ce06382a481c749dc037800125da49c48e48389227e038c18086290afe041c4b982e1061a07e409c8244810301bc43f4029805201bc9748000805301bc000802906a61b54274402980de000401492ed23924d3493b820507121a2489f8bb909d2199422786cf22561aca014c06f10fe4f34014806f10fe329c096815b0e4e00e4040913509d2113c288402980de21fc000857f00520e3c2198d18805301bc43f800125da00a40ad83850266346453692fe82b709a44ec402980de21fc653812d226a000428e83230e4e0e5401c808111aa359401440f9970603e470e819d1e2d03e60c581891be501be320800100de148c0af91c924ee059c07c913f107218a42bf92d702ea49c40ad80c70f0a0a920bad19f0e3243cc994415b82ce0e3207cd1c90a4611c407c815b0f89059e0af91c900de148c2388001069e44fc1dc85530ce210242228455086d057e037800102be20e402b84951885057e29187ed08e248e434480f90cce01f401082bf05660d443288391062611e43e2860d07d6056e89f83b881f3148c125406f8962538c000911d24ee06d41c4834f224244fc02b873b03da19c436e405b9dde05dc6e340378baa25642ab8a1502d6348a018c017001a005412485dc804b19a4343929b018a) (q (ReplayFast.packedGroup 6 0x22940c283230106022c52881d3224e0fac4ff8a3f0e3215c408241b986e204fc348890913d624142108b432212022c330835f047a128c37d87e9037206dc899880d0f6618cc341842b04c243d41d49066850b4e5c2a8854d178a2844581914104eb44fc5f8420197aa10845918c73027e0aac37d841915750736332853517f231d409f811b14a6345c1af823d02324b145a2411b894a1994958829d0de60e5410a82750532244c00b82df023505ae2a6814f028205ac2b3835102d615340a782d70a6a05042b392b90ed6227c42191890a9a15449cb8201039a1bec97e828524e62a5a142caff050a279a100c1410ace4ae44219189040203b4939829f14361beca7a89ce84034e5c4219189107e20342b3814107b20dc41008ad713e50f66202939713ca073c89f8b0685af159c0a085510a6a0b5c1a8c4a50cca1544958829d0de60e5410a823304ea0a6448985a1002e046e6ad811a85af159c0a082d71782287c884835f0fd61dac21c85190d8218cc2f042d78282159c20285190ed6227c4219189272e0b5c9398bdf0df64bf454c42d7960227a4142c37115ad05ae0a0854d029e15440b58285094a0b5c5e88b1f06ba03b4958829d072a503c73942d7850a05ac2a881412612210c8c484a525620a743798391042a0d940e888df16aa1dd4605428582d615441428bd1145e08f4248872f272e4c3c58f8c5b01da17641558c9f12021f9c96386f918a211cc62a428582d6050429a9309107a20742489397261e0a1407684b7053e20f43e58a1d14e2343c31c4285a72e4c2441f880d080a27d40e782d682d7154429a8be102d6129459782ab06ba309c958829d19261bcc1c88215190e0d940e8865d0ec202320b5cbe1184e199451e9397082e0d7c11e821f063a2cbc33b85d905161bcc3f486b508da13320acc2a90bf1054e00480570a9a1544084939702d60a140a98b1501da4e5c58a8a2306c244fc0ac8c3682a7015c210854d0aa2042429a854d0aa20d440769397227e311c27486d51732054c04583611b5234d4393940f1b2d054e37d81b113ae0eb497e889d1136481440e83a10e46054a1a8d39708422d0c37d9397227e2cf453c92fd113a48141d0847f22cd0a16004805702d615442a6853506a20caa0acc4e910be076c36a82851f8e2e6422481591af50cae2488109272e159c0a084390ed6227c1ec844501da4e5c89f885f050a1124627832b156111261b081db2a064f847ba4445963a1bec97e8a7487b3159c51686fb25fa27421a8c0570a6a15342a88109092210e43b5889f107e20340a08567080a4e5c89f83510116073c65c8b53065629f21a8c83d103a12440d883ad130a082c4f9416b8a9a15440848351183605049cb8b11143e0d8489f8c1f09d2217c0ed86d5050a2e647e38f751af64f840b5950286a315342a88109272e0d445918a3301160d841ec44218aaa224a1ecca33272e2c8c89f83d918d90d462a68551021214d41a843d989d2217c0ed86d5050a2e646bd4351880a159c0a085190ed6227c9cb913f09d2217c36a828517320d441ec808b06c243146d48c85157e1c6c97e43d994760cac4e94351965a29dc195c6fb25f90c7e2df86810ef10a7e045885c84673dc47cf817102da35841198e7c82b70aac07693e8806f217c01b410990be19cc12393032532244c02f822d233100de89f88cb25ed00262a8854d006e1684084814f0a6a00240ad81cd0df61d546118bcd1876159c0a08be7193e143c0918333163507366128bcf187a12442b3814106e252941a88843094a46243ba8b1c82b7053c62d8c13187e309c0a0925718661c640ad8335264619cc958832b09c900260a785350012073414f8bf5027e31c406b913f02b6518465d8335075a09447ca835d076d0a7e0a080d70df6053c236913f053e44fc20280d702b64c2419a9323107e19cc25292630617301c64f8b50853f053c402877f19061e4418541cd81ae3244662814109224c2441f883d240a20746488535227e183c6714009829e14d432c80090eaa07345fb813f04be31cc89f9461197a0eb47ca425f86ba0d7c22f41cd88da050412f913f0399097e202846d01060cd499184290ce64ac4403832b0d9e1b4c85a84e1261221d463341cd8282053c14f81cd080a4c2441f883d1086203440e9189085223946048567107605c47b841cd829e4fb42244009829e14d40048c7517f204fc663846d227e056c65f8083277e0eb412f40098cb2053c0a0831f0012056e89f815a801310142368083066a4c8c21486732562201c19586cf0da642d42709309001231a20adc12d0e461c9c0e6815b07f62052185c4050a323dc441f880d088a10a2084c0370b4215442a6890d227e217c27f830b02110d362b3820a8213015c3da887f0e8604241bd834d084214842b383d88a43015c4248c470eaa31c49788cba884319cc2108187052e244a185c30b26060cd227fd3e1279a03ec9818b5a828f08e489e919f171500de2dc85510a9a14d401b814687b330f43aa8c3a86a314bc516884323124422100c84323124424105913f0361051e2dc85550402051c37d835107b21a0c3aa8a49184630eca40874487b31d5455943518df60d44341875514921d1444c91b307b22fd46779133076d0f662028859100a14621a8c75515822b34105913f15b5051e2aa8147187e) (ReplayFast.packedGroup 6 0x288412384dd02110b769cb8b13058e199460c8b1705ae30cc128913f01da1cec17f8c2d236a540c29a8c2901f604c419542d7907230c45e18b7519d20b1e6158c31058e30c441c8bc316ea0b261c0806b24e90b1e3ab8c32858b3f140124201847a080215dd0d30aa2121459f86f3118a474435b8685061e0fdc00c862500be024a106c685227e0832148c6850c2a175a142c48905b9098633c890c84bf07cc2f591ab27fd083e2cf85a3005508369cb866529da0a7482d8503041a027a0fac23f0e1207cc0fa420185560d6c43b41e3853a21ec8bf8406839b13542ac41b98e2e509a0c7c37126f1062e0c58e931bb60694736418b831e37a40c58e7c831f06640c78dd8836f04fc0a08bf8834f167c012419b8142221a0c9c31307290616050801900f6297a0b5c5670ad232620a9c6d50631046e15d81a703250236545926b159d02063808728804b0234004811b0a9a154429a8081011a002408d802b02a6009401587410a9a053c0b594b90f5d05ae09f87310a9a14d49cb94b90f1e05ac2788d511a0e33b20b5cb43036e2942012c009023615340a7802b0aa21994012808d02a615343a08be30a6a4e5ca5c878f160616745b28a1117ee03b4378832706c2535420641538e8215345ea8c5d272e52e45918b8518e60d741b48701100203fc3f387d70e510236004811b005602342a8874102a60614a5c85510a6a4e5c3c78299033605aa0c2c5510a6a4e5c3c7820f143d054e5e08bc329722d842658bce82232c342528a1a811b002408d802b022200ac0a9854d029e52e404640258d0e0094a59408da77a210c8c4883d103a050c33286870e82154429a93970f1e134c0468185081a2bbc0db89fc811b0da43e4808d13c5061657d81b7140d054e2a6814f2972050c33286870e82154429a93970f1e134c0a98185164228c41ae808b1ab106160a1849709821bfc0c28aed1a5e33420c2c6ff092e22d439082c482a728ec5c58c6706be08f41b484970aca267a088c11102824c2441e881d107e20343a08535272e1e3c1ec862b0401044639786650d0e1d042a6814f0aa214d45e9939729721e3c0a084970a2e2c045b18a0d09a62f7c41e808b19e6206a015c1530a9a154429a802b01032f1460d8731187a029c5bb838110561d3c58a8c391a1a30a2015cce90a6a15342a881530102053c088813f029e00ac0c28d5101da0d747cd8e730e4e4f347c441b786ba022c0d6c23d0231061609f8b4304be2e8407688010fd61e640c2808b039a2942015c13f0dea129489f81ad0056029c5cf89ff04c22e6a015c4a501ae29445d0802b159d044609f8b8506d231cc38081111aa21dd43f387d70e5203fc8418c5c822331cc63882c10dea129489f86c718da06b4130408197aa33a45fb8b65029e15d4841811117c60f4c07f84f10101054e2a6814f0aa214d40db81b902a6083c0f1819b19d20a620cdc23d06be12440a080ed055604642ec89010fd21f9c3f59177103a1f2c3b58799130a439c95c851b03020e940e88257033606643199451260e2ac20f1c1e319d22d82107c14117822c4411e85d90fd61dac28b8986837306dc29a85510a9a053c0a9814f028206e420b835f047a19dc163820f110610d49438122841f0d7c0a0808b04a215d49ba90830222083c2b28d60837305040458661080a0a14984883f101a06e2142c28519d22d8a142cbdd0cc210143978a9926ea08ec14783730b2d06de29a85510a9a053c0a981b70a9a053c2a8853519d20504142829109220a6437891d50d9e1be495882c513f10a6657580a716390a465888a1f16e630941ae92b1064e3e6c7c486f30e46349c7d04285839a282a0dbc5350aa215340a78ce9036d080650d89e5224e283a0dbc153036e08040a093091086462441e881d09220a1495886f30522048c14c919315ea2a3c14fc23f0bb10a6657d8cfb17610a460a08369014e13640468a80850b210c8c4883d0f96207424889e301da1bc431c88a50bb212dc38f862284030504984883d09221cbc0e689e3143627dc0768327103633dc9e68d02836f10140db81cd942e4ac20dbc14113f6278c51d8a0d06ba1bac2b18291210628c20a9c381094a054c0e68581036e129437a92c5227e18fc0d6814104022d840918b7b16fe09861af860b1f4106b60d682fb175508060f18491047a029c45185550aca1d9c61841e3979e132c8418bc2836f1cbc5e08c2316e6050c1af913f0f920ab47b28d051f36309460f87e923121c6c0db8721240a1b3414884fd0932078a0e6ca0b143e0e040b5c9f9014e28b20a9c3810282054c9848843231220fc4068405094a05ac091913f039a073c4418b68839b19644fb89cd0cfa12a20b5c14102a64c2441f880d080a05ac330808b037310a4236843e82d74b1432a81412612210c8c484a5227e10f40d884d9103e286c2788a0e82a712940a989fb16c62e24544867d082d054e0a084050e5e054c962913f0c7e0c840a0840502d608ec0dc8bd3005631920dcc72f092e159428b88a3107e2f745ec867d085905ae54c8ac105922ae20a9c4a5147228344e9867d227e136411f81b1085a1fa208dc839001300240a98551023615342a8816b039a15340a785510a6a4e5c10082850372288c58a8421187a0d7c37d8347155906e61b8813f037203b41ae87750fce1fac40e87cb0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0420787e7103a420c8318b36861f06cc586813f227e2d4c5a1830f007215445968b1d261209f44219189253a2a02187c1b3029e2d0c586813f0b0206ec2ad806b1ee247247cf93eb021a39f47dc81770b2a35840188fb2860712442029264836706cc02b41a78b46069a025c41f00950b8618d843285b7470496b82fb10e50b3e1b8836d156d0a6e37884910e0e0aa414d42918cca12e20c5c41127ee062a0b6cf711f3e05b40b88e7d1ac24fdc14842c58ace269a148c44b082101ce1598f651f3e4fdc0cc80728517150420b42878c0633d212fc0d9207909165988569168907d61fd887280630b7c65593450cd200c20f9c2370845073623e83f0833b1a348e0845b236e31020c9c1bf037a01a20c8c859107a207466482cf11c9061684b841f213d04b623f83d681f3199c2048689246e129c27393b2819b0064a3140cba1063192037d08300570e24065850701a200ac2c794e30b2500ae1c480cb06fa01bc015868f0a0e03440a78483013a04fc096806b0b9d032e2ba9057021e4dd407c80cd14aa09140c240779522035a015c57b00560e141c4868f1b62104c0c9846708d6032c1f68076830b06141f74167a10615d40b341558eb6048a037c37f06fa0e24037815516ce2dbc0c8875b16d9064627486cf031307c48f24155821e05545b6416780c603e20aad13f03ae415c5b78b6916ca2d8c5b081412325043e34384e929c61b3c16240f9804a16d2070c227039901be03786cf09d20df4037870f01d61d1c1c2838901c244fc310810f191e03e4603410f9326064c4dc40e180de1c44367837f021e4ac4176406f80de469a068c0e1007101be068806e81f318243028c0881a31d241bf80d106fa03e492888f7239d03e61c4815d043202761b584ef05c101be1be8389013a03ac264868b00de062484180d709922fac9ba806301fe00e407c8bcf08de05547a985991e4105569a383fb07da32c2037c38906fa0e1404e80eb06fe00ac0c8806e81f34d8c035406fa8ee01ba070c0e1014901be9ba913f09921a2c0b381f300ca019c1e587ad1eb617ec252815500fe01bc07c819d0d3907ce264913f076243049ae8459089e089c3ee84d518c205542ac85f701f21a74338819d864e2c14585419186fa027407584c923aa07c20c4d4e3058a07c20b3c0bd0142117400b8f5a813b0df41c4870b013a2a9489f8aa10c0e059c55191d50eb62a7a0b3d13f15421a1c14e939729c60b144e78a730cbe2a640ed832723ea1caa04ec37f0bca45241be838905160d940f98167227e302404e8191053a4e5c0c48a1b236a2c340ed8fc2832317943108c8f03390626604829d272e286c8da8b0d03b63cac0c88e2e813b0a2c1b2809d050e469c3018c8f08ae18ba0b3c1f306fe17948a4838506fa0e2439f828b06ca059c04e8313050e07d43928f3103123de20fac7251f95059e34081f30bca0a2c0fa83270e4e1c941439233033a21843b681670476097c7e784df053a1aac96289e484bf0b6c0c88f331e6e3cd41b184df0b361fbc34888630eb907d67e58e3303223cc20cec1f3033900ae1bf837d07120a2c1b2805300a200f401f8529005603ac469891f03e6251c89f8625127a181c0cec2871fa2064479c402b870a0dfc1be838906ca14a40ce8929007600f40288053126244fc31289270c0e26e4015829d03ea4de4456402b809a014449682a50eb653b4491859f00550676294825f033a23b405388d884bf26f4053896c833b08fc156870b03e61a040b387bb0f721f5c3f2830320fa00fc01d8a7b033a38620fad39711fe23d40538914832f415c0844167871e0e541b29224814b059c63f80a510722f5a0b3c1670bbe538c63d41678e7e0d440cb81670aa602945eb8217048e01ac89f915e832f328c0b3d48d157a0de40528bd70826059c34484af183a28d404580a517ae25a4332939708b6134c592806b0dc20d3c1b0939f1b71059e2ef8c7a814b0a4463d830f157a49a401c80a5170e0a4463d836902ce097c63c870f24be13242aa8167047a02945c381f5164a125c451853529c9059e0fa8b250dea4ac451a40a5814a0a441a840a5a4ea07d4592837f066602940b3858d032d0a460fa9397164907d60fa835103ea31fc1b8833f0ef60cac63c871705210cae1958c5f03ea31fc33f827a865707d463f8371065631e438a836f18f60a46148820d14690a4601c82c104a20a449bc8c7686df07d4187432b83ea0cac1a8c30f18f50cae1958c6b06a228d42bb81d903910d4655e823f065631ac24e81f518fe1c0c33f85bf06e21cc419f83c704a20d6c3b983470fd2155443884010d1243e4332845b00fb01f461a432b83ea31fc38182ab028a159c20c8abc83eb420c1958c7b29722e1c62f836906a231e41958c7b29722e1c15580ff06de28d41ad81f515790dbea5c8b870d0e13d430185f115790d4626483510af631aa1a8c32b18f62af411f889506ca52e45c382ab11121f9c3eb926901fe020401c432b86560b241b48b8686570cac1648b86865700e455e82ab064e0cac63c8609252d0cae160833f06470004264430f8d22310a14dc29b086d0b7689f92b103610b1e1638c2f05ae30cc3aa8c30858f2aac163939716250b1e163847f0d120b745e1908114420b5c619836f0cca482c3018c19182230b492a854d1862342c61442dd85ba) (ReplayFast.packedGroup 6 0x43c5c2832706ce1ff41918c6e821f31cc89f8c6d04e631d40158c710c16085c5ea813f041e085c5ea927509922aec5c2881318dd00ae34387411af220cc332810f00561342139c551042e2f540d38781272e2c8c1ae814f06e204fc7c9807307122c5a10bc21718e64e5c6388839049f1d5463a421780ae217c5918c730eae1d540528c7109d244fc82b81090daa31b40f58c1b14662e6486242138eae0292101c75b18e107ee63881938eb602920afc3b1267a0e5207cc60b093d000e2b883d1000502fe05f84708017085c23c80f902be002a006c00d032507960068290803f003400f419f801a0a120cec00d0975066e0068cf082eb003430e416f801a142a0abc00d1005052e0068514824b00341a44107801a335a07ec00d1221024e00687fe80ff00344a94069801a2542029c00d0d710146006894a80930034024404f801a1b82026c00d0911010e00681fa8083003403f403d801a147a01dc00d239500b6006893e8053003449d4021801a24da009c00d126500460068020801f01a4006c00d009a0044028800f002615bc02193030549004e007800d00260104008804d00a2115410984b50549003e0068041009e0134028805300524fcc60288fb0cea00b4027804d0052003400981c100820044007803b007a15bc24982d480530034027804d002607040208011007600f4014856f020e25bc021c273008100a6027804d002607041c88013009a013c0e0800f0052004c008821300821154007867108c90036020801300d61bd4007800d0296013c02681c123620254014402d88aa010a009c04102de00ec049803d024a03f42cf85a1009a003400980530a9a154404a83b502ea055c4f783b3005a25941f0894c82df14d4092809302ea0572092c0410ada48e2049c0410b4616a40cd820302ea0034007814d009a0044009803b007a0144029925529da05bc1dc86290126102c0928549247a067c50989b107122eda0cdc56d008105be008897112f61d544ba41258022255c4af875512b50106020816f1672013c026803b007a070420881750a220492020d1df001a0134020819b012a05bc59c804f001e00ec01e814d082216bc07a88c082df1fe40b7819d106247520cec00d009a01040b7819b012a1fe459c803b007a067427181e51316159c4bf841302ea093c2a68612849f16bc8df41e580820034026816f03362ce40ce803d0ad2257c4bd854903ca16bc67590c3098e3d5a0f2c19d008200ec01e832d194a12fc26181991bf105be020803d033a138c008831b02de15a42af89aa82df26042b0898a824b05d4020803d033a138c01d879d065a04940b784ad12c23fcc2628f26833b0134020800d033a066c371419d801a013404a8011007600f40ce8b39042616ac0ba8612833b01340278041007607042d8846282171a24209846a807f2684052402981ea21fa008c04f009a0104007800d00220144029803f29c64e5c0f2913f09d203dc04986cf0da61b540ce837b247e1894014854d029a0d5c10c8a6c80530144027837b067a003c07b804d0082014c0e0802902160344284887f072a1f3491c834f0a4e12520cec04f009a01441a98f1d24720cf42a681c1071d00fe007800d002219949cb814b03ca093c01f94b9033a0cac1a388d3129203ac396823b0aba1a2449a845b0cc21004209831f12721dac0a082c4868f0d1c47688f111ce1bec3ab867f11c244cc2aa886e868f0d7c1a3891d061e1a0c37d89210bc2240c87d890a868f0d7c1a389cb137a1a0c38189210bc2262487d899686a31d5c068434786be013c026803b007a103c1a381c106a10d1e3f492050fce1bac155835f0e6219940088013068e26fc4bd85bf0dfa4b1c52285ed091a26dc4cd8b6b0de645821a3c04100761bec1a38555244d0cae01d88a7115e232445588cd06ba1a0c37d83470bc2158445c8885117900fe0f29397007e229c19588af115a2324455852906ba0c9c14988c283cb4e5c006801100a24ac4a76829d281a42c416f8d36807f4e5c028804f067a003c00680f7009a0044128809303ca0d8c1af803f11a223d41b6836b07b500fe9cb804d001a0944049836306be0144027833d007e00f4137836ba72e0134006825101260144007814b009e03dc0298219070614a4467913f0c490d8e028804f067a003c006814b01ee247c4a388f9064e2d62195c8cd065622b21a8c1f108210cae45781d311910c0e0ed8c008457197418142038aea2ce20cec041007e1a141e240bd955e2b6423340038e2a1a348e092d7280608ac1fe819d0a0a000c4018069244e118405e8b18833b0674275812f07864b5a0ced2d707861a34101805d033a1184231864308e1067636983af033a4e642a994ae833b1b4c96b93bb108e1024336819c8007080c96b91c104561c54346940324ba141496a880308c2000c32188a909aa1b4c2f14203a5ae470411587150d1a500c27b80070406128428286ba850f0ab43ec8287252d0c6e01d804116722114109415f89ae057a187c8690e7606cc586813f227e2d4c4348915061e15342a78b2d007201ac58e81bb003e0eb41dd831b06be1cdc4f986cf065651dc5af432b86e215847d68ff1215a49dca1983891a6d0c6e89f830f0a9e06cc48a854d00d6007c1dd8b53165a2c741d6803906362d7c2b09098863744fc5a981b3161a)) (q (ReplayFast.packedGroup 6 0x47040dc8c3116fe296c13081b282273554010410380ae1d64010c0570042415c01f802100ae1144025d057272e01ac0ec4035a7d64f840c54021806a012c0d38261052644fc084885f03d6008402b805909d21b4c06cc665162e1a2423f920b11520a840818c970c49016606b805901b22d0458d89f116a2124420281411a8e2b1a06cc0ed01b206c465d856706c23b5206cc0ed2a06293c1a68a2a80b328e45958c830efe0d840ed9022809700d489f810910be09840f5805729c6447439c830101ae0dec372813d21ba048c16b804b001228e469d8b2a809714fc0258b1b0ace0a6a025c4910a7e2b1c41f883d240a20743078b510ace056201ac057049611444d140218212015c02c8021272e0984213402180b2155442f8057107244fc1ba81eb0b02481c0b58b170d1211fc5ed94e30cca13a415182a102061ac41f982930daa119c23193130ca20734010842323c2052c90e800d01b2044c01a8191149a03b4531827f03523f8474d821107be012a0c8c5670489016642f805929c619949cb84e904960a4c0d3913f0d9e1b545cc87b50b5a06f40cd829105860c3c62382c506c206c4516819114750b1676a8d6d1b590b0e3da82c51aee1c9c3919071058642a2162c2c51a82059439387231cfa3b1c1618efc858b05840bb8d610e4e1c8c6cf8dd5058749341c388970c210a466e68d311de9016606b805700b2035c89f890d05aa0b0c322882310be07ac148805702460b14180813d21ba0b5c940831b158e0bbc0ac8b5086370024181c4cb058d0bbe563820b02b22caa16bccbb1876293c8628b40858b035c09186fb0e5a14d40d382c5054e0b5c64c8cbb18761e8408742d7a5021d4a16ac6e90dd61b9c59342c58c8a2e641ab87b5273a16bc19242c3a27e217c48681eb0522035c02b8cdd0e6e1cec0d386d517322b8c14982ef0f6a16b41c383890bb61f3c30181b1149e28ac1cc8a388527329c9f5802485230dec0fe92ed233e09e48f187870c8a194466e911d034e1ed42d7939d08cd0a1e1cd85fa850b05044d3427b8a7214f4052424f8c0e182460341ff8a8e15242a080d103ae043a096c125154a07fc54f9397025904960ff8a9f024a2a6c2af8aa5049e2a9c53986ff05922a1407f86a91531093e552824f03ff07fc54b8189154a09ec55184a50cf244fc4e78a99153a241c550427ba72e06220ffcad5031329cc0c481ff1532153492a94ed1542273c82b9141152d07fe0928a9b153a15d455381ff107a2a644719057152d07fe40e812515362a9454c853f224d06260928a9b031207fc2b28a9c83ff2a64539854d0bfe23bca7681fe831329cc0c4854d280e17fca768a9903ff4f8486e8a9710da273a0c4ca73024a2a6c5528a9d029e2a640a080ed24ae329c73e4125824a2a9c388818923aa2a7a0c4c125154e2a942c0812d02931c440c4412d8eb62a8a092caa5029204941278665162e482c11a9255025a000c9ea412584f62a7c0ff8a9d0ace09ec54f8551152e0524332920b0c0607fc54e8a9907320494550427b8eae2a92127c757153d052655287551545010e0a4804282ff106c067411b81da12440a0817f1cfa0d949fb93eb0235033e003824f20ae1a4406789c3291a053c3ad8d2d094a0d0c09f806b061e0d747cf424f849e001a04bc6cf012d093e82b87aa820b19cc2258c8a800f19cc0828333019e093c17f92b129da44fc00493cd0d9e1b4c0d3827b0eaa001c187427b963e2f4461f80ed06ba0504139c14f1ce5093e3658759058504161278759049e177c25292b129da44fc36786d3034e04143aa8b1c820b033c003c67b000e0b1c13d8d10800f00240768691020a001c31084471dae1d541ae8bce849f0b0c624867300ae316c17f84a517a2002461f8b1f02860d7464f814f0e3a3e22109c23f06ba0aac435420fa572146420280088407156c0528ccf11be31220fdc75b1925064e4798587045500260978c270012420c16b4009955204bc02b8bc1047e309437f8c2703260dfc5b982ad001202940eb810f0aca125c45188d70a6a1baca728b10801330943ad8008832704bc6128c27001226940c9412f80121d546124009984a308c9cb8b11001230840978c2700ae1a1ca5c8bc116e60da41938aa9050e0a4c1ad8a1e825f04bc1bc8aa8825f44fc60f8c23272e2c440978b7303f62f040048c21184a181c6088a1f053a1d5c6118b17014907ee6119397162244fc1bd80cf233e307c50f8a691a9104be6128c23272e2c440048c2106ee0aa4193913f183e1ff45544009984607ec004812f014a0f3496b861b001a000c23f91ac825f04bc6a68c26825f420c004c009184e1c3c60c8b11184a04bc5b9920927260d945e080ff01021bdc3ea412f801252e46134009983219942b48203041a066c0de8009025e067e0d394e280131cfca7185ab001104be332819b037a287c5888685116e13e42dc91b50206307c097830283370154342819b00be067a02ac685090e0152101c213184907ee9cb8c22821f043ca718c7318e2093c08794e318e231cc92a8c6d0c16085c5ea87a929ca53b41b28b23182228ca087c10f014a31cc0fd875718e907ee639821717aa44fc6368203170a083c0fd939710662c8c1b2846883f731cc08781fa840731cc08780a52972080a107ca331576085c5ea86c70556129489f8c6d18e6) (q (ReplayFast.packedGroup 6 0x641888207077617dc1ff40dd818e0a9495886cf02a5036e0de806720ae251206cc1bd07160e243fb82b706a6036409994c101ba219a06cd19f0c8a0e2415b8353275a06f41c582a1033605aca65831880ab06f40a2802d02f6015427486cf0712069c1c584e90da644fc15081bd0572036406d40558cca01520d0d1df029d05eea71814482d7220438b91ea828b0e2c1c481450e7253b436786d529820c620a2c3890716052c0b489a520ae44fc0de80fb034e16bc2d6854d028a4cec017867309f6119a0a2c133046a05140b58402828b023c0a2411d823a0f8a0b4c14b07160e24116816902f64ac489f86d517fd05a60a5838b07121b3c38c8717038e0c5c86c801b25620f02042c085066205a408e410382060cbc0bb8db91a4206ac6a5414b8dea0e249cb84a5026629040a5833a83270e244d241918ada053a0c1c141027e2fda0b5c15102cb1d54013c851063a302c0138bf882b3053c89f8b5902a21d54393831d23fa01b20a8c431061d0516187879b03520f6c823837114362f3c8a08c08816342348458ecb2112421c09080b1072e0ca2043c44b02e6051405d80872695052e36d848a828f04fc3cf4145828a0f8c4f081651a7d051673d8d5f02ee0f8a09ec2b505a104262d7830c807708d401d4103a1223d1c0d58e4081d341dc0d58e3e81cf0abc06fc0df034a06846fa40df9c1a06ac78340b1a26e421a042c841082a0f8c0d18d5f02ee39ea005c5af0049001e00380030b92002c0358fba8017172400180071f76114c0d383be800f001c042800b00061724289853f01da015c60a8c17036e053c30580b10aa239ec7df93bb01f502c66968c02800f02140038b0e810b0cfc289814f0109022685a912d278204f2042c145067e000c82b89c30002156c7cf835d04b9002e00185c90a262cbc0038be1029e002c648905703f60292005c35d0286415c00580a50ab63e7a001c0270006001c5f04027804e0eb40588085107a207400240858bde009e0018bd1000f144c0324003800e02c407385cd01d220640018c27000b124429f8984800703a440c8807000e039c2e680b103aa172c01381d101be172400184910a7a2612001c40512f215040a18b4701121094041808507ce040c3f5876b15a613044d387690932126c6348c7f000a000c40b86af08e9040e33985d9047209da074c0b101d244b414f8ac481d302c4074912d216a309c2ec863b0279039e081863b01ce42d40848c27027b124429f941c8213039c081823f158a03a685a93bc81cf040c12082430c5a02c415580070dde21343c987c70212174c0a8882d07560e9c4bc854102860d7416c82d301d2039c111875f03061d8a081c0b1000e17240818491092e002463484050a82050c2ec87eb0ed6269c10180031775040e08180b10212044e56991950bb104263e382ab184e0d748734103816244b42ec40df8162172402b831d01be28bc21d8bd081bf172402b831d0162450402b80b1000e172418e80df14e2180c3058a6f0cca482a06fc6ef01be19740ed82951385037e13d8a3d14ba064c2c488f2800f02c428980df184e03b40038a2f120201945e8400781be040c05885bd0282309c29f84910a262adc33e810917a20aac1ae82cf047e33e442993c502b6280c3e387b90332001c452828905f22e0206fc0b10226124406f40038aaa051428d848d0005044e08186910162172428985410282019418e8be1029e0d747ce8fa10aa618840d392b11f3e01cc36985650b5a4e2c634400380064e2a081c103001219742028c91016217242898065063a2f84155814306ba083464688371589040e058810318b203b402b8c5b17a2327c48086fd145e083462a4103892202c406fc3ad0a7a0e8442a8821130902c658f8b2f01620e8409e884c81632c7c59780b1107e17ba058c6030b922cbc3e9865d0a7a0eb4202891712364814406882d084a4f3c10e80b107ce044c06f87a30ee2040c40c813da16a17ba089cb2f075a197440684050a7a109423685bd12d61a4c33b894f16b9040e248853d075a239409084b281bf071412981dc81bb220418c406580ae008433d8065042e03742de85c90cae037c82b810904c2002498e84050eaa28ec59681db0ace040c42685d10d5e044c89e8b8b06f607f438b93ad223a4ebc56181a706f2409a089c0570ace415c004889923660a12081c0570e5a438c0a3886481bf038c01040dd80ae0194010913f0eaa3212032c02100ae040c4d09057227e04240898261061e019465e8c4f0362159c42c883f0f661d4456e40658226015c08189a120ae04240108065227e311a032c5bd227e143402b867b00ca14f41d6856710b2332441f876b101a25ac44f823904a644f48cf8a0680cb12443769057145a2ad4147805720ae159c516913f156a08ec09e814b00c20194033847b01be03743a587050ae230c206fc057156a0de433d86910e5a1884211868d1162467c5bf913d113a45dc21680df08021efa0a5c5bd227e415c34880570e5a052c97e80dd113a226c30188150c52481443c878304620a9c16881b282971c1c381870516fe314c618837b23720b6a09ed057156a28b489f869100ae0bb43d683b101ba1c0c3828c5305b630c206ec23b00ae0de482b92fd2262227444d81ef240a202409e8c530eee03745bf8279036504f682b80570e5a) (ReplayFast.packedGroup 6 0x16c045808329c6000404394e524aa01b451c807501920384a0380df1c2a3e0c34d8fbf26da4eec3108f7703ea17947bd81c303ed03862d4806a80eb28e4000925513924eec17d81c100ea037c0eb8a3b0eaa28f206fc065028d01d67c1869f1f6101b600092550362106ca7283ad27d63eac75c9455073a4daca30839f00da1204298801d00ea3efa02dc0c729ca0114045925500b60004a71806500ae1ce488e873b10ae1b3c369836506f60e1c31f86430a5a155403585a90ad634243a2889d240a037c51d87551471037e0d8841b0742180c64789c901be0a1c53340df875a41ec82e8ccd217d016e92a94e50836053c99b83bb018e03cc022808300021ce4a71873b0da6190c296806b0b5210740c284030d3e016a063c045018e020ca7284b0818f01140418172808b106c02280c71ae6437409f8f6e818f0cfc97780e129ca4bbc0638dc701be15b4a7292ef018e371c06f91df067e03860a7813f1abd037e03589ad01a1031e97794e524aa032406f927706820ba40f68d9d1a7e031c6bf40df837a4bbc2d88dcb0002364406f8dd329c6007206fd4e524aa4db40ce8d7f01be36740638d3e808b106ca72925529c6011407092ef0002364434d869f1ba6371c0ce8d9d27760c342d885a91b9600ec6e887271142037c187886d17bd037ea7280fa818f037c18685b1018d03866b9833517f61a7c7fb40df826e04e46ce80c79b961c9c166830e80c3018402f80c9018e0352061c33524c2026ca5986b700c2017c061404581be011403240758282293a022c0df083601140708d730896437404d809900ba01d426740e1a5de374401492ef29ca03cc69f80e113e203b451c40e18a5653946d580d700d60d842f485a7166a525c59540dfa9ca495450c8b0b105e301a057c1bb02b502a605780a9020102be71b80af1a3d036e3f5876b041d02260a1808881b314f411540b1894a34da021c7410291004e0098042815b0d6c44540978c6e158a01fd48d00c900be16a87a4801716ac0054019871a00041c7400d8cce1102000c00100320a8414e814b001a031c1c58389227e13a402b803f27d61d5c665802f012e0d62000c019001a0e24419800100ab00fc4e14001829600649f5829d227e46d427483891066000400680c7071602c43ab80d900aa02b457e40d989d220cc0e084330256025a058c14b00324fac14e913f09d20e2441982a1001a031c1c5802f0b6e02b6665809680330e24006814b003201ac8e640198002003400c800d0296031c1c58389038204ac04b83170e6e46c49588d15108e01ac1924019803249245d440198f5604a2008c37106f20492000c00102620062000c38900024eb417891730021024e1a88056802300041c58011015a23741c482f101b20e2c13780931e8a0e2400680c707161edc03580e881270b2c18787250e4e02c417b8f4901263d3a06cc25f01b1027659580a7161500be2a581e701b50006056801105e20034063838b071244fc00081c1239249dc171812b005e1bd4068809d2776034c4ca80d6813b44fc006838b07120a74a71854b00aa0c3c06989e30cca1a9404e806b14b20a34279908d04b64092000c389239a20cc00680c703820bb4252800081631c94393903b012640e2056c04106ee015a020c36906e604b2008c01102560066006914e80230e241c5801905e20044070838907163afc00680c705c63b74393806b0072161c770401187120e2c00c82f1071200449d6917280230e248a4889505c100361c4800d034e447400840198f86006475682f71cc5006617a82f31cbd00461c489a50022052c1c5800d034e169c00c81bd01f6415ca7694e30e761ce497784030c861b4c8b48158803306440064011801a16a42d381a7037a052c07d80190b020e2c1c480112116423c8348ecb211a0f9408f84ad0e4e140441a87e103be058c80e8f9309aa097c13794432069004600c8389134a0b82006c1bd029603ec00c838b071200340088041015a019c14b822d044e00ec82b89a523be1cec39c894505c2053c31f86cf00aa17f41878af7023a100c3048cae815b003400894ed0265010604980410b65004600681bd054201342d98093085d0036006803b0022052c00c838b071216b40de80fb20ae26948ef82e1029e015418785db015a112ca0c8015207a037a056ccb7015a1b0a006c1bd029603ec063838b045a003431f864304d6099433182a4801b08b400c80b1001a40f406ec01b12250036116800d0b5a0f2427140b1845a031c05880a1002e244a058c01920fe00ec1c480b11052269417080e6816308b4489403ba3be0192008c23500221b4c017d2b109d204ca008c235001a031c0de8423007616b42d7814b01f600641c480dd112a186430b82a500220b840a980b080234eb48918af9040a07a436d82bf0c0200bc45980710021054e06e8389112a06f42d6814b01f600641c582e123be053c3618b3b0e4e0c3c0c182cb1ce903760638235037a108c2d6801901ba41fc81886cf028b44fc13440b18162424206ec19301ba00641c486ab0d4a051417091df09f6053c07341458d22477c01040dda27e188206dc055061d03661a982bf2079015610d83da8033036402a8019053a415c977401981b201540b480c707160e2406d82a501ba09b4133800d018e44fc82b873b012a1e2c2d785ad089a)))) (q (q (ReplayFast.packedGroup 6 0x20640c08005096e06d4276809712fa28b204bc67329da009466e4093847a008c2488093061e10ec0898c4e8127008c29f8143047a12440428513067e4e5c96294e50906035c005863f0c86069c4418c4f0dda024c0a78f988127035c04b8513067e1a64230809316fe0ccc1a58bfd029e3e82049c7310f7a0ab44278c5b0fce475437c88788047021419f8c850012008c8238a3b0516087c03693970d2a035a036c06d061d008e05285130aa6069c9f684a50526053c73980731f3e00040df85af0ace15940828b4d18ce325c0114085814202141af835d012628ea050c35f06ba06c4049c4a5061d02161af835d061e1294516827d277901f65ef8543179d01e61c98c3c80e3074c4ff4063827e056a02cc141027e2fc2029c051175e4e5c02c805317661604030c06b1af101665d8875700a72e940288049175d01460288bb30d222ec43ad8ba503ae2e6c841816726ea15d44d28b9300c615941c386210bb501463aa8bb0809319940069222808f05040b6400f826e003a022c553010d00ce01987270e463682019cd9b0e4a373a016ccc5000e338a011c4c9210602ca009c10f0aca032a007c021001e50cc82b8cb2801f003c009810929c5004e0078013033e01aa00ed13f0cca477c03083408027003c023800119f9003e007804500420cf400980e100d606fc00e88b1233d00760c8806a8027011c022800f0026055c2314013808a0cf493a800f004203cc1c380010682472418680b1003a4eb48cf8651227e447403285ff0a4a2044009401d829e008c01980d6801f011c000800f0192007405e800f019200840798001005a008e0118591050100b6010802d029e007400781bf111a035c93a8033a27e17fc05580d0805b003c0df802d0126035a016c00f037e038a011d13f05f600b200ec00f037e01aa007c045008e008407983870002070400780a313b6108c1ea83ed003a506c5b880a5009202c420184aa803b16040798387134a00740168023227e415c05891df03da0162011cb5d06c202c4537401d80460e1c054828100a200cc0d78e4b1c8a007471b403380460e1c720914d2116424c892908d1d9600cc1108cb480a302a4148905121223b548548e490442048408b4047a73a00860108045227e011a026c34502c21e22010c051079e000401086b70fb60134977822f0429008602883cf0002030411b819d02ea041c0f98b1901ba0082023c051079e030482b805315d20252010c0c1008e008400b92ef03d20852022c05f045e49dc02280538002014482b92ef1aae0252022c337046e49dc000804500a60a04070803b0341014e93b805300020e1c114833704be01140918071045e3cb4079823700be019c31a8d13273a01e412b80cd13b901e69ce80f304be506c07082810246344c796807104ae27744da81791c8d01c68228f3b05fa40b2022d27700be0e1c0da80530c6a0114024c03b28364472022c14f080605442a681d720ae01140244053a0ae50ca028c0710002045419e888d24ee08a411b863520ae03ec034805300f225cc201805100c901e689f810906021ce403d86cf284d014e02994e280d3000408e806900a704240294071870e000419b92ed00f201f404280b1288e02840df807081430e1ca238337016244fc0f6834100d60bec9e68cb7274e35dc4b987431769021603c8109016d01f619b807d009a0c3203ec001177101e6000807929c604245dc4079866e000405893cd00f20e1c03e8109010901f6976913f080605441c38079000225cc17d8621038220ac82b8085227e15340b2407b800206d4201862112e627140848045088d01e61c380bb0382037c03e80010142005403d807901ee2c5c19b815725da448489f905702a2100c4b981f30c421a34230856d02c9037e389935280fb037c05d92ed0002041403e40df866e02ec0e08001009a1adc58c81f3016e03762d191f8816f4f3408e407d817601c69e681c1070e000408e8d71196e01a408482490b46041c0f98d8b1b4a35dc05b869f0e863054537813f1ab23e547cb808b0fe501a608e8d710492369400e8b8c80931d546094035806a012401d92768093061c0608247286a50cc33a80dd030e01c4a19948d029900d60278064805b26cc0bb834480434744024400d806a008414e82a100020a0c09a802d01fa0fd41fe864900d200349304069806a000414e80210506504c0b9403580420a7415082a3000200d40f885bb0d5a121424383350d4e013406f816f00d203c403e40df80020a0a03ec38f08ca05ca034c001006a07c401085bb090a0a7419a93e102e500d60108001006a16d42c18054806b01bc8e9402181be039c189802101ca4e5c01a402181ce00842938001053a037c18a8a6106261ab4353849500fa01a40fc402181ce1a4401040e78002037c073841127ee000406f80e7031a0a745ed821881cf0a8c0508017002a01e40f240218042053a06fc1a703e103360818019124a049a063d2ef28c619c466040ada4aa1b5c06693f88007000c62840a5810e442c0044087a9da106c02281b50107539404184b102e5020ea7290dd02fa057203ad4e5194e16ea036c23d015a444c1314045808a15042a48547014a043c036856d007501b602294e503fe538c2a49255063a016c5ef8a3b061e0ef4642405b8eaa2cac51c8c83031e2f72022c045018e) (ReplayFast.packedGroup 6 0x34401a8057000a44fc02980a701d604b4583875b00820c9c1548c07252e003430188ce800f000c00281d7000e043c05380870a6a069c93a805315e22a2c09f86f306ba08fc9588119011627fa003c1d700ae09d2001c0570006001c011802f0076415c01f800500d6034426485ff01d6053c0238b03028200a2023c12d000a0c9c1548041252e180c023913f049d011e00688ce807f001401d80a7014a15442a780d1029e04fc014810e807b0d745ab403ba0ae44fc1648052805f00bc39940358592069c93a402f800a44fc00480a72596014a011c005227e4d8c1c08b7b1792029c0044007800e000c15e4007a0ae000c0038005004644fc64380a700a6033c2298ce2804744fc011402980d6156c0dd8f71021a003c287402380aa008c0d89363190e08045aa402380461bcca468cbe8047008c869805526c6463c958885114a608f42a28a571689008e08794ff190d001e00180570979000e02b800300462f44a468bf9000e00bc60a93970051001e56a8006805f015c002875b180500a60038bf8804700140118029272e2f34017875b178d00be962863f07022d8400281d7064200241818bc4805300a467480230052075c5e28005134a2bfc5b083270e02179c39786e70b7a0d940c487fd01d64ddc16380ff092e4acc040402980462bfc00282c900d6179c5b084c900820c9c07587fd0259008e2e4800526c6008c82b806b01a213242ff80eb0c42053c303875b17ea35d42ad8fc08007015c001802f0052415c01a40399682209c5274035a6c6172400282c900d6034426485ff0c42053c3ad80138992048c6ba80a7002632243038fc0805300bc2e48029006a0e0400280090d96029c0aa4035a9ca0e0400281d7134a069c0058009029e01bc26480a70c42048c09f8788805300a401a8ce90532002201ac02903ae00142e48039006a15cc16380090dfe0aac398848f193e1a845114035a4ea132401a4039800a53b400489a5034e0a4c00580a701da01bc1bf84c91696048a014c00501a20b240144035806a27e409180f9150d00d61b48327055611a45158a290efa2742017d39700560182011d39720ae0182001c0030096000c9cb8b1f027e008c004800701da30fc3f1854d29da28ba011c003272e04fc58f835d189206ec0048d29059e056a001c5c9000a00bc62c8035163e04fc0118a2f0072000c61f40398ce6001417f8a26806b00bc62c8005006a30fc33c8a26806b00bc62c8657000a182c3738057094a304c0048a2f06660d2c1af801903a20d942e88853109900be0179363000e5234662402fa91a00bc9b18006805f00140878ba302fe294c9b18b45027e008a014c009014e1d6c5be40238556335411e835b29bd001600293630ce20c3c01f802320ae1cec01c853500d6060c0a78029005e01440878cc701da0b24109808c805f0c3c2ad8047005e3e7c00782cb1f2100be2ad804727d639f2014c14f03060c3c39f83431f3e0d745ef811b17ed008ea4680058046001401d913f04c2019401e81a7061e53b4043802929c602940368083296e03b462793e101ae000400785a92a0626ec5b84005804600145e780870a9a2fdc2028bdf03064c2441f880d005e0b0489f8111039e3022017cbdf010e15345fb8183261220f440e830f01da239489f8c0880470014011851300ca154c0438bce804700140288023094a4ac4367806b006a469c0e4802e806b008c252806b25621b54a76800500a200e402b930323b6271c006851d006a0b7c69e932a80470014028804f004501460328bf6809f0144187836100d600e4002804f17be2f3c03e801f01da45040dd930118121e5433586f322c22074414873d21f62faa027c06b061e00e402b9129009e02649f085610589014601c8005272e44fca72848301ae14d40718bdf179e3024045846f0dda0eb41ee880b0ff6207405a8f5901d60ebc5f5402f81ae1eac60b402394a228b451d8005143644fc0d883ad00ae00e42b08023272e271a011c30f00d603b4894804f01324f843da82b11dd10016002802300da014401c913f005d01b6a7680871459014619f854d021e294422f84a506ba03b4149818304e500be0118581005e01440048a2d18b6151425282c9061e2dfc1ae885a80a300bc2c080230e62151c02881b1147629c41648a07055a420c9a08a470e1a0782028c581005e1294958806b0d9e01448d38c9280a3129418780ed06ba0aac2c0806b0ce6151c09f81bb10d6056c0c082390c760d943cb91cd24c63392017c58100460144043802f0aa501460048a2d0a8a1294187835d00a100be0118547005e035c9cb830f03920d7451d8051827e0dc4057402f8b021eaa011d13f0046021c29a808b06be08f41288005005e0c3c62382ab0a9a00e445d835f00da3212017c023010e00149cb80d7005e043c2a680390f56324c16485f5171500be9cb80d70046021c002802f197a153401c87ab0bea33941648050805f04fc9cb80d70046021c29a808b06be08f444781d105ce03bc896884f081e2a4a011c005187a002489f8c4f0b7a1bb4011830f272e4b1433c80d70c7e00e43d58c5b059251ac5bf890f058d008e0768954800b44fc04280230126050c00286f5094a0b7451688df277a074442180ef23122004503400580460214049853f02861244289830f005e0aac07680890f26)) (q (ReplayFast.packedGroup 6 0xb049cb802b0eaa0eda015c35f0122312a010d2ef036a4fac5ac80210e4e312a010c9eb14460d742a4815a803f005c5c8801f00ca001400181bd029e0894010802b14220dc4016402b9722005c89f802b0022000a015c1bd029e0084000800501a64db4015800f005e3e2c8218d7504ae199415d80c31b3100be0a7800f0e4e3e8c6318d7505764bba015c0d326da00ac3939024805b04fc599401f9722019400f402ba0324db4069401f802e2e4489f80050006000400f807926c60aec0878755004d007e89f8b910006072c00b80050056043c8a0801f1aa100ae0388a10803f4e5c00f4017a0ae2e44014913f29da00ac2528293034e065c0a78017169e06f40df8001013e09c4033823100d225cc0174017821e053c252844b002e00040078b4101da062a00bc44b256200140a78673094a00b404a84db002e45fc2d289132796019c1ca8209011e0134017cb4106ba2fd2016c05f00ba03041ca839118ae0c1c208402b8ce600a489f92b121020a7410a8aaf0d6e169411880171ab60352014c00b29ca2e4489f800500ca000ca76808700461214087800f004f32ec5fa8d750071008e61b8b151446063c5e2401f801e0e8a00ec00f17e9006e0a085671ac1001e39f80068033065c01b401581ae28e450c80a71409004e00283510005003e00287550007001c001841b00ae003c0098015010e002c2a680250032006c89f9455083606dc0a780730466007c93089670039007e43f833927ee05c40ca8d44803b053c0db801d0d3e3ecc1728f6b033202e4708401d85d63e147b080b90332381a00dc0190d22003c00a8003010e00942a6800b00ae129489f8293029e0c241fe815e8033003c00a8003010e00942a680070016006c00c84a5227e00b400686b716f20834126401b802a001c02b80491829006600780150006021c01284ed0a9a001c20d8019198a050c89f8d1a8033005400180870a9a001c00585350836015c00293970cca003435a88510cee1a140db801914a6043c5a28d170359006614589f514d62ca451e40138026001c0018055034e021a007c00300ae021c00a854d029e168c00740158026001c02a400f8032000c0438001000e106c02b80050a9a002c2d681b7002a4e5c695800f0526448400e401580ae001c00180870a9a06dc2d681bd037e002c00c8001000a005489f92c5094a18fc321801b06662fbc3c481f308c1006e00f80f5003604f41aa87890066022c537401f860a079c2bc878917dd005602b80070006021c2a681b70b5a002c00c8001083600140078293002a007689f8b59004e1c9c7cd4015800e02c4138913f0462005200cc003010e000400980070836015ca1992ef089a0304a0c86732562129426d8017227e45fc36980550b4a14cc00581b70d6e00563c4802c8027000c20d8581002600340438015177232ac16f8031018a078c274801700ce503200ac013272e00343328581000e015c002913f003e005400c927707220e5419b83828033027c0f6831d10a247d412a8a1c802b16040098665001a4e5c89f801f0006106c66e808700d6151c0038057002a022c01181b5003a49dc00c809f06ca0c744fa80631439008e1ca93cd0f6a161c2e1401fa5162eb4086813b00fd00566d685890b16161c6d38d69131e36a2009c581000e000c20d8057000a004c0178c1514de19cc252913f19ba01ac2f98b5d19c6324400f835d075a47d409f83bb1f2a4254a098ecc802700143ad80030116151c0038057182a0d7c11e8bef1922004c89f833306960fe4671401396ba04fc08c40078026001c289800308360112009c0070a26000c02b80130dea4e5c89f8381258a5394252800b0c7e069c4d28321099201bc0a78145002a05043c44015880a144c09192811aea01dc563883f108620348c484d9180e2f740e78a188027000c003851300ae001400989a500de0dfc0a78087034e1324015800b227e014c02c862100521e245844013934a172400180070a26015c002806f06fe053c04381a70526132400a91d5162e1b3c005862125622d244b9812300262f743628be8802b000c04381a709920a4c02b80070a26053c1bf806f0b92001402187670016188400a8025061213b46ba8013103e2f7200ac63f0c42000c04381a70836015c00281bd0b5a003c047873707d240f400a9419155e01ea003c023000e000c04380d1006a00ec0359397007900ee001841b010e154c068803500ae007c01d803d805e048a01dc6650079001e0118003010e14d401a800700ae00140eb81a716ca043c2648b9d075a2b2c42a882111d2420c5c74023800e008c00180870836015c0028553021e069c05384c9025a212c07540238006021c01a8057000a1534011806b099200ec09680eb10962c0429d832700821ff201ec4c90d0e52c400688cf116e511405f810a80770ab400280a70006021c2a6802300d61324068803500ae47346bc8365005e02744bb8c890ffa01da017c75b0009008e00180870a9a015c0029397094a034401180a70eb62572011c12d0eb62f744258af301d5001e0018057000a001c37a9397227e0e0416e8053004619e406885f5005d008e89f80230009001e0018007010d00be3ad8c0680472f2c0874007806a001c89f8052800f44fc003802300d6132402b800500532f645938c81007a2afa011c06b0992) (q (ReplayFast.packedGroup 4 0x1bec29f92b9107a20743aa830b0df600341058b1a801b03b464f88e51799002e82b80010006001437d80170a260194005800d116e19dc2b3814100221d1444c91b3050a3134097400b802e144c032800b29da000c007801520ae006423f8bcc8033002c0434015801e000489f80050036016c23b801b000a1bec00a86e508da000400b913f193e2c6c00c8b508037002ca714019880a14f406c872319a5005600587388003129456a94e500320094977800b034e005c289800500ca000c0009397029e05042b3801b1f0a143c7d98f9f0d3e0ccc12c8014803353940d380170a2616b400180190a26053c0a0856702d900762b380db1075005e5c88017227e019400f8bf1003a01945089397001a0aec0878b0322822f1200fc0031722007c00280290eaa008c013807500420a4c1af835d272e0eda013c065169d008e002801f00061d5400b90570106259c5c88065002e00a489f8551004a026c930810f00be008c01383050745008e3328bac804301940a793f700ea069c14993971aea0aca00fcb91000a005c014913f003e16b4a7280ad010e031c03280030886008a00fc0050006007c00b8b91227e00ac1c38020805701945f88a1120ae043c5e2875522822fd49cb8b0280432e4400f8017067e04fc0a783650002415c08792ef0042) (ReplayFast.packedGroup 1 0x13000e002c82b80170a2601940008005000644fc2b38141001a00242a0800f17ba2cac1ae801c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36246 : (runProg 6 (evenMask 217) (s36246,get4 s36246 0) p36246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h94 h96 h103 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36246 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7481,(R u1 Z7 1)⟩,⟨Z952,Z5095,Z952,Z952⟩,⟨Z1871,(R Z5569 u124 124),Z1871,Z1871⟩,⟨Z2665,Z6914,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3854,Z7724,Z225⟩,⟨Z1146,(R (R Z5205 u87 87) u124 124),Z1146,Z1146⟩,⟨(R u103 Z2065 103),(R Z5774 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2819 53),Z7068,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,Z4278,Z517,Z517⟩,⟨Z1364,(R Z5330 u106 106),Z1364,Z1364⟩,⟨Z2268,Z6213,Z2268,Z2268⟩,⟨(R u57 Z3003 57),Z7176,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z675 14),Z4596,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1592,Z5453,Z1592,Z1592⟩,⟨Z2454,Z6803,Z2454,Z2454⟩,⟨Z3412,Z7338,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7526 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z5129,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,(R Z5667 u106 106),Z1939,Z1939⟩,⟨(R Z2713 u124 124),Z6937,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3886,(R Z7757 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1226 96),(R Z5229 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),Z5798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,Z7089,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z561 4),(R Z4330 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,(R Z5373 u106 106),Z1393,Z1393⟩,⟨Z2323,Z6722,Z2323,Z2323⟩,⟨(R u64 Z3064 64),Z7196,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4661 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1698 65),(R Z5485 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6837,Z2482,Z2482⟩,⟨Z3467,(R Z7360 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R Z7633 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z5158,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1971,Z5687,Z1971,Z1971⟩,⟨(R u117 Z2738 117),(R Z6992 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4168,Z7815,(R u68 Z371 68)⟩,⟨Z1288,(R (R Z5273 u87 87) u106 106),Z1288,Z1288⟩,⟨Z2195,Z5831,Z2195,Z2195⟩,⟨(R u57 Z2921 57),Z7120,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4403,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1448,Z5393,Z1448,Z1448⟩,⟨(R u14 Z2357 14),Z6745,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3219 64),Z7236,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4710 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1787 u39 39),(R Z5522 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6860,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,Z7395,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3792,Z7675,(R u68 Z170 68)⟩,⟨Z1100,Z5179,Z1100,Z1100⟩,⟨(R u103 Z2024 103),(R Z5755 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2763 53),Z7042,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4228 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R (R Z5304 u87 87) u124 124),Z1330,Z1330⟩,⟨Z2236,(R Z5857 u124 124),Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z7142,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4556 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1517 14),Z5419,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2411 15),Z6776,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3319,Z7295,Z3319,Z3319⟩⟩,⟨⟨Z890,(R Z5072 u87 87),Z890,Z890⟩,⟨(R u4 Z1833 4),(R Z5550 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2610,Z6892,Z2610,Z2610⟩,⟨Z3586,(R Z7445 u94 94),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7499,(R u65 Z21 65)⟩,⟨Z967,Z5101,Z967,Z967⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5574 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2671,Z6921,Z2671,Z2671⟩⟩,⟨⟨(R u14 Z243 14),Z3861,(R Z7734 u94 94),(R u14 Z243 14)⟩,⟨Z1155,(R (R Z5212 u87 87) u106 106),Z1155,Z1155⟩,⟨Z2076,(R Z5779 u106 106),Z2076,Z2076⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7073,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z535,Z4283,Z535,Z535⟩,⟨Z1374,Z5335,Z1374,Z1374⟩,⟨(R Z2290 u106 106),(R Z6454 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3013 57),Z7180,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4612 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1640 96),(R Z5469 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2462 64),(R Z6819 u94 94),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3422,(R Z7343 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,Z7544,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z5133,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,Z5672,Z1948,Z1948⟩,⟨(R Z2718 u124 124),Z6942,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R Z7766 u94 94),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z5248 u87 87) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z5806,Z2140,Z2140⟩,⟨Z2897,Z7096,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z574 68),Z4352,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1409,(R Z5377 u106 106),Z1409,Z1409⟩,⟨Z2334,Z6728,Z2334,Z2334⟩,⟨Z3072,Z7200,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z722 15),Z4670,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1723,Z5490,Z1723,Z1723⟩,⟨Z2489,(R Z6843 u94 94),Z2489,Z2489⟩,⟨Z3498,Z7368,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3760,(R Z7645 u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z5164,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z6998 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4180 u124 124),Z7835,(R u68 Z378 68)⟩,⟨Z1299,(R (R Z5282 u87 87) u124 124),Z1299,Z1299⟩,⟨Z2210,Z5838,Z2210,Z2210⟩,⟨(R u57 Z2927 57),Z7126,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,Z4420,Z645,Z645⟩,⟨Z1472,Z5398,Z1472,Z1472⟩,⟨(R u14 Z2366 14),(R Z6754 u94 94),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3257,Z7260,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),(R Z4726 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),Z5526,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2560,Z6872,Z2560,Z2560⟩,⟨Z3564,Z7408,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R Z7688 u94 94),(R u68 Z174 68)⟩,⟨Z1108,(R Z5184 u124 124),Z1108,Z1108⟩,⟨(R u103 Z2028 103),(R Z5760 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2783 117),Z7049,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4238 u87 87),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1337 u94 94),Z5313,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨(R u57 Z2949 57),Z7149,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4564 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u15 Z1565 15),Z5425,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2420 15),(R Z6783 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3335,Z7299,Z3335,Z3335⟩⟩,⟨⟨Z914,(R Z5078 u106 106),Z914,Z914⟩,⟨(R u4 Z1838 4),Z5555,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z6898,Z2634,Z2634⟩,⟨Z3594,(R Z7450 u94 94),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,Z7508,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z5107,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5580,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2691,Z6926,Z2691,Z2691⟩⟩,⟨⟨Z270,Z3868,(R Z7738 u94 94),Z270⟩,⟨(R Z1203 u32 32),(R Z5218 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5785 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z7078,Z2859,Z2859⟩⟩,⟨⟨(R Z545 u79 79),Z4298,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,(R Z5353 u106 106),Z1384,Z1384⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6549 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7185,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4634,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5474,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2468 64),Z6825,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3430,Z7350,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,Z7583,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5148 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R Z5677 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2727 53),Z6956,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4142,Z7788,(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5252 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z5817,Z2154,Z2154⟩,⟨(R Z2906 u128 128),Z7107,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4360 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),Z5382,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2346 u125 125),Z6736,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7216,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,(R Z5496 u124 124),Z1736,Z1736⟩,⟨Z2498,Z6848,Z2498,Z2498⟩,⟨Z3530,Z7384,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R Z7649 u94 94),(R u68 Z162 68)⟩,⟨Z1076,(R Z5169 u124 124),Z1076,Z1076⟩,⟨(R u103 Z2009 103),Z5697,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2751 117),Z7025,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4196 u87 87),Z7844,(R u65 Z415 65)⟩,⟨Z1308,(R Z5291 u87 87),Z1308,Z1308⟩,⟨Z2221,Z5843,Z2221,Z2221⟩,⟨(R u121 Z2932 121),(R Z7132 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4482,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5404,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6760,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7274,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z864,(R Z5061 u87 87),Z864,Z864⟩,⟨(R u103 Z1808 103),Z5531,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2582,Z6878,Z2582,Z2582⟩,⟨Z3570,Z7421,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3830,(R Z7694 u94 94),(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),(R Z5191 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u39 39),(R Z5764 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7057,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨Z469,(R Z4252 u87 87),Z469,Z469⟩,⟨Z1341,Z5319,Z1341,Z1341⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨(R u57 Z2956 57),Z7161,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4576 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u15 Z1569 15),Z5430,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2432 103),Z6788,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3351,Z7304,Z3351,Z3351⟩⟩,⟨⟨Z924,Z5084,Z924,Z924⟩,⟨(R u68 Z1854 68),Z5560,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,Z6905,Z2647,Z2647⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,Z7513,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z5111,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R Z5663 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2698,Z6933,Z2698,Z2698⟩⟩,⟨⟨(R Z279 u78 78),Z3882,(R Z7745 u94 94),(R Z279 u78 78)⟩,⟨Z1221,(R (R Z5225 u87 87) u106 106),Z1221,Z1221⟩,⟨(R u57 Z2100 57),Z5792,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z2876 64),Z7084,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨Z2319,Z6682,Z2319,Z2319⟩,⟨(R u121 Z3041 121),(R Z7192 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4646,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u1 Z1674 1),Z5481,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2473 64),Z6830,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3456,(R Z7356 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7600,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z5153 u106 106),Z1023,Z1023⟩,⟨Z1965,Z5682,Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4160,Z7806,(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),(R (R Z5268 u87 87) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,Z5822,Z2161,Z2161⟩,⟨(R Z2911 u128 128),Z7114,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4392,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1426 96),Z5389,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2350,Z6740,Z2350,Z2350⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7225,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4694,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1762 u106 106),Z5502,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u128 128),Z6853,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3538,Z7389,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3784,Z7661,(R u68 Z166 68)⟩,⟨Z1090,Z5174,Z1090,Z1090⟩,⟨(R u103 Z2014 103),Z5704,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2756 53),Z7034,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4216 u87 87) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,(R Z5297 u87 87),Z1313,Z1313⟩,⟨Z2225,Z5849,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z7137,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4502 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1499 u125 125),Z5411,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,(R Z6769 u94 94),Z2404,Z2404⟩,⟨(R u64 Z3272 64),Z7284,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z879,(R Z5066 u87 87),Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z5545 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,Z6885,Z2601,Z2601⟩,⟨Z3577,Z7431,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3837,Z7703,(R u65 Z213 65)⟩,⟨(R Z1128 u94 94),(R Z5200 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2059 103),(R Z5769 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2807 53),Z7063,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4260,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1350,Z5323,Z1350,Z1350⟩,⟨Z2264,(R Z6129 u94 94),Z2264,Z2264⟩,⟨Z2999,Z7167,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z670 14),(R Z4587 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u15 Z1573 15),Z5447,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3357,Z7321,Z3357,Z3357⟩⟩,⟨⟨Z941,Z5090,Z941,Z941⟩,⟨(R u68 Z1862 68),Z5565,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,Z6910,Z2659,Z2659⟩,⟨Z3637,Z7476,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7483,(R u1 Z17 1)⟩,⟨Z958,Z5096,Z958,Z958⟩,⟨(R u53 Z1877 53),Z5571,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,Z6915,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3858,Z7725,Z228⟩,⟨Z1151,(R Z5207 u87 87),Z1151,Z1151⟩,⟨(R u103 Z2066 103),(R Z5775 u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2821 53),Z7070,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z522,Z4280,Z522,Z522⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨Z2273,Z6249,Z2273,Z2273⟩,⟨(R u57 Z3010 57),Z7177,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4598,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5464 u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u64 Z2457 64),(R Z6808 u94 94),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3413,Z7339,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7528 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z5130,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z5668 u106 106),Z1942,Z1942⟩,⟨(R Z2714 u124 124),Z6938,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z334,Z3892,(R Z7759 u94 94),Z334⟩,⟨(R u96 Z1228 96),(R Z5231 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2126 121),(R Z5799 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,Z7090,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z563 4),Z4344,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5374 u106 106),Z1394,Z1394⟩,⟨Z2325,Z6725,Z2325,Z2325⟩,⟨(R u64 Z3069 64),Z7197,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4662 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1706,Z5487,Z1706,Z1706⟩,⟨Z2484,(R Z6839 u94 94),Z2484,Z2484⟩,⟨Z3489,Z7365,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,Z7634,(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),Z5159,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨(R u117 Z2740 117),(R Z6995 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4172,Z7823,(R u68 Z372 68)⟩,⟨Z1291,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1291,Z1291⟩,⟨Z2196,(R Z5832 u124 124),Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z7122,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4406,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1469,(R Z5394 u124 124),Z1469,Z1469⟩,⟨Z2359,Z6746,Z2359,Z2359⟩,⟨(R u64 Z3221 64),(R Z7238 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),Z5523,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z7398,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,Z7680,(R u68 Z171 68)⟩,⟨Z1101,(R Z5180 u124 124),Z1101,Z1101⟩,⟨(R u103 Z2025 103),(R Z5756 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2780 117),Z7044,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z436,(R Z4230 u87 87),Z436,Z436⟩,⟨Z1334,(R (R Z5307 u87 87) u124 124),Z1334,Z1334⟩,⟨Z2237,Z5859,Z2237,Z2237⟩,⟨(R (R u121 Z2945 121) u125 125),Z7143,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4558 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z5421 u106 106),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2413,Z6777,Z2413,Z2413⟩,⟨Z3327,Z7296,Z3327,Z3327⟩⟩,⟨⟨Z908,Z5073,Z908,Z908⟩,⟨(R u4 Z1834 4),Z5551,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,⟨Z3589,(R Z7447 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,Z7501,(R u65 Z22 65)⟩,⟨(R Z968 u87 87),Z5103,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1903 117),Z5576,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,(R Z6922 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z248 14),Z3862,(R Z7735 u94 94),(R u14 Z248 14)⟩,⟨Z1182,(R Z5214 u87 87),Z1182,Z1182⟩,⟨Z2082,(R (R Z5780 u106 106) u124 124),Z2082,Z2082⟩,⟨(R u117 Z2843 117),Z7074,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4284,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1375,Z5336,Z1375,Z1375⟩,⟨(R (R Z2291 u106 106) u124 124),Z6477,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),Z7182,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4620,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R (R Z5470 u106 106) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2464 64),Z6821,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3424,Z7344,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,Z7558,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5134,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4128,Z7771,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z5249 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,(R Z5811 u124 124),Z2147,Z2147⟩,⟨Z2898,(R Z7097 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z577 68),Z4353,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1410,(R Z5378 u106 106),Z1410,Z1410⟩,⟨Z2336,Z6732,Z2336,Z2336⟩,⟨Z3076,Z7202,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z723 15),Z4672,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1724,(R Z5491 u124 124),Z1724,Z1724⟩,⟨Z2491,(R Z6844 u94 94),Z2491,Z2491⟩,⟨Z3501,Z7373,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R Z7646 u94 94),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5165,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5693,Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z6999 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4186,Z7838,(R u68 Z379 68)⟩,⟨Z1300,(R Z5285 u87 87),Z1300,Z1300⟩,⟨Z2212,Z5839,Z2212,Z2212⟩,⟨(R u57 Z2928 57),(R Z7128 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4474 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,Z5399,Z1473,Z1473⟩,⟨Z2376,Z6755,Z2376,Z2376⟩,⟨(R (R Z3258 u125 125) u128 128),Z7261,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4728 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1797 103),Z5527,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2573,Z6874,Z2573,Z2573⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3808,(R Z7689 u94 94),(R u1 Z176 1)⟩,⟨Z1115,Z5186,Z1115,Z1115⟩,⟨(R u103 Z2029 103),(R Z5761 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7050,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4242 u87 87) u124 124),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1338,Z5315,Z1338,Z1338⟩,⟨Z2241,(R Z5867 u124 124),Z2241,Z2241⟩,⟨(R u57 Z2950 57),Z7150,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4566 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1566,Z5426,Z1566,Z1566⟩,⟨Z2428,Z6784,Z2428,Z2428⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩,⟨⟨Z915,Z5080,Z915,Z915⟩,⟨(R u68 Z1848 68),(R Z5556 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6901,Z2635,Z2635⟩,⟨Z3595,(R Z7451 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7509,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z5108,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5581 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2692,Z6927,Z2692,Z2692⟩⟩,⟨⟨(R Z275 u78 78),Z3875,(R Z7739 u94 94),(R Z275 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z5219 u87 87) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2091 57),(R (R Z5787 u106 106) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2865,Z7079,Z2865,Z2865⟩⟩,⟨⟨Z546,(R Z4302 u124 124),Z546,Z546⟩,⟨Z1385,Z5354,Z1385,Z1385⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z7186,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4635,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5475,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2470 64),Z6826,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3451,(R Z7353 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,Z7585,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5149 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5679,Z1961,Z1961⟩,⟨(R u53 Z2728 53),Z6960,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4150 u106 106),Z7789,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5254 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,Z5818,Z2157,Z2157⟩,⟨(R Z2907 u128 128),(R Z7108 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1421 96),Z5383,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2347 u125 125),Z6737,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3201 126),(R Z7217 u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4682 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1738,Z5498,Z1738,Z1738⟩,⟨(R Z2501 u128 128),Z6850,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3531,Z7385,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R Z7650 u94 94),(R u68 Z163 68)⟩,⟨Z1082,Z5171,Z1082,Z1082⟩,⟨(R u103 Z2010 103),(R Z5699 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7028,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4200 u87 87),Z7846,(R u65 Z418 65)⟩,⟨Z1310,(R Z5292 u87 87),Z1310,Z1310⟩,⟨Z2222,(R Z5844 u124 124),Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7133 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4490,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5405 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6764,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3263 u125 125),Z7278,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z871,(R (R Z5063 u87 87) u106 106),Z871,Z871⟩,⟨Z1815,(R Z5542 u106 106),Z1815,Z1815⟩,⟨Z2585,Z6879,Z2585,Z2585⟩,⟨Z3572,(R Z7424 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3832,(R Z7695 u94 94),(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),(R Z5194 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u39 39),(R (R Z5765 u106 106) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z7058 u94 94),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4254,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1346,Z5320,Z1346,Z1346⟩,⟨Z2248,Z5965,Z2248,Z2248⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7163,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4578 u106 106) u124 124),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u15 Z1570 15),(R Z5444 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2433,Z6789,Z2433,Z2433⟩,⟨Z3352,Z7305,Z3352,Z3352⟩⟩,⟨⟨Z935,(R Z5085 u124 124),Z935,Z935⟩,⟨(R u68 Z1857 68),Z5561,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z6906,Z2648,Z2648⟩,⟨Z3620,Z7471,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,Z7516,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5112 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5664 u106 106),Z1924,Z1924⟩,⟨Z2699,Z6934,Z2699,Z2699⟩⟩,⟨⟨(R Z280 u78 78),Z3883,(R Z7746 u94 94),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5226 u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2102 57),(R Z5793 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2877 64),(R Z7085 u94 94),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4311,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1390,Z5359,Z1390,Z1390⟩,⟨Z2320,Z6715,Z2320,Z2320⟩,⟨(R u64 Z3058 64),Z7193,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4648,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),Z6834,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3458,(R Z7357 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,Z7603,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5154 u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z5683,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z6979,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4162,Z7810,(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),(R (R Z5269 u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2162,Z5824,Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z7116,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z5390,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u14 Z2352 14),Z6742,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R Z7228 u94 94),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4698 u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1763 u106 106),(R Z5503 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2506 u128 128),Z6854,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3539,Z7390,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3786,Z7662,(R u68 Z167 68)⟩,⟨Z1093,(R Z5175 u124 124),Z1093,Z1093⟩,⟨(R u103 Z2020 103),(R Z5706 u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2757 53),Z7037,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4218 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5299 u87 87),Z1316,Z1316⟩,⟨Z2228,(R Z5851 u124 124),Z2228,Z2228⟩,⟨(R u121 Z2938 121),Z7139,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4504 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1505,(R Z5412 u124 124),Z1505,Z1505⟩,⟨(R u15 Z2405 15),Z6773,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3281 64),Z7285,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z882,(R Z5067 u87 87),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z5546 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,Z6886,Z2602,Z2602⟩,⟨Z3578,Z7432,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3839,Z7708,(R u65 Z214 65)⟩,⟨Z1134,(R Z5201 u87 87),Z1134,Z1134⟩,⟨(R u103 Z2061 103),(R Z5770 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2808 53),Z7064,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4266,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1352,(R Z5324 u124 124),Z1352,Z1352⟩,⟨Z2265,Z6133,Z2265,Z2265⟩,⟨(R u57 Z3000 57),Z7168,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4588 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1580 96),Z5448,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u103 Z2441 103),(R Z6796 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3359,Z7328,Z3359,Z3359⟩⟩,⟨⟨Z942,(R Z5092 u106 106),Z942,Z942⟩,⟨(R u68 Z1863 68),Z5566,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z6911,Z2660,Z2660⟩,⟨Z3641,Z7477,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7486,(R u1 Z18 1)⟩,⟨(R Z964 u87 87),Z5098,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1879 53),Z5572,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z6917,Z2667,Z2667⟩⟩,⟨⟨(R u14 Z237 14),Z3859,Z7730,(R u14 Z237 14)⟩,⟨Z1153,(R Z5208 u87 87),Z1153,Z1153⟩,⟨Z2070,(R (R Z5776 u106 106) u124 124),Z2070,Z2070⟩,⟨(R u117 Z2833 117),Z7071,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z523,Z4281,Z523,Z523⟩,⟨Z1372,Z5333,Z1372,Z1372⟩,⟨Z2275,(R Z6253 u94 94),Z2275,Z2275⟩,⟨(R u57 Z3011 57),(R Z7178 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4606,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u96 Z1637 96),(R Z5465 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,Z6809,Z2459,Z2459⟩,⟨Z3417,Z7340,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,Z7534,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z5131,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,(R (R Z5669 u106 106) u124 124),Z1945,Z1945⟩,⟨(R Z2716 u124 124),Z6940,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4122 u87 87),(R Z7760 u94 94),(R u4 Z335 4)⟩,⟨(R Z1231 u87 87),(R (R Z5232 u87 87) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2128 121),Z5801,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2892,Z7091,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z564 4),Z4346,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1396,(R Z5375 u106 106),Z1396,Z1396⟩,⟨Z2328,Z6726,Z2328,Z2328⟩,⟨(R u64 Z3070 64),Z7198,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4663 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨Z2485,(R Z6840 u94 94),Z2485,Z2485⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R Z7643 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z5161,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z5689,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R Z6996 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4174,Z7833,(R u68 Z373 68)⟩,⟨Z1293,(R (R Z5276 u87 87) u106 106),Z1293,Z1293⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨(R u57 Z2923 57),Z7123,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4410 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1470,Z5396,Z1470,Z1470⟩,⟨(R u14 Z2361 14),Z6748,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3237,Z7239,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z817 1),Z4718,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z5524,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3551,Z7400,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,Z7683,(R u68 Z172 68)⟩,⟨Z1103,Z5182,Z1103,Z1103⟩,⟨(R u103 Z2026 103),(R Z5757 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 (R u117 Z2781 117) 126),Z7047,(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨Z440,(R Z4234 u87 87),Z440,Z440⟩,⟨(R Z1335 u94 94),(R Z5309 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,(R Z5861 u124 124),Z2238,Z2238⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z660 14),(R Z4560 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u15 Z2414 15),Z6781,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,(R Z7297 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z911,Z5074,Z911,Z911⟩,⟨(R u4 Z1836 4),Z5552,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,⟨Z3591,(R Z7448 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7502 u94 94),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R Z5105 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1905 117),Z5577,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6923,Z2680,Z2680⟩⟩,⟨⟨Z251,Z3864,(R Z7736 u94 94),Z251⟩,⟨Z1183,(R Z5215 u87 87),Z1183,Z1183⟩,⟨Z2083,(R Z5782 u106 106),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7076,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4286,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1376,(R Z5337 u124 124),Z1376,Z1376⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6493 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),Z7183,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4626,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5472 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2465,Z6823,Z2465,Z2465⟩,⟨Z3427,Z7347,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3724,(R Z7568 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5135 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1950,Z5674,Z1950,Z1950⟩,⟨(R u53 Z2725 53),Z6944,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4132,Z7773,(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z5250 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,Z5813,Z2149,Z2149⟩,⟨Z2901,Z7098,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),Z4356,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R (R Z5379 u106 106) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2342 u125 125),Z6733,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7205 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4674,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1729,Z5493,Z1729,Z1729⟩,⟨Z2493,(R Z6845 u94 94),Z2493,Z2493⟩,⟨Z3505,Z7374,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R Z7647 u94 94),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5166,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2004 103),Z5694,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2747 117),Z7005,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z4188,Z7840,Z387⟩,⟨Z1302,(R Z5288 u87 87),Z1302,Z1302⟩,⟨Z2216,(R Z5840 u124 124),Z2216,Z2216⟩,⟨(R u57 Z2929 57),(R Z7129 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4476 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1485,(R Z5400 u124 124),Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6758,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7262,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5528,Z1799,Z1799⟩,⟨Z2576,Z6875,Z2576,Z2576⟩,⟨Z3568,(R Z7413 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3809,(R Z7691 u94 94),(R u1 Z186 1)⟩,⟨Z1118,(R Z5187 u124 124),Z1118,Z1118⟩,⟨Z2030,(R Z5762 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z7053,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4244 u87 87) u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1339 u94 94),(R Z5317 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z5870 u124 124),Z2242,Z2242⟩,⟨(R u57 Z2954 57),Z7158,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4572 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u15 Z1567 15),Z5427,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u103 Z2429 103),Z6785,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3339,Z7302,Z3339,Z3339⟩⟩,⟨⟨Z916,Z5081,Z916,Z916⟩,⟨(R u68 Z1851 68),Z5558,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z6902,Z2639,Z2639⟩,⟨Z3596,Z7455,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7510,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5109,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5583,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2693,Z6928,Z2693,Z2693⟩⟩,⟨⟨(R Z276 u78 78),Z3880,(R Z7743 u94 94),(R Z276 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5221 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2093 57),Z5789,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2868 64),Z7080,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4304 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1387,Z5355,Z1387,Z1387⟩,⟨Z2316,Z6611,Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z7190,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4638 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5477,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6827,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3454,(R Z7354 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,(R Z7588 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5150 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z5680,Z1963,Z1963⟩,⟨(R u53 Z2729 53),(R Z6961 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4154,Z7791,(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z5255 u87 87) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2158,Z5819,Z2158,Z2158⟩,⟨(R Z2909 u128 128),Z7112,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4376,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z5386,Z1423,Z1423⟩,⟨Z2348,(R Z6738 u94 94),Z2348,Z2348⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7221,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z758,Z4690,Z758,Z758⟩,⟨(R Z1760 u106 106),Z5499,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2503 u128 128),Z6851,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3534,Z7386,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,Z7655,(R u68 Z164 68)⟩,⟨Z1087,Z5172,Z1087,Z1087⟩,⟨(R u103 Z2011 103),Z5701,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2753,Z7029,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R Z5294 u87 87),Z1311,Z1311⟩,⟨Z2223,Z5846,Z2223,Z2223⟩,⟨(R u121 Z2934 121),(R Z7134 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4498,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5407,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z6767,Z2401,Z2401⟩,⟨(R u64 Z3269 64),Z7281,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z873,(R Z5064 u87 87),Z873,Z873⟩,⟨Z1818,(R Z5543 u106 106),Z1818,Z1818⟩,⟨Z2599,Z6881,Z2599,Z2599⟩,⟨Z3574,Z7428,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3833,Z7700,(R u65 Z208 65)⟩,⟨(R Z1126 u94 94),(R Z5196 u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2055 u39 39),(R Z5767 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2789 117),Z7059,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4256,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1347,Z5321,Z1347,Z1347⟩,⟨Z2254,(R Z5989 u94 94),Z2254,Z2254⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7164,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4580 u106 106) u124 124),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1571,Z5445,Z1571,Z1571⟩,⟨(R u103 Z2435 103),Z6790,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3353,(R Z7310 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z938,Z5087,Z938,Z938⟩,⟨(R u68 Z1859 68),Z5562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6908,Z2649,Z2649⟩,⟨Z3632,Z7474,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7522 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z5114,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z5665 u106 106),Z1935,Z1935⟩,⟨Z2704,Z6935,Z2704,Z2704⟩⟩,⟨⟨Z281,Z3884,(R Z7754 u94 94),Z281⟩,⟨(R u96 Z1223 96),(R Z5227 u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),Z5795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),Z4312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,(R Z5360 u124 124),Z1391,Z1391⟩,⟨Z2321,Z6716,Z2321,Z2321⟩,⟨(R u64 Z3059 64),Z7194,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4657,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),Z5483,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2476,Z6835,Z2476,Z2476⟩,⟨Z3462,(R Z7358 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,Z7625,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5156 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R Z5684 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6980,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4164,Z7812,(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z5270 u87 87) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z5825 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2917 57),(R Z7118 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R Z1444 u124 124),Z5391,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2353,Z6743,Z2353,Z2353⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7232,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4700 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1764 u106 106),Z5505,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6858,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,Z7392,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,Z7663,(R u68 Z168 68)⟩,⟨Z1098,Z5177,Z1098,Z1098⟩,⟨(R u103 Z2021 103),(R Z5753 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4222 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5300 u87 87) u124 124),Z1328,Z1328⟩,⟨Z2233,(R Z5854 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7140,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4510,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u14 Z1506 14),Z5414,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2407,Z6774,Z2407,Z2407⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7287,(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩,⟨⟨Z885,(R Z5069 u87 87),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5547 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,Z6888,Z2607,Z2607⟩,⟨Z3579,(R Z7434 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3840,Z7713,(R u65 Z218 65)⟩,⟨Z1135,(R Z5202 u87 87),Z1135,Z1135⟩,⟨(R u103 Z2062 103),(R (R Z5771 u106 106) u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2810 53),Z7065,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R Z4274 u106 106),Z493,Z493⟩,⟨Z1358,Z5326,Z1358,Z1358⟩,⟨Z2266,Z6138,Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z7170,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4590,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1583 96),Z5450,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2444 103),Z6801,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3373,(R Z7333 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z945,Z5093,Z945,Z945⟩,⟨(R u68 Z1864 68),Z5567,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z6912,Z2661,Z2661⟩,⟨Z3642,Z7479,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R Z7491 u94 94),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),(R Z5099 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1881 53),Z5573,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z242 14),Z3860,(R Z7733 u94 94),(R u14 Z242 14)⟩,⟨Z1154,(R Z5210 u87 87),Z1154,Z1154⟩,⟨Z2073,(R Z5778 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2834 117),(R Z7072 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z529,Z4282,Z529,Z529⟩,⟨Z1373,Z5334,Z1373,Z1373⟩,⟨(R (R Z2289 u106 106) u124 124),Z6273,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3012 57),Z7179,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4610 u124 124),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u96 Z1638 96),(R Z5466 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2460 64),Z6815,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3420,Z7341,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,Z7536,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5132,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1946,(R Z5671 u106 106),Z1946,Z1946⟩,⟨(R Z2717 u124 124),Z6941,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4124 u87 87),(R Z7761 u94 94),(R u4 Z339 4)⟩,⟨Z1235,(R Z5234 u87 87),Z1235,Z1235⟩,⟨Z2138,Z5803,Z2138,Z2138⟩,⟨Z2895,Z7092,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),Z4348,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,(R Z5376 u106 106),Z1398,Z1398⟩,⟨Z2330,Z6727,Z2330,Z2330⟩,⟨(R u64 Z3071 64),Z7199,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4664 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1718,Z5489,Z1718,Z1718⟩,⟨Z2487,(R Z6842 u94 94),Z2487,Z2487⟩,⟨Z3495,Z7367,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,(R Z7644 u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R Z5162 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z5690 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2742 117),(R Z6997 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4178 u124 124),Z7834,(R u68 Z377 68)⟩,⟨Z1296,(R Z5278 u87 87),Z1296,Z1296⟩,⟨Z2207,(R Z5836 u124 124),Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z7125,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,(R Z4412 u124 124),Z644,Z644⟩,⟨Z1471,Z5397,Z1471,Z1471⟩,⟨(R u14 Z2363 14),Z6749,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3256,(R Z7248 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),Z5525,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6870,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R Z7401 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,Z7685,(R u68 Z173 68)⟩,⟨Z1105,Z5183,Z1105,Z1105⟩,⟨(R u103 Z2027 103),(R (R Z5758 u106 106) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2782 117),Z7048,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4236 u87 87),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1336 u94 94),(R (R Z5311 u87 87) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,(R Z5863 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z7148,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4562 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1564,Z5424,Z1564,Z1564⟩,⟨(R u15 Z2417 15),Z6782,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3333,Z7298,Z3333,Z3333⟩⟩,⟨⟨Z913,Z5076,Z913,Z913⟩,⟨(R u4 Z1837 4),Z5554,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩,⟨Z3593,(R Z7449 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,Z7507,(R u65 Z25 65)⟩,⟨Z970,Z5106,Z970,Z970⟩,⟨(R u117 Z1907 117),(R Z5578 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2681,Z6924,Z2681,Z2681⟩⟩,⟨⟨Z264,Z3866,(R Z7737 u94 94),Z264⟩,⟨Z1186,(R Z5216 u87 87),Z1186,Z1186⟩,⟨(R u57 Z2086 57),(R (R Z5783 u106 106) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7077,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4290,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1377,Z5339,Z1377,Z1377⟩,⟨(R Z2293 u124 124),Z6517,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3036 121),Z7184,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4633,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5473,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2466 64),Z6824,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3428,Z7348,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R Z7578 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5137,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z5676,Z1954,Z1954⟩,⟨(R u53 Z2726 53),Z6946,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4136,Z7787,(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),(R Z5251 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z5815 u124 124),Z2151,Z2151⟩,⟨Z2904,Z7104,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),(R Z5381 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2345 u125 125),Z6734,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7212,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4678,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1734,Z5495,Z1734,Z1734⟩,⟨Z2495,(R Z6846 u94 94),Z2495,Z2495⟩,⟨Z3527,Z7383,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R Z7648 u94 94),(R u68 Z161 68)⟩,⟨(R Z1070 u87 87),Z5168,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u103 Z2008 103),(R Z5695 u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2748 117),Z7006,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4190 u87 87),Z7843,(R u1 Z389 1)⟩,⟨Z1305,(R (R Z5289 u87 87) u124 124),Z1305,Z1305⟩,⟨Z2220,Z5842,Z2220,Z2220⟩,⟨(R u121 Z2930 121),(R Z7131 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4478,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1487,Z5402,Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z6759,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7263,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5059 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1802 103),(R Z5529 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2581,Z6876,Z2581,Z2581⟩,⟨Z3569,Z7418,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3823,(R Z7692 u94 94),(R u65 Z202 65)⟩,⟨Z1121,Z5189,Z1121,Z1121⟩,⟨Z2044,(R Z5763 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2786 117),Z7056,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z464,(R Z4250 u87 87),Z464,Z464⟩,⟨(R Z1340 u94 94),Z5318,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,Z5957,Z2243,Z2243⟩,⟨(R u57 Z2955 57),Z7159,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4574 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1568,(R Z5428 u124 124),Z1568,Z1568⟩,⟨Z2430,Z6787,Z2430,Z2430⟩,⟨Z3341,Z7303,Z3341,Z3341⟩⟩,⟨⟨Z917,Z5082,Z917,Z917⟩,⟨(R u68 Z1853 68),Z5559,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z6904,Z2646,Z2646⟩,⟨Z3604,Z7458,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7512 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5110,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R Z5585 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2695,Z6929,Z2695,Z2695⟩⟩,⟨⟨Z277,Z3881,(R Z7744 u94 94),Z277⟩,⟨(R u96 Z1219 96),(R Z5223 u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2095 57),Z5790,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,Z7083,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z551 4),Z4309,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1388,Z5356,Z1388,Z1388⟩,⟨Z2318,Z6623,Z2318,Z2318⟩,⟨(R u121 Z3040 121),Z7191,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4640 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),(R Z5478 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z6829 u94 94),Z2472,Z2472⟩,⟨Z3455,(R Z7355 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R Z7593 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5151 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1964,Z5681,Z1964,Z1964⟩,⟨(R u53 Z2731 53),(R Z6972 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4158,Z7803,(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),(R Z5257 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2159,(R Z5820 u124 124),Z2159,Z2159⟩,⟨(R Z2910 u128 128),Z7113,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4382 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1425 96),(R Z5387 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2349,Z6739,Z2349,Z2349⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),Z7222,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4692,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1761,(R Z5500 u124 124),Z1761,Z1761⟩,⟨(R Z2504 u128 128),Z6852,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3536,Z7388,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,Z7658,(R u68 Z165 68)⟩,⟨Z1088,Z5173,Z1088,Z1088⟩,⟨(R u103 Z2012 103),(R Z5702 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2754 53),Z7031,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4214 u87 87) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1312,(R (R Z5295 u87 87) u124 124),Z1312,Z1312⟩,⟨Z2224,(R Z5847 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R Z7135 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4500,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5409 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2402,Z6768,Z2402,Z2402⟩,⟨(R u64 Z3270 64),Z7283,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z875,(R Z5065 u87 87),Z875,Z875⟩,⟨(R u4 Z1822 4),(R Z5544 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z6884,Z2600,Z2600⟩,⟨Z3575,Z7430,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3835,Z7702,(R u65 Z212 65)⟩,⟨(R Z1127 u94 94),(R (R Z5198 u87 87) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2058 103),(R Z5768 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2806,Z7062,Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),Z4258,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1349,Z5322,Z1349,Z1349⟩,⟨Z2259,Z6105,Z2259,Z2259⟩,⟨(R u121 Z2981 121),Z7165,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4586 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u15 Z1572 15),Z5446,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2438 103),Z6791,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3355,Z7316,Z3355,Z3355⟩⟩,⟨⟨Z940,Z5088,Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z5563 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z6909,Z2658,Z2658⟩,⟨Z3633,Z7475,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7525 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5128 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z5666 u106 106),Z1937,Z1937⟩,⟨Z2705,(R Z6936 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u15 Z289 15),Z3885,(R Z7755 u94 94),(R u15 Z289 15)⟩,⟨Z1224,(R Z5228 u87 87),Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2879 64),Z7087,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4316,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1392,Z5362,Z1392,Z1392⟩,⟨Z2322,(R Z6721 u94 94),Z2322,Z2322⟩,⟨Z3062,Z7195,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z717 15),Z4659,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),Z5484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z6836,Z2481,Z2481⟩,⟨Z3463,(R Z7359 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7630,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5157,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1970,Z5686,Z1970,Z1970⟩,⟨(R u117 Z2737 117),Z6983,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,Z7813,(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R Z5271 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5827,Z2194,Z2194⟩,⟨(R u57 Z2920 57),Z7119,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4401,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1447,Z5392,Z1447,Z1447⟩,⟨(R u14 Z2355 14),Z6744,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3211,Z7235,Z3211,Z3211⟩⟩,⟨⟨(R u96 Z804 96),Z4708,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,(R Z5507 u124 124),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6859,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3543,Z7393,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,Z7674,(R u68 Z169 68)⟩,⟨Z1099,Z5178,Z1099,Z1099⟩,⟨(R u103 Z2023 103),(R Z5754 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2760 53),Z7040,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R Z5302 u87 87),Z1329,Z1329⟩,⟨Z2234,Z5856,Z2234,Z2234⟩,⟨(R u121 Z2943 121),Z7141,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4512,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u14 Z1508 14),(R Z5416 u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2408 15),Z6775,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3317,Z7290,Z3317,Z3317⟩⟩,⟨⟨Z888,(R (R Z5070 u87 87) u124 124),Z888,Z888⟩,⟨(R u4 Z1831 4),(R (R Z5548 u106 106) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,(R Z6891 u94 94),Z2608,Z2608⟩,⟨Z3583,(R Z7444 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3841,Z7715,(R u65 Z219 65)⟩,⟨Z1137,(R Z5204 u87 87),Z1137,Z1137⟩,⟨(R u103 Z2064 103),(R Z5773 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2817 53),Z7066,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4276 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1363,Z5328,Z1363,Z1363⟩,⟨Z2267,Z6157,Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z7173,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z674 14),Z4592,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u96 Z1586 96),(R Z5451 u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2450 u79 79),Z6802,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩,⟨⟨Z947,Z5094,Z947,Z947⟩,⟨Z1865,Z5568,Z1865,Z1865⟩,⟨Z2662,Z6913,Z2662,Z2662⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36246 ok36246)
