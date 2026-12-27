import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31772 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646903238663) (lf 8191246169420499304480) (lf 90117)) (node (lf 2751782949) (lf 131951999451190) (lf 2751782949) (lf 2751782949)) (node (lf 131955422757064) (lf 1135033558256894006) (lf 131955422757064) (lf 131955422757064)) (node (lf 974931) (lf 1022425979681292348) (lf 974931) (lf 974931))) (node (node (lf 1812045835) (lf 963865986829303854) (lf 1153049059096592422) (lf 1812045835)) (node (lf 1450033) (lf 963864884029079596) (lf 1450033) (lf 1450033)) (node (lf 14564384969) (lf 1135024762163740750) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 5903597691702104670220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 102263641899066) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 2072765) (lf 1135002771930923054) (lf 2072765) (lf 2072765)) (node (lf 6241787937) (lf 1044959917515800588) (lf 6241787937) (lf 6241787937)) (node (lf 3195173) (lf 7674638246268285353998) (lf 3195173) (lf 3195173))) (node (node (lf 14832377997) (lf 1144034161046044762) (lf 14832377997) (lf 14832377997)) (node (lf 15638077641) (lf 1080976068271767604) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147)) (node (lf 3391835) (lf 8191102048734865047574) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 131951999639664) (lf 7305658340891777351716) (lf 1138823)) (node (lf 11745452195) (lf 1144026466142371916) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 1080966172667134010) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 138003608223806) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797121270329483268) (lf 102263641554996) (lf 1153035865627951152) (lf 9887797121270329483268)) (node (lf 1080961229026328720) (lf 8043699245025388494892) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245001371) (lf 8486484176279750525014) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249050865) (lf 6936714439023520940044) (lf 17249050865) (lf 17249050865))) (node (node (lf 10256777027746147745798) (lf 112156897542151) (lf 8117540284307098763344) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 981880382318821422) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 140752723230734) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 1153030365788028942) (lf 3178801) (lf 3178801))) (node (node (lf 122606352326807) (lf 1144040758250029158) (lf 122606352326807) (lf 122606352326807)) (node (lf 42336231399437) (lf 1135026961187029044) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 1022408385884373028) (lf 16980484301) (lf 16980484301)) (node (lf 3359079) (lf 8191345243114743496726) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1153029267752779812) (lf 1220741)) (node (lf 103915728511141) (lf 1144034162723766362) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 8855473085556978401338) (lf 1761367) (lf 1761367)) (node (lf 2023657) (lf 1130525565549002822) (lf 2023657) (lf 2023657))) (node (node (lf 783713206245908614) (lf 139646432870405) (lf 1153029269363392572) (lf 783713206245908614)) (node (lf 11363716799950764785684) (lf 9371909854331165917228) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16980353229) (lf 8855473103149164445786) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707979) (lf 126452763508814) (lf 50031738707979) (lf 50031738707979)) (node (lf 47834057990211) (lf 1035923578652753966) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 1044959918052671508) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309887) (lf 1153009475469443092) (lf 3309887) (lf 3309887))) (node (node (lf 1319057) (lf 94568604008492) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 1080966172666970166) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 140754334023716) (lf 17114734831) (lf 17114734831)) (node (lf 3408241) (lf 8191291202118238208026) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598023) (lf 1144008871808172037) (lf 1153024869840420902) (lf 598023)) (node (lf 34637770743823) (lf 8486285994806401679404) (lf 34637770743823) (lf 34637770743823)) (node (lf 135804250415255) (lf 9371909871923351961676) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 140754334384208) (lf 2072701) (lf 2072701))) (node (node (lf 14026940559) (lf 131950321729590) (lf 936856480001851454) (lf 14026940559)) (node (lf 1126003273486450858) (lf 837765192095268910) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610245099679) (lf 1022395190134030348) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162391) (lf 1153003977508569102) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 1035945571099918422) (lf 120409073901723) (lf 120409073901723)) (node (lf 5973286983) (lf 131948911968308) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 140752723296278) (lf 811083) (lf 811083)) (node (lf 3408207) (lf 7674728321559367811092) (lf 3408207) (lf 3408207))) (node (node (lf 88255274414891845003001860) (lf 10603642932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232104501263) (lf 981902372551442486) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419314385) (lf 1130506872374657072) (lf 141303419314385) (lf 141303419314385)) (node (lf 3416479) (lf 8191147090228696973344) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 10604290100) (lf 8191291205416773091360) (lf 286727)) (node (lf 7046766629) (lf 102265185222714) (lf 7046766629) (lf 7046766629)) (node (lf 131955422724240) (lf 1144052852273938486) (lf 131955422724240) (lf 131955422724240)) (node (lf 679987) (lf 1022438074309378108) (lf 679987) (lf 679987))) (node (node (lf 2885902347) (lf 1035923580733145134) (lf 8117414165925346115632) (lf 2885902347)) (node (lf 62125695672337) (lf 1135001672419295276) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 1144034160575987790) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619886) (lf 7674512144379207122956) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14161207443) (lf 1080966174210916410) (lf 1153035866970128452) (lf 14161207443)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585318752055590944) (lf 1022399588314824718) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3162407) (lf 846754799432466446) (lf 3162407) (lf 3162407))) (node (node (lf 14832607381) (lf 126452897726564) (lf 14832607381) (lf 14832607381)) (node (lf 6107537483) (lf 131948912164916) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 1022425977802244128) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 7674692293861860409366) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 138549069406332) (lf 7674638258362913259556) (lf 1204363)) (node (lf 12550758539) (lf 131951999451214) (lf 12550758539) (lf 12550758539)) (node (lf 14564352197) (lf 8486466146488078221370) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 1022425980218163268) (lf 8523800663) (lf 8523800663))) (node (node (lf 13758734477) (lf 9060335668) (lf 1153040263674527792) (lf 13758734477)) (node (lf 3557187619) (lf 9371864818334892130348) (lf 3557187619) (lf 3557187619)) (node (lf 9224362949183415074970) (lf 1035945568885309526) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 747674508118507532) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 1080976068271767559) (lf 1153042464845299792) (lf 86871553228934)) (node (lf 13624729795) (lf 1135002771931119662) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022405086275698708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 8191327224318187470862) (lf 3309873) (lf 3309873))) (node (node (lf 122606218076303) (lf 1144046255204073479) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132727140365) (lf 138546787418164) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 90166597763108) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 8191075029336124031002) (lf 3211625) (lf 3211625)))) (node (node (node (lf 122887) (lf 963864887183458348) (lf 8191291207615796346916) (lf 122887)) (node (lf 8707709976289488486564) (lf 139648580960356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 9372026955618059157562) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105561) (lf 972891875365814352) (lf 2105561) (lf 2105561))) (node (node (lf 2214731791) (lf 102258474139655) (lf 8117504244514963456060) (lf 2214731791)) (node (lf 11437512784544503578646) (lf 9298140892434703007788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 9372081016405773746266) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1153035863212032012) (lf 3162383) (lf 3162383))) (node (node (lf 1270064576834265098) (lf 131950455947342) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 98531217821732469624815622) (lf 9298194936729743179822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 1022405086409916438) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195205) (lf 747678906165018644) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 95668115243054) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 963882476215304246) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 137999849865254) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 1153049058291286042) (lf 3359091) (lf 3359091)))) (node (node (node (lf 335897) (lf 95666437521454) (lf 7674728331454972461094) (lf 335897)) (node (lf 91277957943849737030778894) (lf 94561624293420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 1080976068271964236) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 1044959922616074328) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879587985) (lf 138547525812278) (lf 972891874627551294) (lf 11879587985)) (node (lf 1126002723126591642) (lf 981880382318608430) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610177982622) (lf 1022405085738827788) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293463) (lf 7674566188674247294990) (lf 3293463) (lf 3293463))) (node (node (lf 12684894363) (lf 1144031962022789206) (lf 12684894363) (lf 12684894363)) (node (lf 7047028805) (lf 102259816349748) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1022408385213284378) (lf 1941731) (lf 1941731)) (node (lf 3178833) (lf 8191291198819703324692) (lf 3178833) (lf 3178833))) (node (node (lf 11544076420) (lf 119857371365428) (lf 11544076420) (lf 11544076420)) (node (lf 100949364644900102929465358) (lf 1135024762163740726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1022431476434206768) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3539325) (lf 7674692299359418548256) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 112160790339660) (lf 1153040262600785952) (lf 548875)) (node (lf 3959791659) (lf 1080966175754420282) (lf 3959791659) (lf 3959791659)) (node (lf 6107586627) (lf 918836585276473402) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 140754334220348) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 1135002772535476270) (lf 140749300023344) (lf 10403045515)) (node (lf 11879702701) (lf 7896044227642150830124) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961290) (lf 139646433263694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067261) (lf 1153003977374351372) (lf 17249067261) (lf 17249067261))) (node (node (lf 1220629) (lf 1144016568860000314) (lf 8191291226307494019142) (lf 1220629)) (node (lf 1548449) (lf 8855274920576303972398) (lf 1548449) (lf 1548449)) (node (lf 811043) (lf 124804099719182) (lf 811043) (lf 811043)) (node (lf 3309863) (lf 999877188910563342) (lf 3309863) (lf 3309863))) (node (node (lf 990895282853200020) (lf 138547391594596) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13758980291) (lf 117654455762996) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 1022435873407041568) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 999881586957074454) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 139648581034110) (lf 7231970443788607258660) (lf 1597587)) (node (lf 33538393350181) (lf 117658348191830) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832836757) (lf 8486484160886587736122) (lf 14832836757) (lf 14832836757)) (node (lf 7986667575) (lf 1022439174357893188) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961593089371192508422) (lf 119855693643828) (lf 1153049059767681072) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 1080958476085739564) (lf 12550824083) (lf 12550824083)) (node (lf 8389369947) (lf 9298194958719975735382) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 963857191810515078) (lf 1144026464464650316) (lf 1153042465382170712) (lf 963857191810515078)) (node (lf 11953832472922519257092) (lf 8486466139891008454702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 1022420479438716948) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 1153043559927758862) (lf 3522869) (lf 3522869))) (node (node (lf 999887088878043286) (lf 1144052852877934716) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 100344827885064449117683724) (lf 1135039055815114804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 936838889090973732) (lf 7584210991) (lf 7584210991)) (node (lf 3359083) (lf 1153012774407028762) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1171591) (lf 94564711235591) (lf 6936768496512700645414) (lf 1171591)) (node (lf 8707709976289488437388) (lf 1135039058096914544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151174) (lf 112156897558604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 1022438075651555408) (lf 1024123) (lf 1024123))) (node (node (lf 3288473613) (lf 9060335670) (lf 8117540273311982485564) (lf 3288473613)) (node (lf 33539064422427) (lf 1135001672419672108) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376054863) (lf 1135039055815114852) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 8191345237617185357836) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 138547525812302) (lf 14698143899) (lf 14698143899)) (node (lf 963880284776317062) (lf 9372080992216517935150) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175145161) (lf 1022424877619511318) (lf 16175145161) (lf 16175145161)) (node (lf 3162439) (lf 7969786154746709934100) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 95668115456046) (lf 12013854883) (lf 12013854883)) (node (lf 8707800064226900869260) (lf 1080976068271767606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 1022435873809694758) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506547) (lf 6494001599448057430048) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187975) (lf 837765192095219717) (lf 8191291208715307974694) (lf 1187975)) (node (lf 96218744414351) (lf 981879282806980652) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 9298194953222417596492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910172) (lf 1044959922884509788) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1204243) (lf 918836587625283642) (lf 140751447654462) (lf 1204243)) (node (lf 68723570860077) (lf 1135002771930906670) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376104025) (lf 1022420478901846028) (lf 6376104025) (lf 6376104025)) (node (lf 3244315) (lf 8560027918612425900046) (lf 3244315) (lf 3244315))) (node (node (lf 14832328853) (lf 1035947769988956250) (lf 14832328853) (lf 14832328853)) (node (lf 13490512069) (lf 1080966172666970164) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022431474957811738) (lf 1958115) (lf 1958115)) (node (lf 3424599) (lf 1153049057888632852) (lf 3424599) (lf 3424599))) (node (node (lf 88858040197222780681601030) (lf 139648580960308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434573) (lf 1080983764853276726) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 1022439173015715888) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3441023) (lf 8560136014899087638560) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 10604306532) (lf 1153043561135718432) (lf 1138821)) (node (lf 11745468587) (lf 963882481047224396) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 9371864826031473524794) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 124808529051710) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1144009971319816199) (lf 1153030368069730352) (lf 1155085)) (node (lf 132503030849681) (lf 9297996777246626889772) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610379350227) (lf 1135039055815114830) (lf 122610379350227) (lf 122610379350227)) (node (lf 2105599) (lf 7674566187574735667212) (lf 2105599) (lf 2105599))) (node (node (lf 1220755) (lf 963882479369502796) (lf 8191345269503022563398) (lf 1220755)) (node (lf 2105521) (lf 7896125293534955274286) (lf 2105521) (lf 2105521)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 7674728318260832927758) (lf 3522861) (lf 3522861))) (node (node (lf 88521357615255) (lf 1080990361923141639) (lf 88521357615255) (lf 88521357615255)) (node (lf 14698504331) (lf 1144031961552699444) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 1130525562998865952) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 1153030366324899862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 94566925893676) (lf 936838887815757860) (lf 172037)) (node (lf 90673421238059478307651620) (lf 1144031963700510806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120960776290452) (lf 1035930175722520634) (lf 120960776290452) (lf 120960776290452)) (node (lf 17114783975) (lf 1022431477910601798) (lf 17114783975) (lf 17114783975))) (node (node (lf 96217938911371) (lf 126452763508788) (lf 990895278289043516) (lf 96217938911371)) (node (lf 29140480991253) (lf 963864884968865836) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 1035947767908565082) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 1153024868095590412) (lf 3260681) (lf 3260681))) (node (node (lf 2214797333) (lf 117656804573262) (lf 1153049062720471132) (lf 2214797333)) (node (lf 13758963909) (lf 981880382990008366) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 1022431474555158548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 1153003977911222292) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 837764099294576684) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 102259816349750) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 1022438072698765348) (lf 8523735119) (lf 8523735119)) (node (lf 3506539) (lf 1153024869035114522) (lf 3506539) (lf 3506539)))) (node (node (node (lf 57349) (lf 1035922481355735084) (lf 8191147093527231856678) (lf 57349)) (node (lf 34637904994343) (lf 6862972516317008347180) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748119) (lf 8043744298613848326220) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 1130525566220091472) (lf 2072827) (lf 2072827))) (node (node (lf 5436219409) (lf 119855827861558) (lf 8191345264005464424508) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 9371981911925203976236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 9372026979807314968678) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 7305586271203111387150) (lf 3227925) (lf 3227925))) (node (node (lf 14698111115) (lf 981902375571374166) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 117653515976756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 1022438071759241238) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 1153024868632461332) (lf 3375437) (lf 3375437))) (node (node (lf 55528894308389) (lf 1035923582410866734) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232238784583) (lf 6711525430) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856721) (lf 140752723427366) (lf 132507057856721) (lf 132507057856721)) (node (lf 3187075) (lf 6936768493214165762080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646737) (lf 918829990421299246) (lf 8191345251910836518950) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1144008871808237612) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 981902372551442510) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 140752723886174) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5570207763) (lf 963872583899070522) (lf 999920069864292414) (lf 5570207763)) (node (lf 16980091067) (lf 963865983540707374) (lf 16980091067) (lf 16980091067)) (node (lf 6376071201) (lf 1022431474018287628) (lf 6376071201) (lf 6376071201)) (node (lf 3244321) (lf 8191102044336818536462) (lf 3244321) (lf 3244321))) (node (node (lf 10805747853) (lf 1135026961791287386) (lf 10805747853) (lf 10805747853)) (node (lf 14027399365) (lf 963882476215304244) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 140752723329050) (lf 1859787) (lf 1859787)) (node (lf 3227993) (lf 1153009475603660822) (lf 3227993) (lf 3227993))) (node (node (lf 1035923583015338118) (lf 117658348077110) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 131948912345142) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 140749300523056) (lf 958563) (lf 958563)) (node (lf 8925921287) (lf 990879885126254624) (lf 8925921287) (lf 8925921287)))))) (node (node (node (node (node (lf 155653) (lf 94568604295212) (lf 1153030366995988512) (lf 155653)) (node (lf 3288670247) (lf 138549069316150) (lf 3288670247) (lf 3288670247)) (node (lf 114912656949392) (lf 1144040757645852726) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 936852083230507068) (lf 974899) (lf 974899))) (node (node (lf 2885787659) (lf 981880385204600878) (lf 846773491130138672) (lf 2885787659)) (node (lf 62125695688749) (lf 981879282806997036) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777879) (lf 1144031961552699470) (lf 1777879) (lf 1777879)) (node (lf 14093884496544365527102) (lf 7674485122781442850828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 8191246189211708604484) (lf 14161191059)) (node (lf 16980091053) (lf 1144009971319881774) (lf 16980091053) (lf 16980091053)) (node (lf 5973352481) (lf 140752723214348) (lf 5973352481) (lf 5973352481)) (node (lf 3227941) (lf 8191147080333092323342) (lf 3227941) (lf 3227941))) (node (node (lf 14832607393) (lf 1144034160575987719) (lf 14832607393) (lf 14832607393)) (node (lf 15638143177) (lf 1135019264605519924) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 1022420480244023328) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440987) (lf 1153012774138593302) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 138549069316101) (lf 7674593222366639472676) (lf 1204359)) (node (lf 12550791339) (lf 117658348077134) (lf 12550791339) (lf 12550791339)) (node (lf 14698569923) (lf 1135009369000886330) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 127558583386174) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758472331) (lf 112159112134708) (lf 8117540266714912718896) (lf 13758472331)) (node (lf 1466419) (lf 918828888695078956) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 7674584201973245181964) (lf 2105585) (lf 2105585))) (node (node (lf 84023517546404981246148614) (lf 1035940073407561804) (lf 8191327260602071187536) (lf 84023517546404981246148614)) (node (lf 5570650179) (lf 95664223141934) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 140754333843470) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8117504219226196017166) (lf 3211569) (lf 3211569))) (node (node (lf 122606352326799) (lf 1135039056419192944) (lf 122606352326799) (lf 122606352326799)) (node (lf 51132458688525) (lf 1144034160575987764) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484269) (lf 747687706351681572) (lf 16980484269) (lf 16980484269)) (node (lf 3408231) (lf 1153042460952985622) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1351813) (lf 918828890909671468) (lf 7674737337554715590692) (lf 1351813)) (node (lf 97318390243469) (lf 126454441230436) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587207) (lf 9298194943326812946490) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023641) (lf 1044959921408114758) (lf 2023641) (lf 2023641))) (node (node (lf 783713206178758790) (lf 139646903238708) (lf 8191246184813662093372) (lf 783713206178758790)) (node (lf 93091568025196665124454420) (lf 981879283478380588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810637) (lf 9298194960918998990938) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 8191246158425383026700) (lf 3244301) (lf 3244301))) (node (node (lf 1270046982567772170) (lf 126452897726542) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 56630687948871) (lf 1080959575597547566) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 140752723279892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1080958479173025836) (lf 1335331) (lf 1335331)) (node (lf 130306960662733) (lf 1135009369000722486) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194287) (lf 1022413883576811558) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 1153035864151556122) (lf 3441009) (lf 3441009)))) (node (node (node (lf 204817) (lf 1144008872278605868) (lf 882796790993633318) (lf 204817)) (node (lf 34637770711055) (lf 8855220876281263800364) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976631447) (lf 981896875664425036) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366109) (lf 1022438076188426328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715085) (lf 131948911968263) (lf 140750642249790) (lf 10805715085)) (node (lf 1126003273486450842) (lf 918829986595897390) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 1022398488668962828) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 1153006176531857422) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 1080981567239487574) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7047028807) (lf 138546787041332) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 140754333909014) (lf 614443) (lf 614443)) (node (lf 3440975) (lf 1153029266679037972) (lf 3440975) (lf 3440975))) (node (node (lf 94569074278532) (lf 102265185058868) (lf 94569074278532) (lf 94569074278532)) (node (lf 100949364644900102929465414) (lf 117654455762998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419314353) (lf 124806381420592) (lf 141303419314353) (lf 141303419314353)) (node (lf 3441021) (lf 8560081971703559094304) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548871) (lf 10604306484) (lf 1153035864554209312) (lf 548871)) (node (lf 7046832169) (lf 981886983952089146) (lf 7046832169) (lf 7046832169)) (node (lf 1080978823225868432) (lf 918836583800078394) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 1022439173821022268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9597722763) (lf 1035923580867362862) (lf 8560136023695180660784) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 1144008871808253996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189211) (lf 126450683117646) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061709118619870) (lf 8191020978444014092300) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 8191327254005001420868) (lf 12013756563)) (node (lf 69823216672815) (lf 8043618181331607306286) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585318751787155488) (lf 1022405085873045518) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3211559) (lf 7674692289463813898254) (lf 3211559) (lf 3211559))) (node (node (lf 14832607373) (lf 131950321729636) (lf 14832607373) (lf 14832607373)) (node (lf 6107553867) (lf 138546787237940) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 936836690067718176) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 8191201127926667378710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 139648580960261) (lf 7969786163542802956324) (lf 1335435)) (node (lf 1417261) (lf 138549069316174) (lf 1417261) (lf 1417261)) (node (lf 14564352149) (lf 8855401027962940342330) (lf 14564352149) (lf 14564352149)) (node (lf 8523800631) (lf 1022431477776384068) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 117656670355508) (lf 8191345257408394657840) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 981879282807193644) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956382669815962) (lf 1080981565830103126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 8191102043237306908684) (lf 3293443) (lf 3293443))) (node (node (lf 963857191810515078) (lf 1135019265209892940) (lf 1153043564356943952) (lf 963857191810515078)) (node (lf 14161600707) (lf 1144009971320078382) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1022407285298987028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326257) (lf 1153040261392826382) (lf 3326257) (lf 3326257))) (node (node (lf 122606218043535) (lf 1144046255808168048) (lf 122606218043535) (lf 122606218043535)) (node (lf 51132458639373) (lf 139646433263668) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 124805576114212) (lf 7584211047) (lf 7584211047)) (node (lf 3228009) (lf 8191093043734633545754) (lf 3228009) (lf 3228009)))) (node (node (node (lf 188423) (lf 963864887317676076) (lf 1153035864822644772) (lf 188423)) (node (lf 8707655931444491223180) (lf 1080990365010231398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 9372080998813587701818) (lf 48934106488855) (lf 48934106488855)) (node (lf 1908953) (lf 1022435876628267088) (lf 1908953) (lf 1908953))) (node (node (lf 3288473615) (lf 112159112134710) (lf 8191291220809935880252) (lf 3288473615)) (node (lf 93696104730988573316399126) (lf 9371927868729675431980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087639) (lf 1080990361923141732) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 8117540246923703418892) (lf 3211535) (lf 3211535))) (node (node (lf 10671579283) (lf 138546787237893) (lf 10671579283) (lf 10671579283)) (node (lf 118210990497987) (lf 9371981913024715604014) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282160193960214593576) (lf 1022407285433204758) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227973) (lf 8191102047635353419796) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 95668115259438) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 981896874993221686) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788341934) (lf 1022424878693253158) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3391859) (lf 6493992592248802672672) (lf 3391859) (lf 3391859)))) (node (node (node (lf 598057) (lf 95666437537838) (lf 8191237165519779430438) (lf 598057)) (node (lf 97318524510351) (lf 918828887084269612) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 1135019264605716556) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 140752723837016) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14027071633) (lf 139646903238710) (lf 990906273405468734) (lf 14027071633)) (node (lf 1548349) (lf 95664222928942) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 1022407284762116108) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326231) (lf 1153009475066789902) (lf 3326231) (lf 3326231))) (node (node (lf 14832378011) (lf 1144031962157006934) (lf 14832378011) (lf 14832378011)) (node (lf 5973352521) (lf 963872580610506804) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1022420479841370138) (lf 2056429) (lf 2056429)) (node (lf 3211601) (lf 1153035863748902932) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 10604019764) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 1144031961552699446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014896) (lf 936845487771353136) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3359103) (lf 7969840204539308245024) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 10604306510) (lf 8191345248612301635616) (lf 286739)) (node (lf 3154468899) (lf 1135009371282964538) (lf 3154468899) (lf 3154468899)) (node (lf 6107586579) (lf 8486421110491804434490) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 124807723647038) (lf 2023603) (lf 2023603))) (node (node (lf 11476787339) (lf 1135002772669693998) (lf 7674728336952530599984) (lf 11476787339)) (node (lf 132503030849709) (lf 8043618180232095678508) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357961242) (lf 1080990361923141710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304359002353) (lf 8191048000041778364428) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1243006692703223812) (lf 1144016568389681159) (lf 1153035867104346182) (lf 1243006692703223812)) (node (lf 2105533) (lf 9297996778346138517550) (lf 2105533) (lf 2105533)) (node (lf 1892579) (lf 1022424877082640398) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 1044913185855356942) (lf 3375405) (lf 3375405))) (node (node (lf 990895282853200012) (lf 138547525812324) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14698520779) (lf 1035945568885194804) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 1130522264463933472) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 140747555192854) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 783720902088310828) (lf 7969840206738331500580) (lf 1597603)) (node (lf 26941055082509) (lf 1035945572643422294) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564237461) (lf 8855419042361449857082) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 1044959921273897028) (lf 2089207) (lf 2089207))) (node (node (lf 81605370723237347941498886) (lf 119855827861556) (lf 882808885621538876) (lf 81605370723237347941498886)) (node (lf 102266595197074) (lf 1135001672419491884) (lf 102266595197074) (lf 102266595197074)) (node (lf 68725718605901) (lf 9298239994716249522262) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 1153018271025725452) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 1144026463994478599) (lf 1153043564893814872) (lf 1677910037)) (node (lf 11953940559313576148996) (lf 8855401021365870575662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 1022424877485293588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 1153049057485979662) (lf 3424567) (lf 3424567))) (node (node (lf 999887088878043278) (lf 783720903766032428) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 100344827939109294114947084) (lf 1144046255204073524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 1022431475628900388) (lf 8523735143) (lf 8523735143)) (node (lf 3391851) (lf 6936768489915630878746) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 94567060504620) (lf 792724798043455526) (lf 1237127)) (node (lf 1433647) (lf 1144046257351671920) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1035940071326990412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 999913473130086480) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 117656670355510) (lf 8191327249606954909756) (lf 5435957261)) (node (lf 34638576050203) (lf 1144008871808630828) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604055) (lf 1144046255204073572) (lf 8523604055) (lf 8523604055)) (node (lf 3326223) (lf 7674512145478718750734) (lf 3326223) (lf 3326223))) (node (node (lf 12550627475) (lf 139646903238734) (lf 12550627475) (lf 12550627475)) (node (lf 1035937878814244998) (lf 102258474139700) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033582792) (lf 1022425977131155478) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211591) (lf 1153018271562596372) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 963865988372807726) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 1135019264605519926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1022438072832983078) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539315) (lf 7674593220167616217120) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646727) (lf 837765197128482862) (lf 1153035864956862502) (lf 1646727)) (node (lf 131403384938639) (lf 94564711301164) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 9298239989218691383372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910140) (lf 140752723869788) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1543675923) (lf 102263507501114) (lf 990910671452045374) (lf 1543675923)) (node (lf 68723570810925) (lf 1144009971319865390) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376104017) (lf 124803965501452) (lf 6376104017) (lf 6376104017)) (node (lf 3277083) (lf 1153011674090078222) (lf 3277083) (lf 3277083))) (node (node (lf 12684845197) (lf 1035947770123173978) (lf 12684845197) (lf 12684845197)) (node (lf 14027399367) (lf 1135009369000722484) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1022435873004388378) (lf 2056431) (lf 2056431)) (node (lf 3473751) (lf 8191048005539336503318) (lf 3473751) (lf 3473751))) (node (node (lf 88859811084653856798556166) (lf 102265185058870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 1135026961187029046) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 1044959919931719728) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3473791) (lf 1153024869437767712) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 126454441500774) (lf 1153049058693939232) (lf 1204357)) (node (lf 11611234467) (lf 981896879556739148) (lf 11611234467) (lf 11611234467)) (node (lf 1728659) (lf 981886979388588090) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 124809065988158) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 1144009971924451374) (lf 7969930285327948841008) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350171) (lf 1144046255204073550) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067249) (lf 8117288045344570212364) (lf 17249067249) (lf 17249067249))) (node (node (lf 1237015) (lf 981896877879017548) (lf 1153042464174211142) (lf 1237015)) (node (lf 2105505) (lf 9298077843139431333934) (lf 2105505) (lf 2105505)) (node (lf 107598678076773038304280644) (lf 1022435872199081998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 8191237152325639897102) (lf 3408175) (lf 3408175))) (node (node (lf 88521357615247) (lf 1135033558861054054) (lf 88521357615247) (lf 88521357615247)) (node (lf 1679437) (lf 119853479051316) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 1044959918857977888) (lf 16980517101) (lf 16980517101)) (node (lf 3424613) (lf 8191291199919214952470) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 94561624227845) (lf 999889283538468900) (lf 303109)) (node (lf 90673421184014633310388236) (lf 119857371447386) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118761350267028) (lf 1080966172667314234) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114783959) (lf 1022435875957178438) (lf 17114783959) (lf 17114783959))) (node (node (lf 6420178585566483398790) (lf 126452897726516) (lf 999902477678002236) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 8486466138791496826924) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810651) (lf 1080983764853358682) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 936825693676224524) (lf 3293449) (lf 3293449))) (node (node (lf 5972893717) (lf 119855693643854) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 8855419035764380090414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 1022435872601735188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 8191048004439824875540) (lf 3440955) (lf 3440955))) (node (node (lf 158331889188880) (lf 918828892587393068) (lf 158331889188880) (lf 158331889188880)) (node (lf 112713566560397) (lf 981886979388424246) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 1022439172210409508) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 999883785980330010) (lf 3539307) (lf 3539307)))) (node (node (node (lf 139271) (lf 1080958477495304236) (lf 1153018272770555942) (lf 139271)) (node (lf 26941189316623) (lf 7895990184446622285868) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 963882477154910284) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089211) (lf 1044959922079203408) (lf 2089211) (lf 2089211))) (node (node (lf 9731956877) (lf 8926298166) (lf 1153042463503122492) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 9298239971626505338924) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 9372081023002843512934) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 7674521152677973508110) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 117656670470230) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 119852807667764) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1022439171270885398) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 936830091722735636) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 1080959578684653614) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535523106831) (lf 126450682937398) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856689) (lf 140748629434406) (lf 132507057856689) (lf 132507057856689)) (node (lf 3219847) (lf 7674638256163890004000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109960827551876) (lf 95666437734446) (lf 1153042462026727462) (lf 109960827551876)) (node (lf 1071953480082866318) (lf 837764092583657516) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5973401673) (lf 117654455763022) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 140754334498910) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 981886982274367546) (lf 140752253059134) (lf 1812127763)) (node (lf 12685107373) (lf 981880382318624814) (lf 12685107373) (lf 12685107373)) (node (lf 6376005665) (lf 1022435872064864268) (lf 6376005665) (lf 6376005665)) (node (lf 3277089) (lf 8560036925811680657422) (lf 3277089) (lf 3277089))) (node (node (lf 12684894357) (lf 1135026961187028999) (lf 12684894357) (lf 12684894357)) (node (lf 14564270277) (lf 981896874993221684) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 140754333941786) (lf 1859755) (lf 1859755)) (node (lf 3277145) (lf 7674584207470803320854) (lf 3277145) (lf 3277145))) (node (node (lf 126455045701766) (lf 119857371365430) (lf 126455045701766) (lf 126455045701766)) (node (lf 7583965201) (lf 138546787418166) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 140754334122032) (lf 958547) (lf 958547)) (node (lf 8926117895) (lf 999887084515213344) (lf 8926117895) (lf 8926117895)))))) (node (node (node (node (node (lf 90119) (lf 95668115922990) (lf 7969930276531855818784) (lf 90119)) (node (lf 7046766631) (lf 139648580960310) (lf 7046766631) (lf 7046766631)) (node (lf 1080978823225868432) (lf 1135039055815114806) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811091) (lf 1022431477239513148) (lf 811091) (lf 811091))) (node (node (lf 5033271307) (lf 981880385338818606) (lf 7674692308155511570480) (lf 5033271307)) (node (lf 62125695688745) (lf 94564711317548) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384969) (lf 119853479051342) (lf 14564384969) (lf 14564384969)) (node (lf 115457101795695841518534718) (lf 1152999579327774732) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403111059) (lf 1080966174076698682) (lf 8191291225207982391364) (lf 10403111059)) (node (lf 34638576148527) (lf 7527109347266800336942) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585318752055656528) (lf 140754333827084) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3260709) (lf 8560081961807954444302) (lf 3260709) (lf 3260709))) (node (node (lf 12684796045) (lf 1144034161180262490) (lf 12684796045) (lf 12684796045)) (node (lf 1663051) (lf 1144026463994478644) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 124805307678752) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 8191147084731138834454) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 138549069389948) (lf 1153012775078117412) (lf 1335431)) (node (lf 11745452171) (lf 119857371365454) (lf 11745452171) (lf 11745452171)) (node (lf 14698569875) (lf 1144016568389845050) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 17181728830) (lf 7852564533) (lf 7852564533))) (node (node (lf 11611021453) (lf 112159246352436) (lf 8191327243009885143088) (lf 11611021453)) (node (lf 3691421747) (lf 8486421102795223040044) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 9298140915524447191126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238889312262) (lf 1035940073541779532) (lf 1153040265822011472) (lf 10256777044238889312262)) (node (lf 13356277955) (lf 1035923578652573742) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022399588717477908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 8191291195521168441358) (lf 3244337) (lf 3244337))) (node (node (lf 87421577519247) (lf 1135039056553410672) (lf 87421577519247) (lf 87421577519247)) (node (lf 51132727140421) (lf 126450683117620) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 1022420480512458788) (lf 15906480301) (lf 15906480301)) (node (lf 3424615) (lf 8560289131788860375062) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 918828887084204039) (lf 8191246171619522560036) (lf 1613957)) (node (lf 103915728511117) (lf 131951999451236) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106587159) (lf 9371981919621785370682) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248887001) (lf 140752723689542) (lf 17248887001) (lf 17248887001))) (node (node (lf 1187857) (lf 139647037456436) (lf 1153030368875036732) (lf 1187857)) (node (lf 34638307581975) (lf 8486484153190006341676) (lf 34638307581975) (lf 34638307581975)) (node (lf 2072797) (lf 9298239996915272777818) (lf 2072797) (lf 2072797)) (node (lf 3260685) (lf 1153030365653811212) (lf 3260685) (lf 3260685))) (node (node (lf 1270064574753816586) (lf 131950321729614) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 98530627489893313900199942) (lf 1135002771931299886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 140754333892628) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1135001674701570092) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 1144016568389681206) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 1022420480646676518) (lf 17114718439) (lf 17114718439)) (node (lf 3457393) (lf 8191327230915257237530) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335889) (lf 1144008871808172039) (lf 999890383050096678) (lf 335889)) (node (lf 91277957943850287122169894) (lf 9297942734051098345516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118211661586583) (lf 9298140910026889052236) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 1022439175700070488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11879456909) (lf 131950455947318) (lf 999907975236206654) (lf 11879456909)) (node (lf 1126003273486385306) (lf 95662746533934) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202699579551) (lf 1022399588180606988) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 6125039686479826386958) (lf 3227927) (lf 3227927))) (node (node (lf 10805797013) (lf 1135024762768031830) (lf 10805797013) (lf 10805797013)) (node (lf 5436416069) (lf 139646432886836) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1022405086678351898) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 7674737328758622568468) (lf 3457359) (lf 3457359))) (node (node (lf 11074289796) (lf 112160789856308) (lf 11074289796) (lf 11074289796)) (node (lf 100948774286038799349235726) (lf 1035945568885194806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789224625) (lf 1022424879364341808) (lf 132506789224625) (lf 132506789224625)) (node (lf 3473789) (lf 1153018272367902752) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155659) (lf 10604306486) (lf 8117540257918819696672) (lf 155659)) (node (lf 1400875) (lf 102265185402938) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7896125300132025040954) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1044959920737026108) (lf 2056439) (lf 2056439))) (node (node (lf 10403029131) (lf 1080959577006932014) (lf 1153024870511509552) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 7527109346167288709164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398278171) (lf 131948912345166) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118554334) (lf 1153002877862707212) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 8191345268403510935620) (lf 14161240211)) (node (lf 1432179320012849198) (lf 837765194913890350) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 827491) (lf 1022408384407977998) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 8560136005003482988558) (lf 3227943) (lf 3227943))) (node (node (lf 846764701211852940) (lf 131948912345095) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 6107521091) (lf 139646433083444) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 1022431475360464928) (lf 7584194605) (lf 7584194605)) (node (lf 3375457) (lf 1153024868766679062) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 139648581017726) (lf 1153018272636338212) (lf 1597579)) (node (lf 26941055131661) (lf 139648580960334) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832787605) (lf 9298122885732774887482) (lf 14832787605) (lf 14832787605)) (node (lf 7986798679) (lf 1022435875822960708) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 117656804573236) (lf 1153042462697816112) (lf 1171471)) (node (lf 3959873587) (lf 94564711514156) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 1144031961552814166) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 1153012773467504652) (lf 3416479) (lf 3416479))) (node (node (lf 117657878806662) (lf 1135019265344110668) (lf 1153049061915164752) (lf 117657878806662)) (node (lf 8338874188302428700867) (lf 8043744282121173909550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 1022408384810631188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 8191345238716696985614) (lf 3424565) (lf 3424565))) (node (node (lf 720663361889681550) (lf 1144052852273938437) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 100344827939109294114947140) (lf 1080990361923141684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 1022424878559035428) (lf 8523751535) (lf 8523751535)) (node (lf 3309929) (lf 6936723453919357091866) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 981879285692973100) (lf 8191327236412815376420) (lf 319495)) (node (lf 8707709976289488486540) (lf 1135033560538775654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 47834326425623) (lf 963882476215320652) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999036632) (lf 1130522267685158992) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 5435957263) (lf 8926117942) (lf 8560226102284798001212) (lf 5435957263)) (node (lf 1531963) (lf 1035922479141126188) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 1135033558256894052) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 8191327223218675843084) (lf 3244303) (lf 3244303))) (node (node (lf 10671579275) (lf 138547391594574) (lf 10671579275) (lf 10671579275)) (node (lf 127008023060679) (lf 9298239972726016966702) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145191) (lf 1022408384944848918) (lf 16175145191) (lf 16175145191)) (node (lf 3260741) (lf 1153012774004375572) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 837765198806204462) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132676) (lf 112156897542198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1022425978204897318) (lf 1974385) (lf 1974385)) (node (lf 3424627) (lf 7674584212968361459744) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014184452) (lf 95661135872007) (lf 8191246172719034187814) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 94563234906156) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 1144026463994675276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 140754334449752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14027202705) (lf 139646432886791) (lf 999913472794427454) (lf 14027202705)) (node (lf 33539064504365) (lf 1035923578652360750) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790238) (lf 1022408384273760268) (lf 139652943790238) (lf 139652943790238)) (node (lf 3162395) (lf 6125057700878335901710) (lf 3162395) (lf 3162395))) (node (node (lf 10403094669) (lf 119855693725786) (lf 10403094669) (lf 10403094669)) (node (lf 7047094345) (lf 981886979388424244) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1022424877887946778) (lf 1941707) (lf 1941707)) (node (lf 3244369) (lf 8191327227616722354196) (lf 3244369) (lf 3244369))) (node (node (lf 30239724199971) (lf 131951999451188) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712209) (lf 119853479051318) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1022435874480783408) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3383707) (lf 8117414157129253093408) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 117658348478550) (lf 1153042461624074272) (lf 548883)) (node (lf 3959808043) (lf 1144016570537721914) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 8855355991966666555450) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 124807857881150) (lf 2056419) (lf 2056419))) (node (node (lf 13624270987) (lf 1144009971319816197) (lf 1153029268558086192) (lf 13624270987)) (node (lf 11879702673) (lf 837764095402262572) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825608357357895706) (lf 1135033558256894030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067261) (lf 6051252709085342334988) (lf 17249067261) (lf 17249067261))) (node (node (lf 10182836929063844724740) (lf 1144016568994218042) (lf 8191327255104513048646) (lf 10182836929063844724740)) (node (lf 17248526513) (lf 9371783754641110941742) (lf 17248526513) (lf 17248526513)) (node (lf 1859779) (lf 1022425976594284558) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 140747018321934) (lf 3440941) (lf 3440941))) (node (node (lf 990895282450497676) (lf 139646903238756) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13758980235) (lf 1080981565829988404) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 1022438072430329888) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 8191237156723686408214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 783720896249823239) (lf 8117414159328276348964) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1080981568917209174) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832672917) (lf 9298140900131284402234) (lf 14832672917) (lf 14832672917)) (node (lf 2023655) (lf 140752723673156) (lf 2023655) (lf 2023655))) (node (node (lf 96216999387275) (lf 8926298164) (lf 936852081955291196) (lf 96216999387275)) (node (lf 33538661834789) (lf 1144008871808450604) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369933) (lf 9372026971011221946454) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 846753699920838668) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 8560289170271767347292) (lf 2214797335)) (node (lf 11953940561512800755716) (lf 9298122879135705120814) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394278) (lf 1022425976996937748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 7674521155976508391444) (lf 3473719) (lf 3473719))) (node (node (lf 999887088878010510) (lf 94568603615276) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 100344827939109294114897932) (lf 1144052852273938484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 936838890701586468) (lf 7449927759) (lf 7449927759)) (node (lf 3441003) (lf 8191147086930162090010) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 1035922481221517356) (lf 7674638259462424887334) (lf 1368199)) (node (lf 26941189349415) (lf 1144052854421438588) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038389123694614) (lf 1135019264605536332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 1022439175163199568) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 117656804573238) (lf 8560262131081817030716) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 8855473077860397006892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604047) (lf 1144052852273938532) (lf 8523604047) (lf 8523604047)) (node (lf 3178773) (lf 8559955861018387841038) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 139647037456462) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 112155286749236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 1022431474689376278) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 846758097967349780) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 981880386882322478) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1144026463994478646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 1022439172344627238) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3252619) (lf 8191102054232423186464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187973) (lf 837765192095219719) (lf 8191327237512327004198) (lf 1187973)) (node (lf 792729753094504590) (lf 1080958476085526572) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076798002144061472918) (lf 9372026965513663807564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606779068) (lf 140754334482524) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1812111379) (lf 102259816349703) (lf 999917870841004094) (lf 1812111379)) (node (lf 12685107373) (lf 918829986595913774) (lf 12685107373) (lf 12685107373)) (node (lf 6376103969) (lf 1022424876948422668) (lf 6376103969) (lf 6376103969)) (node (lf 3178785) (lf 6936723447322287325198) (lf 3178785) (lf 3178785))) (node (node (lf 14832328845) (lf 1080983766396960858) (lf 14832328845) (lf 14832328845)) (node (lf 14564270279) (lf 1144016568389681204) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1022438072027676698) (lf 1958091) (lf 1958091)) (node (lf 3490135) (lf 7674566193072293806102) (lf 3490135) (lf 3490135))) (node (node (lf 127005338427555) (lf 112160789856310) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465169) (lf 1144034160575987766) (lf 5436465169) (lf 5436465169)) (node (lf 974965) (lf 140749300326448) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 936836688792502304) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 131951999623280) (lf 6936723459416915230756) (lf 1335429)) (node (lf 12550774955) (lf 112160790052940) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 102261292908602) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 124809334456382) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 8925921332) (lf 8117504237917893689392) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 918828887218683948) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 1144052852273938510) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249050865) (lf 8191075021639542636556) (lf 17249050865) (lf 17249050865))) (node (node (lf 47832447000599) (lf 981896878013235276) (lf 1153043563685855302) (lf 47832447000599)) (node (lf 17248428193) (lf 9371864819434403758126) (lf 17248428193) (lf 17248428193)) (node (lf 107598678076773038304280612) (lf 1022438071222370318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 1153029266276384782) (lf 3440943) (lf 3440943))) (node (node (lf 122606352326811) (lf 1135033558995271782) (lf 122606352326811) (lf 122606352326811)) (node (lf 44535388921869) (lf 1035947767908483124) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 140752723378208) (lf 16175177933) (lf 16175177933)) (node (lf 3457381) (lf 1153035863883120662) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 94566925910060) (lf 140748494716964) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1080983767940464730) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960373522580) (lf 1135009369001066554) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781975) (lf 1022438074980466758) (lf 16577781975) (lf 16577781975))) (node (node (lf 711647915559436422) (lf 131950321729588) (lf 140750105329724) (lf 711647915559436422)) (node (lf 64324987297813) (lf 8855401020266358947884) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853197) (lf 1135026961187111002) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 999876089398935564) (lf 3326217) (lf 3326217))) (node (node (lf 5972959257) (lf 119855827861582) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 9298140893534214635566) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022438071625023508) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 1153006176934510612) (lf 3473723) (lf 3473723))) (node (node (lf 10805829777) (lf 94568603828268) (lf 10805829777) (lf 10805829777)) (node (lf 121510062301381) (lf 102261292744758) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 8191246166121964421146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204807) (lf 1080958476085460999) (lf 846767993571999782) (lf 204807)) (node (lf 34637904994319) (lf 8043564137036567134252) (lf 34637904994319) (lf 34637904994319)) (node (lf 122610110881943) (lf 8855401037858544992332) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 140751447810128) (lf 2056411) (lf 2056411))) (node (node (lf 10805715087) (lf 126452763508790) (lf 1153043563014766652) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 9372026947921477763116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 9372081028500401651824) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293461) (lf 8117243010447808053262) (lf 3293461) (lf 3293461))) (node (node (lf 102815008776339) (lf 117656804687958) (lf 102815008776339) (lf 102815008776339)) (node (lf 4899528773) (lf 6711328820) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1130525562327777302) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 999880487445446676) (lf 3490125) (lf 3490125))) (node (node (lf 88253503491431971867082756) (lf 1135002774213197870) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232238784527) (lf 131948912164918) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419347121) (lf 140754334040102) (lf 141303419347121) (lf 141303419347121)) (node (lf 3375485) (lf 7969786161343779700768) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 95666571952174) (lf 8560289140584953397286) (lf 1138699)) (node (lf 1071953480082833550) (lf 918828887084285996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973401625) (lf 1035945568885194830) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902529118) (lf 140753059471464) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 981886982408585274) (lf 140752387293246) (lf 10134659219)) (node (lf 16980091067) (lf 1035923578652377134) (lf 16980091067) (lf 16980091067)) (node (lf 6241853521) (lf 1022438071088152588) (lf 6241853521) (lf 6241853521)) (node (lf 3522851) (lf 1153012773601722382) (lf 3522851) (lf 3522851))) (node (node (lf 14832378005) (lf 1135026961925505114) (lf 14832378005) (lf 14832378005)) (node (lf 15638012101) (lf 112156897542196) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1022407286104293408) (lf 2056395) (lf 2056395)) (node (lf 3342681) (lf 8191093041535610290198) (lf 3342681) (lf 3342681))) (node (node (lf 126455515504774) (lf 10604019766) (lf 126455515504774) (lf 126455515504774)) (node (lf 101553901283135817486237712) (lf 139646433263670) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 124807186726972) (lf 958515) (lf 958515)) (node (lf 131950455947269) (lf 140748226281504) (lf 131950455947269) (lf 131950455947269)))))) (node (node (node (node (node (lf 155655) (lf 10603626501) (lf 8117504229121800667168) (lf 155655)) (node (lf 3288670245) (lf 918836589168787514) (lf 3288670245) (lf 3288670245)) (node (lf 131955422757008) (lf 1144046255204073526) (lf 131955422757008) (lf 131955422757008)) (node (lf 811059) (lf 1022435875286089788) (lf 811059) (lf 811059))) (node (node (lf 1812062219) (lf 95666437914670) (lf 7969840213335401267248) (lf 1812062219)) (node (lf 62125695672361) (lf 1080958476085542956) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777865) (lf 1135026961187029070) (lf 1777865) (lf 1777865)) (node (lf 9445881521099734106334) (lf 6051198665889813790732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 69823216705591) (lf 837765193437495342) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585318752055656480) (lf 1022398488803180558) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3309861) (lf 1153018271159943182) (lf 3309861) (lf 3309861))) (node (node (lf 14832279693) (lf 126452763508836) (lf 14832279693) (lf 14832279693)) (node (lf 5302231115) (lf 119852807864372) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 1022424878290599968) (lf 7584194661) (lf 7584194661)) (node (lf 3490139) (lf 1153018271696814102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 138549069316103) (lf 6936768495413189017636) (lf 1597575)) (node (lf 12550758563) (lf 126454441230414) (lf 12550758563) (lf 12550758563)) (node (lf 14832836819) (lf 8043744288718243676218) (lf 14832836819) (lf 14832836819)) (node (lf 8523800679) (lf 17181925438) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758505101) (lf 8926117940) (lf 8560262124484747264048) (lf 13758505101)) (node (lf 3959857203) (lf 9298077842039919706156) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 9371927891819419615318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 1153011673955860492) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532435) (lf 1080976069681348684) (lf 8191345275000580702288) (lf 118208171532435)) (node (lf 13624713411) (lf 1080959575597367342) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022401787740766228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 1153035863346249742) (lf 3260721) (lf 3260721))) (node (node (lf 122606218076311) (lf 1144046255673950320) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 131948912345140) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399170220) (lf 1130506871569350692) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3457383) (lf 1153043560464629782) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 94566926106668) (lf 8117504231320823922724) (lf 1105927)) (node (lf 6936768500368374268044) (lf 138549069316196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 9298239979323086733370) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105577) (lf 140754334302278) (lf 2105577) (lf 2105577))) (node (node (lf 1140973581) (lf 102263507337270) (lf 7969930291925018607676) (lf 1140973581)) (node (lf 11437512784544503578662) (lf 8855419034664868462636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16980353229) (lf 9372026973210245202010) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 8191291194421656813580) (lf 3326221) (lf 3326221))) (node (node (lf 1270064576834265106) (lf 131948912164871) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 98531217785703672605851654) (lf 1144009971320258606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 1022401787874983958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 8191093040436098662420) (lf 3178821) (lf 3178821))) (node (node (lf 87650737709102135901454371) (lf 1144008873956327468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 130306155323533) (lf 112155421147190) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 124805710331942) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 8191345245313766752282) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598033) (lf 1144008872412823596) (lf 140748628934694) (lf 598033)) (node (lf 91277957943850287122169870) (lf 9371729710346070769708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 1130525566756962392) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14026940557) (lf 138547391594550) (lf 140750776483902) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 963865983540690990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790294) (lf 1022401787203895308) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277079) (lf 6493974567954688507918) (lf 3277079) (lf 3277079))) (node (node (lf 10805797005) (lf 1135024762902249558) (lf 10805797005) (lf 10805797005)) (node (lf 5973286981) (lf 918836583665713204) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1022407285701640218) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 1153030366190682132) (lf 3490127) (lf 3490127))) (node (node (lf 94569074278532) (lf 10603839540) (lf 94569074278532) (lf 94569074278532)) (node (lf 100949364581849158054887438) (lf 1080981565829988406) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419117745) (lf 936845486160740400) (lf 141303419117745) (lf 141303419117745)) (node (lf 3506557) (lf 846764695037116448) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 102265185689658) (lf 8191327234213792120864) (lf 286731)) (node (lf 3154485291) (lf 1035930179480633402) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 8043699252721969889338) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 140752723607612) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 1080959577141149742) (lf 999895880608235568) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 837764093925867564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 50033349713947) (lf 138546787418190) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678942) (lf 8191029985643268849676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7748434236364146507923) (lf 1144016568389681157) (lf 8117504250012521594950) (lf 7748434236364146507923)) (node (lf 1548465) (lf 8486340039101441851438) (lf 1548465) (lf 1548465)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 1153024868229808142) (lf 3260711) (lf 3260711))) (node (node (lf 990879889287708812) (lf 131950455947364) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 6107521035) (lf 981902372551442484) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 1130517866417356832) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 936831191234363414) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 139648580960263) (lf 846766894060372004) (lf 1335443)) (node (lf 33538124898317) (lf 981902377114878038) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832836805) (lf 9371909862027747311674) (lf 14832836805) (lf 14832836805)) (node (lf 7986798647) (lf 1022438074846249028) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961448974183116652550) (lf 119852807651333) (lf 1153043562209460272) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 1035922479140945964) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 8855473100950141190230) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795))) (node (node (lf 117658348609670) (lf 1144026463994478597) (lf 8191345279398627213400) (lf 117658348609670)) (node (lf 1613893) (lf 963865984480493614) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1022413882368851988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 1153042460416114702) (lf 3473717) (lf 3473717))) (node (node (lf 8191075032088930599054) (lf 1144052852743716988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344237589254090412032012) (lf 1144040757645852724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 1022425978070679588) (lf 7584211023) (lf 7584211023)) (node (lf 3342697) (lf 8191102050933888303130) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 94566926286892) (lf 1153042461892509732) (lf 581639)) (node (lf 8707709974640019669132) (lf 1144040759793533030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 981896874993238092) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 990906273875329104) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 5234933767) (lf 1153035866433257532) (lf 2214731789)) (node (lf 34638710399003) (lf 1080958476085919788) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 1144040757645852772) (lf 8523604059) (lf 8523604059)) (node (lf 3260687) (lf 1153040261258608652) (lf 3260687) (lf 3260687))) (node (node (lf 12550660251) (lf 138546787237895) (lf 12550660251) (lf 12550660251)) (node (lf 127008023044291) (lf 9372026949020989390894) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257865) (lf 1022413882503069718) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 7674638249566820237332) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 918829992099020846) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 1035940071326974006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 1022431475763118118) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473779) (lf 8191093047033168429088) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1106053) (lf 95666571755566) (lf 1153030367398641702) (lf 1106053)) (node (lf 131403519221903) (lf 963864884029063212) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191327264458147414166) (lf 8855473095452583051340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 1022439175968505948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7674638256168252850316) (lf 918836587491065914) (lf 1044949469739221054) (lf 7674638256168252850316)) (node (lf 68723570860085) (lf 1080959575597154350) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943757470) (lf 1022413881831981068) (lf 139652943757470) (lf 139652943757470)) (node (lf 3195163) (lf 7674584203072756809742) (lf 3195163) (lf 3195163))) (node (node (lf 12684845205) (lf 119855827943514) (lf 12684845205) (lf 12684845205)) (node (lf 7047159881) (lf 102261292744756) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1022425977399590938) (lf 1941675) (lf 1941675)) (node (lf 3408215) (lf 8191345242015231868948) (lf 3408215) (lf 3408215))) (node (node (lf 56628540203047) (lf 138549069316148) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465229) (lf 1035947767908483126) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 1022438073504071728) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3408255) (lf 8191201133424225517600) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857371734106) (lf 8560289137286418513952) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 112160789872716) (lf 3959775243) (lf 3959775243)) (node (lf 1794259) (lf 9298077849736501100602) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 114355853721662) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 1144009971790233646) (lf 8191246178216592326704) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 8855274919476792344620) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825607806998102042) (lf 1144040757645852750) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067249) (lf 6493974566855176880140) (lf 17249067249) (lf 17249067249))) (node (node (lf 1243022086067363844) (lf 112159246368844) (lf 1153040265150922822) (lf 1243022086067363844)) (node (lf 1450145) (lf 918829986730311726) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 936826794463068174) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 7305793436785970806798) (lf 3457325) (lf 3457325))) (node (node (lf 990895282853150860) (lf 139647037456484) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14698504387) (lf 1135024762163740724) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 1022439171941974048) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 8191246163922941165590) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106501) (lf 783720902222528556) (lf 1153024869706203172) (lf 106501)) (node (lf 33538124849165) (lf 1135024764445753430) (lf 33538124849165) (lf 33538124849165)) (node (lf 120960776290500) (lf 9371927876426256826426) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023639) (lf 140754334285892) (lf 2023639) (lf 2023639))) (node (node (lf 96217938927759) (lf 9060515892) (lf 972880879511126076) (lf 96217938927759)) (node (lf 33538661834773) (lf 8043744281021662281772) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832853197) (lf 9372081014206750490710) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 7969840193544191967244) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 117656670355534) (lf 1153043565162250332) (lf 5972893719)) (node (lf 13758931139) (lf 9371909855430677545006) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 936830092997951508) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 8191029990041315360788) (lf 3359035) (lf 3359035))) (node (node (lf 999886538786652302) (lf 94568603631660) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724082885) (lf 918836583665713206) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1022435873675477028) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 1153018271965249562) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 1035922479140667399) (lf 7969786164642314584102) (lf 1630343)) (node (lf 26941189349391) (lf 783720896786710572) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 1144026463994495052) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 999913474740699216) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 119855693643830) (lf 1153040264479834172) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 9298194935630231552044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 9298240003512342544486) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 1153002877996924942) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 981902375437156438) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575462789254) (lf 5234933812) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 8191201126827155750932) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 95668115636270) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 119852807864374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 1044959919260631078) (lf 132507191877809) (lf 132507191877809)) (node (lf 3449251) (lf 1153012774809681952) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646725) (lf 837765197262700590) (lf 1153040263003439142) (lf 1646725)) (node (lf 1071953480082866342) (lf 1135001672419278892) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798001593970114710) (lf 9372081008709192351820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 1044959923018727518) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422724115) (lf 102263641718842) (lf 140751984590910) (lf 3422724115)) (node (lf 1548475) (lf 95662746550318) (lf 1548475) (lf 1548475)) (node (lf 6376071249) (lf 1022425976460066828) (lf 6376071249) (lf 6376071249)) (node (lf 3211553) (lf 7674593210272011567118) (lf 3211553) (lf 3211553))) (node (node (lf 14832607387) (lf 1135026961187028997) (lf 14832607387) (lf 14832607387)) (node (lf 15638012103) (lf 112155421147188) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1044959918455324698) (lf 1958059) (lf 1958059)) (node (lf 3211609) (lf 8191075027137100775446) (lf 3211609) (lf 3211609))) (node (node (lf 95668720124038) (lf 10603839542) (lf 95668720124038) (lf 95668720124038)) (node (lf 7583965261) (lf 126450683117622) (lf 7583965261) (lf 7583965261)) (node (lf 1007733) (lf 140752723509296) (lf 1007733) (lf 1007733)) (node (lf 3539327) (lf 972865486348337184) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 131951999451143) (lf 747687702258040868) (lf 1597573)) (node (lf 11611234443) (lf 1135019266887614540) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 1035930175722340410) (lf 14430134467) (lf 14430134467)) (node (lf 1126035161941164210) (lf 138003473989694) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9887797121270128132100) (lf 102263507337268) (lf 8191291214212866113584) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 7896125292435443646508) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066907) (lf 981902373222563926) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 1153009474932572172) (lf 2105597) (lf 2105597))) (node (node (lf 10256632912558071889926) (lf 112159112331340) (lf 1153049061244076102) (lf 10256632912558071889926)) (node (lf 140750106263712) (lf 963865983540903982) (lf 140750106263712) (lf 140750106263712)) (node (lf 107598678076771388835266596) (lf 1044959917650018318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 8117459183229922230286) (lf 3457327) (lf 3457327))) (node (node (lf 88521357582479) (lf 1144040758115811430) (lf 88521357582479) (lf 88521357582479)) (node (lf 51132458688581) (lf 1080983764853276724) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177901) (lf 140754333990944) (lf 16175177901) (lf 16175177901)) (node (lf 3539301) (lf 1153040261929697302) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155205) (lf 94561624227847) (lf 7674728330355460833316) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 1135026963469008986) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120960776175764) (lf 1144016568390025274) (lf 120960776175764) (lf 120960776175764)) (node (lf 2105591) (lf 1022439174492110918) (lf 2105591) (lf 2105591))) (node (node (lf 783705509597364358) (lf 138547391594548) (lf 7674728343549600366652) (lf 783705509597364358)) (node (lf 11363716799950764785700) (lf 9298122878036193493036) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16980353243) (lf 1144034160576069722) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 140746884104204) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8926298190) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 9371927869829187059758) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 1022439171136667668) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875))) (node (node (lf 1319071) (lf 981879287370694700) (lf 1319071) (lf 1319071)) (node (lf 130306155323589) (lf 1035930175722176566) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 140752723410980) (lf 16175194343) (lf 16175194343)) (node (lf 3375473) (lf 1153030366593335322) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335879) (lf 1135001673023848492) (lf 8191201136722760400934) (lf 335879)) (node (lf 25841409253391) (lf 783720899873718316) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 9298122895628379537484) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 140752723771472) (lf 2056379) (lf 2056379))) (node (node (lf 11879456911) (lf 126452897726518) (lf 1153049060572987452) (lf 11879456911)) (node (lf 103916399648923) (lf 9372080991117006307372) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612375) (lf 124805308178464) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326229) (lf 8191029986742780477454) (lf 3326229) (lf 3326229))) (node (node (lf 102815008776331) (lf 1035945570965700694) (lf 102815008776331) (lf 102815008776331)) (node (lf 5436416071) (lf 126450682740788) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1044959918186889238) (lf 909355) (lf 909355)) (node (lf 3359055) (lf 140747420975124) (lf 3359055) (lf 3359055))) (node (node (lf 88255274378863047984037892) (lf 1144009973467955246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43435743043599) (lf 138546787237942) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 1022420481317765168) (lf 132507057660081) (lf 132507057660081)) (node (lf 3391869) (lf 8117360113933724549152) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 963865986695086126) (lf 1153043561538371622) (lf 1006739467)) (node (lf 1071952929991475342) (lf 94563234922540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549287205854838808) (lf 1080981565829988430) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902529086) (lf 140754334580840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 102263507681338) (lf 140753058463806) (lf 10403094675)) (node (lf 1548461) (lf 1080959575597170734) (lf 1548461) (lf 1548461)) (node (lf 6241853473) (lf 1022439170599796748) (lf 6241853473) (lf 6241853473)) (node (lf 3178789) (lf 6936768483318561112078) (lf 3178789) (lf 3178789))) (node (node (lf 12684894349) (lf 1144034160575987717) (lf 12684894349) (lf 12684894349)) (node (lf 14564335817) (lf 1035940071326974004) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 1022408385615937568) (lf 2056363) (lf 2056363)) (node (lf 3359067) (lf 7674593214670058078230) (lf 3359067) (lf 3359067))) (node (node (lf 1035923583015338118) (lf 126454441230390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579089) (lf 1080990361923141686) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 1022424880169648188) (lf 974947) (lf 974947)) (node (lf 131950321729543) (lf 8191237162221244547104) (lf 131950321729543) (lf 131950321729543)))))))
set_option maxRecDepth 524288 in
private def p31772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc403d925b14e60294126526985e62a524b7c96f12da01ea933c4d909b631ea932c06d03be35ee38086b49a8b35146bd830f1bf535ee10182071bba468c6e04d45a4ca192c736855106220c3c6cf8dfb027a03546a284ff1ce935162b985ef0312351401c8e6d0c2e10ec02283bd06760c947238177009e0d846bd806d01ea1ae635c81130f7a1b6a3b6c6b70faa1db2932c573061e17aa931c57f0ae6464403d805104fd1c0e3ea8702a4c326544cb807aa4bf038403d525d89b6320292dc29f00f5496614992578b8609ea8aec14f22b9495632d86390b8a1a22929c657060e482a928c65d097219c28b0c65922c11dc63eb8770a27b105c89e522d8b5e0fc42b2922d07c5493e3ca8766a49b03b403d524b8e8a1cfa8dbc7350f4f1f1c3d347eb8cae0c1c8db467f8fd61cdc301c6530cfe180c16a5249a2ee1f72923c40f09961242922c7e10f1d490e17b815b243949060ad91648ebf1fb43af51bb8a1e46ea91fc2f7243948f631385b30cf948ee2bc8619095148e61a18524a3b31e4c8ec5237855e10dc19b8034a46b037c05e51f58b361a8433947b386fa01ea3c0c7810f6647d28f0c393082e12dc25451458cbe450c1739145055e0ac48f052338cbe19d2918c1430dea1bb63ec86eca45f1bec8d4d1a900d9450e32f8581044e08a48a1522d8f661f843b0522b881e114a914c59d0bd11dfe2d6877ea44f16b433e52258b8617ba911c7b70ac948862e182768d0f18ec34351df8cbe187415782b123be12aa356c6ad0fbd487e1f885d4a39319541c4859523911ac635887dd0cd1487632f822305c9486e11185828eff19543c9877f23b1485e2d29216a433087417d9217815209323bfc77f0cfa1ac42fa87dd0ccd48563f6877ea3b3195424a84930aba4762341c6530d05484e3c78508a423131433a520f8b721a0a906c5c10d19482e31586808f2719443f587ef0d621ab43ee878124151abe3578792a417125424985570bf6199a904c1050261481e2d6862b0cf947e62cb91f90cf9481620c841b0069480e32f868ea403197c17444758cbe05848ea446f88ea184423751ff8b76194c315830b0cfd47f6329866723f71c6c32986270b6619fa294c50f0a5147e638d866ca3ef144c28b81f8a2a3454433e51f5892218142b251f3876646cc3ac86050f631ac43d88564a3e319bc8f7c5650fba1fb43d847878d5e1e1a8f6c59723d712c48f342e18cbe0b828f4c5950966479e26d865323ca199c3ee86b10efe1fac8b751e589b60e2c2dc86530bea17ec33e84070921478e3f08780a3c30e648efc39700690e461ca83910069101e2038780a3bb0fcc2ea51dba37e1fc28ecc6010cf9475e28a85170069475620e84e10955474e31484dd0cf91d6e3e3875aa3a3174c8e7c7df0fc21f028e6d1490f7d00462d28010a3970e2432991c98fde1ab43c087eb0d621f7425986670bf612428e3c5ad238b194c33f51c3844609ea38dd1af0fd509a628785650f661ab438d87a30fde09a429483e10d09470638e91bf8fae1e928dec20f050609928a7d14f0ac946ee1a185288ee71e9c3e38772a37315943c287c70f6d46de15682d4a36b15642b185d504ae0fa233ec6530cf946ce24883b30efe1fb43ac51b18efe46be3f687dc8e3f1f1c38f412b818600a409551ad83ee171c0fd51ab80aa07dc2e39182a3531ef435c51a7864a0d4a8d2c045011e0eec05551a3808607240f251a18dae467e3ed86f6829310742524147829200340a3519d819e06ea081c1030202187a8cdc005000e050a8ccc3730809465e020807aa31b14b41bb918ca32b144c2978582a327015c19483508023197c10e8582800300440008330a31b01548c6519180aa01ea250c4a10b05463e3ed8722a31b07ec0198354a3170dcc204518980ae0ddc03d501ba036173c80551878a26196c31c861ea30b0c5c18d90908e031f6c380518180aa46028c1c055039207ea8c0c1fb003a01ea0fec05503f91d463ec8750a2ff196c319917d8b921a228bdc38100f545e63ae85650d5e1ee28bbc7ed0e6d45c632982ad0c560b748b4867ea2db45ac28244078d5a1fba200c40100f2101a8a0c3ef070e0eca859d14109553ad68598eb5074e42d28b2c65f22bb087417a82e4a2ab1434312859322b90b6666c916d05b21f7435887eb22e10b668b2917719ae33643298a4b175a188c16c82eb05de310432f814f22a945de8b291738606168c8afc65922bd459656a917319ae131456a917319ae0c048b251538cb215b48a951758cba0e4c254517399b2194c8b986b10fba1ce45d6517399b21fac8b68cd922e3194c64985b90cfa18ac5ff516f8ca616e41c5867d0c0212428b6c4d5192545ae8a4878ca2cb196434f86748e73188c2cb82f30cd10b66334858f19950b5e32991650d621f7416b87390d5a1fbc34086830bea155433442d785ae17f416c51698fde459e3f08738a2cb194c39b87eb05ae180c3405163854e0b528b0c4c50ce1457e2628678a2bb076c28f515b87de141216cc2d90ab219a28acc2f705c1455e329877f0f021ac435687dd0fde199c2aa867ca2ab08741725153860219e28a8c5650fde453e3f087b2a29b0ab416d514b855e07ea8a4c7ed0fd5451e35787f4a28b12a430e82e6a28712a48a0c423084a00d289fc32906b144f625c84a2a27713441c3834307c5) (ReplayFast.packedGroup 6 0x1f4e2cb81db054a188c31582bf0a1a194402080450e621d143f487d30cde182c256840d087940760218897118626544cf81db20394a7e419886310aa0c2c0f782f720b94096021803f252e236c44e886b107a163c0ed820f05e64a7c11c886b00de00740fb8043253a0964812529f8ca21c643a287e90e714a76021903ca03b07bc17b901ca537188494cc58f0cd3194433452918a264a4294bc29d043a092a94ac50d0f2e1c4c28e82390a7a0a042f5472f8e5e1c5e3e38716a5271bb40a1466b8ca219aa8b1c21522c54a462a6863517514a3e94581eb05020992946c1db206d4a2e2a685bf0bd546be20784d9092519fe33491af0cfd1d963e38764a4f7136433e46b18d621cda0fcd27b03f14a26159861ea4f706fc412479d8cae085418282d485330a7493d4269807e010c14c41f984d215344cd853d132214340fc85c30f96217c2c9829722fe26bc31385b3117e18940ed851d0f2e1e743f687c70f421cbc29381eb063e09dc1758223057e49c4485528784220bb43f55281857e368e3ce87c70e5d1f2e01f80430526086412541f984d21534037801d112207e494088bf04d215344cd85b70a7a01144c8850d0082010c31288e70c5e07bc1528da30a4e1e843d187ed0fc21e5c3e5851d0c161644206892b098610f2940c8bf1322076c42f927f853a010c01f927b85fe0942931c5770bdd09a613480431b7e09a402289911c6a408628c8e7c9ddb08046eb4e6da50201b2174c26b05d138de036928101410a6610e82989a0b1fb439b82d4975316fc29a426983c609a44d788b78c661ede2e0868884d309a44a647a592f21e0620b84bb087909a626a82690c9f170c14b85ea84d316e4448826911ce18ac14e864e84d32644037801d10be09a44cd86350b7e07dc29a426980de007429081f900ee007c1a985931122083c00c8075017e010c473826903b622fa134c6270b72194c18581ef1dda40841ef82688c9f00fc021825105d622fc1258653041a087448583090d0a0a9c3f7916705a915f63d287d70ec50a6617d824e83c70a6401f8043008a078c2a6853d116e2ea432e865b0c9e15fc2be85730cbe1edc1f685e5049638dc1ea84ad0f0239b468288629cdb163c32e8d05108e479c42647818a1a25e44d7890b1336217c4a682110c4e16cc2c984cf07161e043f087610f461fbc1f485270d0a02b413181eb04f2224271bc07508053726241846c9a0b00fc0218d049b831f1c3ce4d059bf637041198d048f6f0a64020803f008a078c2a688b70cba196c32786170afa15cc32f85ef07a21edc14e843d095a3724498892311de210c48d86270b66216426791f89b9300fc0228e611c6e0e9c68247b78a1a25e44d7890b133624ac31385b3053a0a5c2c8838910be224410883090aca1edc3e387f30d0a136c4a646c980921f6436480b08d6f1f5435b806c8edb1db40364d7b80da35ec0ee4d638f361f5c3f1429983c60a646b185731b9217ba370c7d90dc1391e3d387849ac7014402b864b1ac6391c736518f8fc21f2c3054e479cc2391c1ed8d229cdb185c02980570c1a11cc49c8e6d0896391a6b1c0531ac51b5e1ed844b12710a660f18ba9053249ec2f286d700f51ae635c806c9bbb498c37246d79cda37ec30b860d0afe15cc029805100aa015c6b18d231bba09e4723847304b6112c44046c18fb61b5a14cc8b703c60a6493d85e50a7a031407380eb01c249fa147c6c1231e0a3a942ca7905de2a6a93fc6210b1e14343278dfb1cda367c6828d23027a00dc03f804924fe199c3f287c70f3a147428d820704660d9c941c06d01364a0673f86b4a4ff13fc736527b8906197432d927aa4fb03cc090527b89ce49d673d865b24ea49de26584cd099e320a93ac65d0cb649ce9398ca709a23222939c4d309aa31e28cfc1bb1c4f467c36042998ae60a642f78ba91c4e49cc2bf857324ea497c13d52758cb6197c93a9277189649e61858b12a4ef0c1c1828b50a4eb196c32f89039786240c60452738cb6197c4d8890d060e23a2938c2a7055a2d8a399c7d70e6549b631287cd8fae1f3430547798faa1de2935c7d90d9149a63bc92638faa1be292ecde11992327426b8cb68533078c5d482989a8b189c2d9847308e2132419e868523b6149214ccd450532498a6a2c54d24ba197c92d81fd121a267444988e90612351292ec65b1362496a817c30518111dce31684510ee6149273fc7db0d8137866f084d924b9378665284dd190d37265d4925a9b4f03a403d49a1860e240e1848b0083c722dc5d486150c1a15cc2f585e901da078c481807b2322015c29a8da71339078e0f189038086011473f8dc10a3238da42cc2f105de20e20f1c0ed0c1a196c30a85730cbe01ec8c8802500ae14d4187829d03c6369c48189a11176237c42c81db05de0c1c8174da79cfe37742918e469a8b07bc6e441e3853a078a45bc8b7175318342b985510bd2264e1bf864c916f35144c9926d0cbe384414f88b6932735142bf85730cbe17bc2f5854d1326384445b80e7049a2ea49348b6e97530bbc93548b7916e01ec47f82ef116922de48082ef116d264e1f6865d0cb6193c2bf865f19aa32f461e89911326333403d85b301ce0ffc5d4824d191e31ac56881e9099e0e2c257859904220bb46d391f304663782937c0eb00f549b64c8899324b549ae45b8ba9116a)) (q (ReplayFast.packedGroup 6 0x12c09041258096049208fc04b023d045601c8114815f012405740b3809202ca058c049016107ce02681f283e301340f841178072045a19ac03d0669044e01c8112868f013c1a34349809e0d221a2c04f06891a0632986808f331f843cc46fd8fda1bf23cac7ed0f41005e3de80168e9b1ef43a6470f8f7a1c3a382c7bd0e091b163de86c48e4f1ef439346cf8f7a1b3a3aac7bd0ea91d2e3ea87aa8e8b1f543a5470d8faa1c32372c7d50dc91b663ea86d8838f1d140e347318e8a1cc238cc7450e311dd63ca87748ebb1e543ae47af8f8e488a3cdc7c70f891cb63eb872c8e9f1f5c3cd47438e861d3a3d6c7430f5d1df63a1877c8eaf1d0c3ab478b8f161eb23a0c78b0e811ca63c587288e231e2c38847078f161c1a353c7db0d4d1d263ed87488ddf1f6c37746a58fb21a92384c7d90e11182e3e8860a8f6b1f3c30546fd8f92182a2b2c7bb0ac91af63dc85648d771ed42b241c78dfa071a036c6bd00d91ad635d806c8d671ad403646a98d6601b200bc6a9002d1aae35580168d4f1a9c00b473f8e7e1d143fb8684a41f194c90742d58cae0b5216ec65705b90b6e32b82da8ccf1944333466f8ca219ba336c6510cd91a163298684892b195424a44978caa125a248c6550921124e32a84928a3b143428e451f8a1a147a94ac057253948d60289294916f196c45b47b78cb61eda90cc05124692ea62898ba88cb3169490c41e38cb2078a8aec65f22b9496610c9258a41b196c90651f58cb247d2343c65b0d0d46b602a91aca423196490851a780ae469a904c0532411474e2dc91d2a3ab19748ea41498cba05228bec65b22f907de02a81f683f701540fd41ff80aa07fa1aac05706a90d6602b835886a7015c1a9435180ae0d421abc05706ad44fe02b913e8d17196c34546898cb61a22346c65b0d191a3e32d868e894f197425344a58cba1292255c65d0955128e32e84a289531974254513d8cba44f233ac6590ce90cb628a832c817f014405f40c380a2030a29dc5130a7504b6029812c8263014c098412f80a604ba060c051018102ee02880ba817b014405e40ab807e02aa094c053025114e628985388a6f144c29b45358a2614d2299c5130a6507a602181e883cb010c0f241e78086079a19dc04506750b8e32f82e285cb197c17242e78cbe0b9a39cc6510e7119e632c86788cef196433b46738cb219ca338c6590ce14a7e028929ea4ff194493f51598ca245628f0c65d23c10a6602182988f97167c3e5523b8cba48ea8fbc05523ed4abe34c917ea55b08d41188ea68d4b1a9400b52ab8176024c954c0950b054a9e84085cf20e50cae1aa85150656187a952c61f021e4a8220fc41f084200d2951cff3219e140c86b52a18af615e404b91d6a28f065c0c8808d01551d9e8a38766a53f038494a529d86520d4a94cc60f0c994a5604a80bca4ff195432b8c34a48b28ac26e8a36a3f7164c0ed8238a303133c51f51598caa194c664499f933e453602b846ea297145c2bd81e5049540961c383ef07d13aa678a825b20cd34162dd85b31691267e31b846f08e20cac1a948c7882a10ea3e9c4d5099e321a39bc4170c3d0a6601281e483f3121c326406f83c601bc0fc82990c9e15343e990250e6d1ac632886b08e6f078c03782990c9e15343e9917f03f2452c2cb873711fe22d446d8987132a0844311830722b11cde03a864f0a9a01dc8c0806f052e170c3e9853d22fe09dc1068581118e267c39b889d060e3aa239bc6210a1a165c32881db054e341428e9295060e1e6c3f688dd0fae1cdc3e486270fc60b6c305866f027e123420684ad0952235a4cfc6210a1a165c32888eb1186267c152862f03b6147494a879b0fda1f5c39b87c90fc64534305866f027e123420684ad09522602463c6210a1a165c44f88c703b60a94940851ca38345243cb4ea98b2e19443108ea90422341446188b922b316cc33f4d058422076c1538d0525293aa60218ea9113d452e0f1806f0532193c2a687d322fe1f2c0fc883910aa21044318623107a0c1c8fd9299109d1f4e14b85c3044609dc8a591588a4f143c2db862f0a4d0a660f181f90fa6409445b829910d222d444f88c30b1e1884831c2151e910a660f188b703f21f4c81286230532165c831888711fe26541078f4986123d22831c1f903c61f4c8128299116e076c8e0906310e6225c183929ca0c7418c92251c183c607e43e99025053221ac0f188b7248a4704463524580863aa60ed903c85330a6493f884e8533188c45b87d3007e01bc00e80430b1e0a640fb92911d5220cc439889711120a7412583070b66083433f4ea98fa63aa4831c3050616244214cc03f0086418c14c47dfa48a1f7a831c8b70fa63aa483191c1861223aa14cc2991065149e0f78526a0c700fc02182991081409601f804305d6407442c889f05e6210280ec29d04a13d262dd867f8ca219fa754c7d3007e010c14c86230ca220cc420884f22c6163c35847d380de00740fb9291008600fc94b88b7204a1f4c7a482f310d2230c45c830b03de407c11b8ea89e930104021883310c620e442a830b03de407c15d8f488fa701bc00e81f7007e010c022929f203a18ac3e98869116a22e42dd820f061614340f79063203e3aa428c82330a4e414e8e082648fa701bc00e81f7007e010c3e98887130e0c2c0f7901f20ba3aa4119830f20a5) (ReplayFast.packedGroup 6 0x17428efc4ab0732477aa04c41d08d949ee314927aa80f0e1c1f1447588ea05842c09200a80b0e2c1f154038d3e48e2a00d24b0fee4712391c0d10516026c73f8722a7ff47142af82d4a7fb18f429953fb8f5e1ed29fcc37d06754fde1a191d309ba1fcc3b283e2a7eb12c491187870fce19b23b9c3430ee54fce2d6858b07ee17429f8c21105a94fbe0e481f6a7db0e4c1cb833a8fb316b426787d90cf94fae31182ef0cd147368e6867ca7d3056c8f053e787ee12d428253e5a39a1742970d2e10a754f8e32193e1825a4f7e08481070c3d1b4e3ab86d2a7bb08840fa93db8b8e09da9ecd3d10d514f5e22f8130a7ab03cc08a53318ace15d41e843d7a662154a1e7c3d70ada0f3a36fc35d0642044c36f8330a7a7148c0f953d18dc2047a9e7c52b06a507660678037009603cc35c406b81ba1eca034c7490d8201ac0348113022e00540ec8332a79b1d5c37553cb809e012c7cb486d8b8a1a3a3a1c89910ea0c1c43647098a0644ca2a0c04d007607142a081f30e121bfc354854303bd1b1e19887430d8d4f26076840aa78f0f1420553c581ce1022009c11f002607c29e1c6df02254f0620b84bb277f05442525313897a4c4a9dec37706ad4ade1c992b6a777184421c52658ace15d41e946df8e861b7a2a0c03b0a8214fc93246c9810e1b228e8c58923a14ee61dc83c70b054ede09d80f30896048a9dac4290c3d4ece1de8402a7631e9c3da53af81b64e1a9d6c22b03cd042e085861ea75703cc08953a9839a07929d3c115001a026a9d2d35b02254e8e07a8112a7431b8c9cfc6c102254e76079939b82261b5437087c8a7331c1c36e539380fe4e4a9cbce7f0d954d8e08a936302414e4e05893930d954e5607d814502421b9437853939cfe02729c8c145271f1bb435f538d8116036c05e4603a29245dc301538ba38a4e268b482d4a3a3474433347b3808a1eca9c3c08b01554e1620e8470a707133c5965381a1a6431c27d8feaa6ff358c28d537d81f6047a9bdc08701614de601c803d00763d0a9bbc36b1cb51ad635a878b0a954dd67ef90a30a06427220fc41f08e146be1b891aea6e707140ee53718486079a9b7c4c308714db6022803f07a14dae315932aa6d345ac28453678e3619b29b2c0dd01814d8e36086e2a6c31cb41605329854a4ca29afc2f726bb0b8c17286130aee1a229adc6c50db54d661119200a6af46a43bd847ea6ab18042ae8490a67f088c99f92c8a6a71fd43f393518d061a042aa85f50ccd4d3e61083ef18294d360ed86250a394d2e2b182dca6930bbc3e7530d85ea4c329a3c21904f54d1606780a0a687076c15f53418b1e165c567533f82ee480299ec40709294cae333871b0d0115862b08490a5af188c2cb932aa5a7120c96b92d2a6771a6499cc6330d154cde0458034a66b172434753338b2e199a998c6350a754cbe148831ea65b0a943119328a2af188c8ab91d8a36f18bc0f78527236e0b1a995c2f30cdd4ca6287862f0f994b5e03b92d6a36716f48d9532784520b92992c53d0a694c8e311866aa64302a42d282190522093298fc6fd0fb94c7606b922fa45e06ea98dc58104994c660f7905ca27b44f48a9c4b922a54c5e19b8436a59f4b3c347531587de449a8a2c15b22894c4e1c99300a623056c985530f84220a9c16d530d843a0b82985c393097a12a23b6c76d07f94c263f786ad0ccd4c1e2c786210ccd4c162638678a607089c1149204a603169405483d2a5ff455c24885570aba199c38d867ca5fb452424892fb8aba19f297cc53d0c994bde29e833d0a654bd620b8436a5e71c6c33452f18b8e14ca977c1cd03cd4bb60ad82f722894bae070827a8b4f169c2c152e9864a0d42973c4b525660fbc923d2470fcd4b9620a8436816b089405a827aa5c7402c80183db1dd54b860e881f6a5bf478c24852dd86621d0c03652dba022400c2258f78a5af18dc2428079082a07e48c4837d25ad0ad615a851c8c171e1c30552d9812202ea96bc43b08e64b5607e8128a5a718dc4cf8129084200c41a952d1891213a2967c57705c94b3613d827d044207ea965c4510ee21e0a964c22305c14b1e35a872905194b167c9844b21ed4b0e3a48330a5830c0490852bf812202f295ec3010ce94aee14a807aa57312bc1c487baa56f12dc95ac417094548b6257922c8d1b172434652b3896a4ac62ca8666a55718ec8be47d187de1f4291bc595096648dc94ed1b10ccd4a5e07080c0a4fb1d943c252478d5e141291cc5a1098e19c291bc40f096648b61c48490a4470e2c248520b853601ea8fcc105025147ce1c48494884311bc23684210251472e2c7866ea37b085416e47638ec61dc422851b581be03028d9c20f0f5d46be19283549a8b194c6a25171856248da8b7c65523e538de01b8e36a2c70e1c916513b8b7a46d2859c6552365407632891f88fdb014495547738a1e1dca3f0c65d21651f6e31692388fb316248e547d789b645ba3eac30722e11f462da913a8e6f197439b42e98cbe0ba23e7c65722c51f26025927c8f8f167c80e47c58b3e4a5a3dec653235d1eee32a92468f7316c48de412b80a604aa3d5c65324151e861bf84028a37143428d45258a1e14920efc03b03bd078601d81e083bb00ec0ee4331807a0cc2199c03d0665027e01b809e813700dc04d409d806e0272050c0370141048e02581228243))) (q (q (ReplayFast.packedGroup 6 0xcae02b832aa2c7162c8b150b3871242caa00c62b280111ae1b0846aa9db0334a76477b899e1dea0ecc13503b14fde2dc93f6aa930ab4aa554ef8b8a5522a0fc5ad283d49be029926ea9530334a7754a1819a52a2a41c13729414dce1009372a7a704e40895393818e4e4a288c20527a5071e28881c6a70f036c9c3514b8ad2452aa34c56929054f3e1bb93ce8fb716d43ed53418b124d02990c2ff26411f2609987c888cb0124232530581b651a2436c63910d916862d09304a52b0dcc94a41e38ad6078a8d5c1c92355469e1b891a6a8030c1ca0087eaaa97084418382d4aa9318e4a175309a612507aaa3d2f3283d55161818676aa87492c3f4866aaa830c048fa45598aaa15649c5553f829e4872235c1370642112c199846b08fd54f6230812caa770dcc1ab553983564a5aa48c1f7005e04b2954c0df017e52449545537844a09cc954553581c254ce0d492beaa63167c2f6552f9c4e4672a96c25b291d54ae1e28402aa530e6c20155278ace15dc12447278e4e1bea086c0e70219549607685e50541548e1e0833a8397072c0f24325864a0ceaa90c0e10805547e2ce8582aa3b16541c484b307591ede31d87b682a7055c0a991d68fdb09ac06f87ecaa370e1c1d65519a39e1752a8bc5150a261864307846d2a2b0dcc1a95513947228b426b8a4084fb003408f427584fa15dc13a55118b62099aa87c7f70d05129e25384a9083a13baa86d1d7064a187c1578034aa171f946e0851ea2d7489c8b5850a82130424a5284a8aa130a5c92b55078b124faaa82c2150fa93ca6794912307b64452a81c78d2292474aa80c4e30d1553fe37686d4a74303cc9d054fd82664eaaa7dc69b0f6d04361e080aa8217043408554f9875253de03f80c7013953d60e281f08037008c00d94f386fe01eaa78c37500f553be04394a8a96704d4a5954ed87524e4aa75c1ab271953a60d1938ca9cf0da491754e58b9a1002a70c03129c1538e07080bc84a302040698e6d299d091e123856f04a1538622f8350a9bf00bc0f2539fa79a0d223bbc47f273e1ddaa6ec52d06ee0d4aa6dc37706a953661bb8350a8bf517c0dd54d7a9820452a6ac0dd0179534e1e08402a9a3172492a81fb04ed533e06983a701395336040809ca9970d7c1a254c9897651be20b84a8a74304cc9d0946ea98f4f7c09854c581e6530e08994c18d8252fe37b81ba916f1a5c45b54bd86ea0d42a5dc417094920b6418882d00f552e60e682b2a96f0064010807aa95f069ca5753a79cfe4e9aa5ac3ab013952ce025922ea86b0dfca1a4327864e0cea96ec04f06424b72a58c139274552be22e9208a95b098c05754ab8df206eaa54c3db01611ae601c86b8a94f00e409d836b0d714e1e1e3938684df4e540a280630de61b1404e426b84d609bc2c154a5834e4822a51c2cf061952862258120811f039c1dc808f0155527e1bb852d2529527622e81308213118c0848130a93708040e281e0a9331054241843aa92f04cc9ce54958812100ca49c59d07a95246049826b017d4ba61b892e8a91f021c057548d8a3a1e643d1548b99f2140c67d54898122475a6b9cd730a0635c2a41c57b2905521e029810523ae0534094548581923462a41d453049d52062e78d8ca8ff04ec6c854718bce1002a37c0f3023d3bb6a378e3306ca396a6ded4711dda36f29b9c2bb26e534ee09e81391a7551f606d808b017551ee021803f049d51e606794778102026aa3ac4c1067551ce70285031c0d51c610482051b4151be1b683691c5535ee0e28d7aa8db033c06b8cf8a74f1b049d3546b9cb6140c7345469811602faa27c375289d39967328e4b09f23952732c50309f63992a33cd3b0a0634e2a32c5e50aa55136a2686f6a8c71ebc39e82daa8c3031c8d4545fa7a21bd2a2ec5191b0d516e09a8120a8b31d343735457809e012c6a954558c1e1864289851506a611ca731d4550a06140473154559ca213fc72554538a2e0792a28c4cb081e124a8a5c07501ce03b48a5544f8a26145422d8354a89b39fc04d544b9cd6397c2818d9c877b0ef41bc833aa87b0104a1e544986f2039c1e0840aa78f039c9e351a3a34609daa23c0e70805264e30783811325511609c820503b1510e3128519057d510671f8e650896356aa1fc2930bd550f607f808d23ad50ee1c085e527c703b42044d2382b2055401a477b89a6309a232c04b08ca3b823aac5670ade09ea298c47f0eaa1dea232cd231a42013c0268f211dfa119429685310c9a117c9f1543983a20aca232c04d1dfa013c7908d231a4207ec01781d108ca04b2a1bc45f025950d6075840288d71d343bd446588ca11ac30f54338392079a828c26320a12bae311862115d550c6157822705c150be0fb853a962f0fdc1f98b16a85b1694127540f8c66503aa15c0eb01da0c7aa14c0e501da0f42a13c63f0c3d509606e92d8a84713544e841b780a601440db478b8d36483236ec5490f161b728efc61d23bd1f862c0822704521f82a10c40f092d507e31591c4a83b0e4c251541b88760f2421c54198d9e1bcaa0bc629081e450aa0ac4970f0e1fd48e95413a5e619f2a08c40f2821450e25892fe8be7496c2f8c5f30ace17c23edc50f0fb5126630e8499093e450c9005411896246c633391b12445503e34c86888dfb0a9431886fc8a8308242a0540d89be1a3aa05c7e50f36) (ReplayFast.packedGroup 6 0x599e158920085fb0bf42d0460b8caa4ae4207860a802f005c3798142abe74b5c17981db2be61f8aadbc7872b6d557620784d72445358eaae8d63260d59963c88504acc70cbc088843cacc303cc35c565f87121eba90dc65f243554b6065952ca82f133ca0b520d8d364832affc6292bfd14a63138528aaef1624abb534d8b264d32035c05100d54f6602693d8aa1b015ca86565d85da4a02b2dc389095e0eca940c593269a076c94055eb8b3a17aaaa2c1390d711e7615695eb0f394cbe17f932ea41b138c90645a38b465512ad0c6392b4159661768ade87f303541fc56578b5e32728bcc38722f159561f7951aaca71e6cb2756518f1e1412924d2490f39593e2d783f30ba159362d585d0ac97021c9ca55a78c76569a3cec2ad0f394d8e0799362ac93085416a521f8b16487ab23cd630ccd54c61499530a697459c8f1934aa87f167c2e1943eac8b139c0d756438c0a48b2b20c3f70b161752b1fc5ad0ba158f62c58aa6ac7716e48ef563987e631caa03c3ef280d2a8625884b515411c9e39381baac6f13546275635897652eab19c4cf09624caa355c03b0d56526ab14c04d00960b2a9a5d34b092d56462ca95908b2314342c89628ac6304fc8f0562f8f5e123c3e6562d837e0642b15c57507a958a632b85bb042a1ebab13c657042216343d7562588f210dab11c3f307ee3142b10c3f716ed587e26a920eac3b035491755b1ac1e136cad8561b897656fab0cc4710c7a469ab0bc4cf245958562209394a2b713548ad561389aa0fcc28256118b361a84327560f8b72136c34255ff8b72137434255fd855a0c1c2ac86692bfa57fab06c56d0aea17aab05c63d0b8e14d29d8c50f2762149aa82c13f0b765412b04c33d07c5581e0a680b9036558160a581270361580e051814d03255806051839507a509ee2bf827aabff156497955fd8fba157c8bb87eaabf70854afb53fd8b8e4ff2253c393097a129aafcc107026157d617f95f4abef0b54924866eaa8f16b4aa355f5853a02a490b87c704360792af9c72d057d4db62ce936cab5b12f4ad6520385ca15dc90155f18b12199a985c15b2615196614e8658a63f143498f9306abdf014c02881aca6c34d843f1531986164c62af6c211280157ae0f7873b0e660b1aaf4c2ed2801579e1808676abcb0e1c97bc5d125ee0f8a2b0c7e30fba1f3490a8560abc74ac438d91d2abc30bcc97955df8702100a984c5ad261155c632b821123bf0e1cab8447582c213848ef8474a4f712b4adf47bd8f7a101e203927aabbb368c1615225852e48929c5c3090b7608549c54493880e124aaedc58104f519de2cd86a10ced57668bb8796abaf16f41c387b0abab170c32e859d0849563e1c5958eaba713a434555d185fe573e14e831eab9b0a5c13a55cb85ee4b226eecddd024957262bb824ca83b12f4a0e55c78fba45248bb93feab7b167c1265259853a167c92c82192b7955fe287957eaacb0bdcab245298b6614a27a4c2f10422165c7a455c583ca091aaadc4bd2ab5550e1779542ab870a9c98f93eaab83161c3d755bba682199a0e6c1cd0c3d5036add940cab7f05440a455bb82a256eaaafc2192abd56f69c6824cab7715d4add46938b361a4c338414989c20522addc41d09be12aaa06c63b281956e62dd92f2ab6f1f9c95855b58b764712110d23b044212a2ad9c37b08d956c62039222ab5f0ffc8c85543aa861f3a90dc5c3243555562e19554ab5b02a40c955ab8cb6172490d55a98c76137c34555a789ca1a2a985c14f09d10f2e27181610795480e31d84e5240510961c984bd261648ec110c423084a08842c1536d80ee011401f8075292a4db2ad2c5012135295e52b8a80a85f0d3ca1755a38372063a52bc9b72b3e295aad0c5c50a6545e68bc951aab3f18ec2e484e50d1d56760dc818c875b1d6c1d6559b82220b023f4c50f0b6a0e2c3d747318e621fa2accc5790c3d565e35286be8ed71d243b55595807e01040c755938c6a14caac8c3870f5d563e2de87aeab1b015402b853a8e1f160412541f183e21c3c373558b8dde050aac4c38907651ee60f787b887f30fe406785d50aba0ecaac3c03d006e0ed2ac2c0f502291c1e2878706a51300c40199288844308941108034ab070fc4a8d5581883a187aabfc5b50f614c963a086e88e0f18b43e642658e3e1e6c13285d303d64c92355c7070d5555f62b68581049d55ee021803f048d55e61ce85d4aaef162c2c38c6aaaeb18f45d4557381ca02aaab8c5990f5d487e2d7921e879748042bb85810d1e184425543bb87760f2c2c1556f8b62174aab6c6350a69451e0cb80e5228d0d3e02b834f006955ae2ba84aaaad314fc66d47958f2a1efaab3c05300a206d2ab2c14f05c51f863f091df24014b7e93d840f09b24b7c3f755638b3e17ba39ac215055a07bc16382650e3e1cd2ab0c0fd0261557e2e182930b3e17ac124853d03aa55762c786210a39556e1c980a90b4a0f52aacc59f043a0922829c1ef20a6552aa31c65728c5555e10791faa51f4a3c94855558432167c2c1555383ca50b2a46c5870a7e5234aa5555185e6083c141873923f6553e38c87e8a5e74bcc8e2554da7d649249a4554b8a7e149a9f8c2a705da4fc26a2c50f1a8945c630e9170a2df0e248b753098b124c22aa3c5892a8d1dde09d8776a5bb0d7496e53f5899a4fd2970c61325c1)) (q (ReplayFast.packedGroup 6 0x30e448488fd11ee10241f984cd0d2244aa3d1c477121a500c23b890d04be23c43d184af227a23f23d1c8f108ee243412f8479120223f426792290f4623da914d15b11ed2406478825f00e201cc25c88f70806135498a447784be015c029890111fa48a420e863708ed48a648088fd1872245412f847911f24adc47884b511ee540c8ad4c3984be01c402b80732b1a1e2c298890911ee10241f98c3911f213441a19110987318ec20e96c69203240426688f6920323dc258825f08f21e8c28283f312121e2c48a91e70b1e24023d1c38b00ae014c3c7878d23c6452491187bb0fae103447c89150c7611da3ccc4cd07de1a4e25883df2ca1097e12f88f687bf478c356922d0bf64b621ebc38727ed097e038807304be10241eb890d0d3a0f5c486807300e2097c91c840287af0f5c038807304be1024480805525220f7c29843d79202163c31084c9090623e4a0888fd09c6203a12fc90107ae243412f8055252214c41ef86970c42132423c92e711e248a42ce853d0d261e8c3ed848311f11a4e2c786210f321ab428d9307065e12b425883cd072623f21efc621099211e448a923d25ce1fbc47886ad260e12b4258848311fa30e4277425f92020f5c486858f0ca21434264805700aa014448485af07e61a4c48a87730a6218d429c853b0a7a19142e3964f1e4e444c83988770f820f7c12f914e8ee7163c91e853f2ca61fca349c90907e62404039958d0a62154c29f869922590f5e480807307ae2454ac685310d221a4c484855307e614fc89646938d22563429884c90b361a4c2e085e90a7a16d423c8483097223e447e840f0ee50f5e34f867b00ae01540398483247223e427388f124a20fbc1c385670b360f5c29b93f70a615b3629f8530ab1b171431c958cad971534ac954e1a57230cc6218c368e631cc4161543786ea5384a1b56c989a6133c65156c780a6015c23b556b9292251401a51d582a247521e5c1610796184c30e956aad8b04dc9ca54f180ae53c2723c38b0f76391c8dd56c38caa4fd4302958ea65f06fc99756c185e2084418496bf8b7619fab5ed2150c0a488aa9fc2f72a7d4b6625992b087d70e2caae927d07d502ee05d92d9264d5aee1b98354ab330a9c31195f6a37718b48dd44ab8cba566425556a18c4e1a123cec62f0f394af68b495fe897f12fc95e55c18506487a8f7c50d2b811ac6286858f23de4a6a1dac7dd0cd90b6e35882da875f0ed42ab83aeab1316542599588a7135a843ee467f8cfe5aec2fe9388ad7747142fa867e8d2b1a5496056b98b1219a29ffc62b27fd5ade2fe82daa9b314ec29a832929b15ad62c4954cad670abc1139200a37716d48dd56b18ac24b5ab57c14f26bd56062649412a5ff103c26c862925fd1cfe04680348e071974ac046098c121804184873f23790776294857d07d50026103828b0e4a1c0c35b800903b948a62e09228aad755ac34756ad82b64d7ab55c0e723155aa62c083ccad4f425428c902cad4b054427756a394260c244ee56a1a29247fab4fc23f01a208e2b4ed69d0a120354067823cad3b0364069823ca5fb485497e569b8e361a0ab4cc17507995a5e1848682ad2b0854ac756938c561a12b48c4db241d5a3e3fb920ead1b14fc8e8568b8a1a0bc4b1387e525355a262d68682ad0f14fcb2654d781ea04e4a6b5685837e0632b41c62b2bf94a4e94986d48d0f0e2c343567f93ba0a0c4e256738b5e16c4595562586ea0d52b09c3372ab556f6b128504a7cb16b49f29226a6a70bfc14e9216a53b0a74ade5153886e05f421d4c458b2a12bc30085f5253a48b2620c69f258130c625791c926a61a043c386012c2d30a624184e8983f4d6ca7e4163820a02440b14bbf87b63e72507c3c1087d14c62988a0e8d0f16e496f4531983e2efc3438531185213441f7915318624ae425787850f0e48543cd87f50f1a474c2828c4508f218cc348864d0a7a584c620858b2c9d584e2988c29177e454c61892b90d0e1e1c3fa91d3188a1a448b051538d0e584c20b815122a612a2b09c4b90d0d310e2698c138c52489a5dfcc1328061a1e6218bbf0d0d30e620b815122e92efe25a84b1182630c434dc15123c11a1e62186870fba30e2343c69b0d0e311234dc69b18852c3e1f985890a0a1f7c333469b8c6619442988c29255e1a6499d94fb0d122c3ca8084c9188216a46188c1f07e61624258840f071655748d887850f0e17e43b2879b22761af2343d1490a6230a48e98c1e8a63307c34d8c432cea311434384412ce630c45df84c509aa18ac33e87ef23c60e2cb3f9223082214c4af38c408a631fd435787f30eca13541f9961307c614241b08349027a14c2b3fc4af2cfd59ce24184150c6e138425c846d234e10da34dcc1f2d06304cb3a8c450d3630e43ee921522921f5c618941d883a1384a0e469b8d3612c4b394c39a60e30e2b41d6832cea3112b41cc1f23d2586c618568189624c1a8b0c59b22c159fea018c12acfb074c159567b8702154ab3cc13d041648bab3bc42f266159d6272933a88e310542418470ace317ec333469b895a12c40a48c308d0f1a1c62085ad0b623114acf8b0e8d0f16a4b388b0f0b763114272869b0d0d59ce0a88c30ace3567c62285b9183d59be319868e9af708046bd40138dca1c34009566d80fe02bab35c12f025218dc9ef566986f6011402880df00f5) (ReplayFast.packedGroup 6 0x5c540914e2981ba54ca091c0391b960134b948d5102665c94b8086b302464edc71541239b965ca46a881332e4a00e402697010d6603cc714812319ea03440678e329c531b8c1bf83731c5a520c71453b781b2035c719cde506570c5c6c341239b965ca46a886e30c1e186c30a8513024638b4a2a832b1c525cbc9db41239b965ca46a897250dc65c043d481110c1e186430d86150a26192c719812308820cac7148523087a15242e693c6824703cc09981232e5f0b1470957018a2614541ad97010c9638cc1b183531c515c061ad860f0c3618542898e2d06c25154b804eed9dda38aab96c0c72cd93bb61b58eed0c9638b2b95c5cf0c8e38cab94ce351b965ca46f28203009a00e43238e332e2e5cb435980d52e555cb609c972b8636361ab94c3191c695c9ea298dacae4b0814b90d7211c655c8e02682050d655c863238e34ae2f0d6cb8b83632df238a2b79c16501fa5bcab8fc17f1bfd5b962bc85692dca4ebab88d26b2cd9178e2f18552ae1f04e408a5703ae1208ac04d5701865638a2b79c05325415bb6289851704a6098c0ff8dcaadd318943118ad08e4f0354393828a9a1f032406a8d0eadaf0104b7956cd80825b6a3b9c4d50ee5596606a81baa53315c42bd928580a2015413f514b84661c8a712c0410a2e145404880ff006937f604087229be703246ebcd5f015d35de064948f1abf49ac688c6f5037533669428c4b2cb22ed248acd4d1abe148c6a9464fae2a38943278dd7060a33646e3464f922a186c32783130af60b842898c3f0a6214fc3518c4899b3389430d864f062615ec170857106325c5413b85131bae37cc6fe8dd71c4a07bc28985710c9e0c642bd971504ee186c18982e11aee24546888cd90d3e5c4417796e89a23193c2898571063215ecb8a82770c360c4c1708dd71c4a37cc6f1825b1a2207bc6bb856923ea336c1788ad9260a0932712c9150c9e144c5fe8c030a7e1a8c6034df3860a35da6ebc9150ae2193c18c857b2e2a09dc35197229aef14c40f78b14922b186c32783130af60b842b883192e2a09dc8a58dd71c1a37cc7118259162a2c0c44b82cf058a35dca438d5e8c9f452c73e8e252e2a452c2b8857b0ad2144cb66864f122a17ac66c8c0703de514c6d082492dad245632796cd1c4a15ec30d851305020b8448a8cd9180e312439ac62f0b6e0c1439a4915a532186c712857b05c20a042b48673229615c42f4829d053e01bc1bf925b24c226c443397011229193eb6697030c3638942bd82e1050215a433994532dda193c6698b4f18922ecc14882ef0e5e2b72327c5691c4a19cc94c914b0ae217a4327829f00de0dfc44d807aae075b342b48e250ce65c548a585710af6145c2f59725169e5c840f28bb31892092417796d71b495b36b7485691c4a19ccb88857b0c36144c170970305de5b3461f57039c1e38968a58e7d2e2a5c7c187914b2e065c8c6ec970f1c495c96b888cdcadef07bcb7b57238a262d2c5a7853f168d4a668a59298ae3f15c42bd971eae4315c42bd861b25925c7e1878276ae37365c69f8cff03b2356ab8cd71b1c714ddeb8c8d889cd339a41b7836d1c9539a69bb8e68ae3b0d8c1b08e68877b14541de571b9cb6148c6e757199afe148c6cd5713ae2639f2a85c58f0c42542c983571786d20dbc71657158a26145c0fd57139bb2148c72257118a2655a2b86ce7d1c6a14646df56efa8ba366ab6bccd32dae2eca0a9c57b0c36054ab76cb51176a312c14896eeacf7144cb76514bacf6452ab76c38128c959ee289851703f615c42bd82772dda0a5cb3d514b8c8e514cb7683812e1a452cb888e24a2972d1c44b914b1b7d5c4628983810aa61794323970f84b237dab86c5130c8e145c0fd8dd8addb514c323864b0af6186c2b4944b06220c5c33982e10492383cb768dbea2972bcc44d81db00f6452c533570b8e3208faaecd34d2bb24fc248ac8c50e5e24528afc4c51ce215a48af8e5b0c32140427e8d9b1cd205ecb73843d28eb0deca3a57098a2e079ab83ccf5075238aaa3ac5790ad21454a3a83d306755c166c082311b055c0e2b88569061e0c4c2f556eda50a5bb45da5285a50a5c0617982f116e9506ea0d833aadff33a46c082331af95bf612d8d7eadf738f42808e38adf3144c28a845f06a95bde6d085191b955bd62ca84b50cd9054e0a982e6a8bb51746be56f382f205949505473a8e6360ab78c4af199155a6ab48cd4addf5bb456f82ed1b495bb666a81db15bd5ba628996e8a46f132c91b56eb896212d463356dd8a2e1454b6e549d83565272b74cbab0a7e2ebab23d6470a35325e2d585af192d0afe15382ef057d5b9e2b4817f030219e2952c07700e6183c30c861b0c2a05f40b592a4adcb06041e656e39b7e37dc1198d02adc3144cb6fc0790aa55b76691923aadb705bc08c818525415b662e78df68483145c12081e6a903366ca408d80adaf076c56e472f854e189410881db23f61cbc15f56d58c325b4e1bd8438a7a700349e95489820a5222b68c56f0aee17aab67c1390375594e7af8f5304ba3b5aa81c37f24bd4c562c491e68a5348f48ed8528a4a340548988503225148a628084ff224944f69b0866e9e63120c3264c398fa215f43ed49018aa201ea478d1271e5a0f6c88c47a39e4e0f848894691a25644741ed8f3088ef097c038807308ee24343d189150f16)))) (q (q (q (ReplayFast.packedGroup 6 0xde4709833b19d20e6c9c940f78dae048c12f8d95067a34c4289851701ee03e464540f782460cf412f86d71b2a10d469484c5085e34c46cd8d9119be033402485130a2e03dc64a80f983f64dda07bc13b00720d7c31093072a161f8c10494a700da005407c80f70eae0d1c38394ca9a6314541be8d2b89860cea36bc25f0dae048a693c2f10cdd1b5e2bc80ad07da033402480450af6186c28b85150dae2aac217816b030605f404b82e7190a0cec262807306fa00d407894691a47144c28b81e71a46349c6db94a703f636f2693cc511c0e383410494a69a47338c6988d2b046e29b455982ef151d321605684c315551b5e2bc857b0c36059c0c096e702fe05e41738e091a7a313c980851703ce31446dc425f8af20cf405683ed024615ec30d8517095a097c36b8aab02ce5b9c0bf817905ce35ac6938c4f2602079c6b38c51857629b65b48b8b05e229b2627c6190a2a5b4c19d4aab8af215a428a83d3067601ccb6a870182325b5a36bcd650dae1c023b4c5cd0aa51c0625683ed0af215a428a83d306760dec27e8d908daf12b4022856902e619e436b89510e02052c51546d787da145c28a8d9d0dae348c25887688daf144c02a86d7128619149bb4769927a1c040a58a2484bf12b42bc83ed008a18642b485170a2a04fc04384a90ed212d42588c4f127a580401a80f104be52823b4c4fd095a18642bc813f09520fb42b485170ed2321464391730cf22aac5c381e703b635f46db817f28e91da627e84ad0c3215e409f83ed06be033402285690a26145c28a84af0ed20ff462883d32c024c048af8c8f192a2544559853f006a046421c93a7272e2e2c9dbc2a70c4a59729d3cd9d0c8a366a8afc5690ce25b9c629c6491b21314628985150676314c6288c5506fa14fc8af53978af6186c0bf96e705ce308a3b4c7691cd749aca544e358a26469a716ce7d2db2397a364c6c90ed1384e28a83792a4537fe184864e9b9739541ed8e3e9b5b18842c796469b0f397c73c84f71cd53546a208d51088e11246a94d519c76113c6ab4cf580a6041438046d79b1a3644029805719ea352436b8d889a670f741f08e389a274e5c04d425fa8320512091c1231a6601046d6825f1c6a33d468980fd1aa205c40c392a1035604a26a8ce351ad9344e71a8d8699eb183c30c805300ae11ca39fcaa1154d097e0918d3304be55846a88d130082372cb6e923b02de05b46ff8cf50e7e51a44014dcb9b5a097c2744d879aa2344c6b6c619086d344e0918d3302e205f46b693a71b0d097e0918d3304be21be07e812c84bf3544437825f1ad921be0918d33008203fc712814d23ae344c70980552532372cb7682c510dd097e6d681231a66010430c857b0c3604fc716817902f6068c6ff82e71c260b3c08c915304be4a8299bc051266d38be09a80fb28bd34463708d109c5b361c9d38e2f09fe38b471ac6491c694e9e09a81231a6606240c38dff19ea033c39f919f28f13bb607e91d69c6703f4a4e4e318c1e186427684e71bcb06ac2394dad9c62379471781231a6615a46d68e330cf136b62bc85691bca4e9c1ea8cf51c6238bc7768d6d0916186425181231a66145c9db81e71b5a13d46c3817b1bfe08dc5508ac8a76f37940918d331c5e4e9c71894691c6705ec71953a79c62379471781231a6605e47194eed824634cc6f28e2f1c620594719c4f51b0d37960918d33086238c40918d331c5a13e46f24e2580a23892715c5130a2a5aea6f2c17d1b0d1cfe11582372e1236b2380c5170a2a00fc39f432b84da47da0b4c08101a2026a091c1231bca05a46c381392cb21be4b9081231bca082c0b48d8701aa04e47768039276e1ada0b4c169022218640b5843c824705a409186c10a2e0cac67a803f011a4dc40b98dad1bfe0aec0b38d870272045407880f323ae014c6a8432b86561c0409194531b5a0c5c6c38139274e08dcb72432b819e0caa380d4531b5a0aecb7241698e02361c0918e7f1ada05a467a8e2b062e3792715c0d11c6651da0b4cd6d02d238aa9dbd7172e013bb602697151b9505a60b4971f01ea048c360811505765c9a0b4c169007e04ec0998e2d1aa20dfc9374e2b9b0e1c066b681230d8252c20b4c1230e0200e47158eed2e2a372c9db81691bca4f1c6c381391c26080c0268259258e5cac71a53c782d2379409187012e2a372c9db8e7f022218649e38cf52e07060421e53c7813238cca3b80a11ada5c1c0b58e2e9c67145c115823303ce36b20b4c1230e025c546e593b71cfe38cc68993c719ea01fcb818d87013608acb8481691b595c0e7198d13278e33d403f81230e025c546e593b7009a3bb47158e7f007204e4b818dad29ee080435b86cd07de02c29e3c30f0a2e4dc46d697151b96048c38086c11bfe0aec9b9822b278e02346b680f5022a04e419553c78af215a4ab983cd02ea06046b68d8701ea5c3a719c1230d820144a298dad1c66361c09c93c7007e022c8eb80f12e4a37fcb94c2bb02295c962bc8569048a062c1e693aea78f5c546e581230e02514c6d68cf5278e5b961878dfe9c67048c38097151b9636b47198cf502d305a46ff93c7846e4dca0b4ccf502461c04b8a8dcb276e39fc0b481831ada38bcb8394cc9c6705fcb728e331bfd4ede715851701b2033406980d71bca344c67a8d8702fe4dc4b728dff1b5a38ce11593728247) (ReplayFast.packedGroup 6 0x464407692ea8bc3514c67540af80a63bb2050c06b024602847098e62814302bc28a812306fa0cec03585790ad20f4c2f280a11bda13fc6f740a1815e048c1be85690a2a0cec2bc83d30c3210e408c80450bc2048c02280af06fa145419d94530ad215e41e987070dae01ac2f288ad0736144ca2a870d235e178c6db82332a5e0282383c513040e080c2a995af1b41178e2f1823309fe36e22f1d4571c6e0d842f146d7909601aa057c123008a186436b8e13087204642f080ae8bc713fc71e45e180a6521c094812d254206aca8b40af82461b5c1bc86190872145419d8e13008a15ec28b8707015a02bc0f382992db6554a057c06b0a26048c1bc9455235e1ca438694571c26212c0918e130bc601ac064851506f20cec1cd807f29ee1b0c35f86b724d6178412980ae8e0f1b5c035870702460de4022805124bd22b606a80cf19dd212e67d84ff19f91ca6b8e8e3b06de390a386c13d026a355a383cd1b09fe347236bce6300d51b26027804d1b99178e01d803719d517868fb8dbc8167035ca42406b81660c6c035425f896229c207bc5e1081102ce03580b3024603dc68540f98a26178a07bc64701f203dc2f3815386f2038420440f786f2384c1de94530c325bfc0a980f70871054e7098ce91b0203442bd856928a6092cb7f8d9b0a26469c6c48363009e14541bc833b07360ef46ca80e11afa082402285790c3210cc7128d911aca12a40408e37013a464409b86c31afe4ddc6a4870d038a07cc5628253091654e46cb40f981f210cc6c88d8d086a13f46ca40f99b3636341b68d2901f233a4069815304be04ecb348d9084bf514c6be832b1afe01346cd82090076011435986c104be4e8c6b2425f865635fc02885170a2a0244a4480351a9203c49ec82c51b09054e6c680f919d2034c6948d9b06da514c6be82090076014402285710af615a4a4085ed2dfe092c42e815329121b346a4415390ba33a46948d6528ee1b0c0c786b7085e51fa07ccd2901f204ec62940f99b1a03e406c83191b0103e66cd94531afa08246c6836d01f2014428a8517008a022c01a80f10d7234a207cc6190a2a013c0258d891a920dc4b7c941a80d702cc0358d9c81ef10cc28a833b073633a402280f70db61b1405080d12cd2360207bcd2900a253f46a49489031d01ae091806b01ee03ac1bd86c881ef10bc2198c4f008a15e42b483d301c6145c28a8d2100a2022c01a80bd0c32186c0cf819b021d01ae09180f700d6348207bc12301f234846c381a301ba030495f8513234e183c07b917d1c6103e6091837901d610241bc80450ae215a42f58d2100a2496a07bc4bb247502ce09180b301f2048c056815304be144c8d38d331b9602b430c85150dae10e4261816b030612ec0c0833b254a0684276870701ee031c0668cf88e0f183c2b8831d0d1103de28b85690af609340f38513234e07ec07b83db1ae2373c6f48e0519f2021c101823504b61c8a07bc04919ee38ec69a8dcd1b5e03dc700803706d604ec15d82371af51b5e28991a71a66372c2bc85690a2a0dec217833b07a6059c30c8579095206fc61441538246054c1de83790dad1c06183864e8daf03ac30c84390d9310242b885690c960c6c18b85ea82a7048c70980ad008a5bcc09184330a26469c70983bd02a635442bc86190946183c23980ad0a2e1c040bd895912ba51a40f288ad099a212c0ed8dba82a710cc28991a70c32183c239837901d60ef42bc840902ca12a4a7d84e681f3144c8d38d8907b60f846c68d970a2a0de419d839b1c2633a4a7b86c30db20ef430c80f91a5210e40c794fd295e352207cc7791c2601142198d9106c203e46a4844b026e11fa07cc119015a014ca4392a08167048c28980b301f2469c6c440f98246145407c83791c260cec1cd8e35272633da07cc1230a26469c09180f9015a15e428a837d067615ec30d85171a62097c9808aab1a6a079c0b3817f2dce36bc70082e718a103e6056825f01ee15ec30d85131c6a390c07c8181189e0e6c0b380a902fe5b9c6b78e0105ce1b240a98c950a620bc455746c9991e2ab41788c1c82a70db4066853f0d920ff207cc0ad1c6a34d407b80cd0092011428a8cf700fe321419d8c4f00e60dec71d813b02d6060c9508d6f02a603c426293a31a461b6c11586c5013503de28991a71c7102ce09180f7016603e212fc17902fa2aaa059c0b304be0cf42b880ad0af6144c70c97152e32373c13f826316491b4629f8b2284bf14541bc833b07364e4c1bc8e130092011468083630da233bc065820b04be49bc7098ce502ca338c366c1332cc1097e06583791c260114673926f19ca4dec36686d90dca097a368ce13068f0c7468140b386fa02cc06380cb0dae384c2f28cee84bf53f407d8ce32906322a059c619016601fc04386d7077a384c67381650c9610e2059c0ad0e0e0d1c28a837d06760e6c05986d10d961ca473f809d0dae384c677825f0b9a0a34b8a820319d9322e2198cfa8daf14541be833b19f20f242bc857b0c36145c98081672dce05fc0bc81e70dad1c1e28a837d067615e42bd861b0a2e17946988aab2602059cb73817f02f24dc436bc2e71c0a34e46288db2868f094c8fb83471b9e098c70c434786fa0d1c2f2c51328c90d1e1a3825323ee370c12e8dc6868f096c131825f0bca378a12fc37d0a26154a07cc5151b1a)) (q (ReplayFast.packedGroup 6 0x145c9b8805b018a186c2898001017e094c17480a101f201b40078da11ace36bc6d585230a6236fc16783151b4901b6078800d0af2186430d85131a8e043c6a58d4d1aa624540c381c50642144429884a900da1c2a07cc5130a2a5452007c00d0142146404580c5017e01ac90c8051007e475c195860f0c32186c28980af29d6049c25593351c56193c0078d3f1a5a048c69a400f8116183c06280bf266a193c30d86190956003428c8051007e475c078832b0a26003c15d80f91c1637147008123a4ce148c65c40f9801a1464028803f0116475c078806300ce031412280ab07364f0c19a800c801f018c03281150daa1b6c3768705293607846b48dd5001e499c0a240a180d659ec18c8e7c80db003401e8513038a146435381411971000604580c5000202fa00dc3210689000628b806b26e2022c028803f23ae03c430c861b0236043c0c3806d06560194129801b0dd200043888d691ace03e4a7a401b81e201ac195805100c60314a2d811f088238ac00d82c51c2a520ca818e1a803703c46e6948300363742000c06b04a6022c0c28051007e475c078832b0a2e4dc40338065001a1ba437187110dde1d2405080f91b8e37141678147028612bc00040f98a2e4dc401f8065018a0b146d581c52cf607cc03d8e2306e6148c70a40a18e821c4405094a31b5653d46e340a19b8a53d46d2406d80d60cac0318065018a36e46e981c5017e094c70e82c503e2047a035c0d501ae031430c861b1a1e22b46f48051011600fc8eb806b023601b46f78175030e043a036c8ad1a1e0144256803f0116475c006832f0c32046421e406b9a9e53ac6f884f909ea37b46f7837f2a550036091806b014200344568e1301f10036035806d027206ec37b8123001a01b403586c1296210bc2198c4f073609e4a7e84471c26178467a8d550a0235622f0c123001a10bc0358d710a0235d2223c123001a10bc0358cfd19ce339427a94af19fd09e673f86c127a6027207cc0a100d6035c06a8de880db048c28991a702460034217843300d634d40368123001a10cc07c8d4102460034219842f189e1b5c1bd80f71a8503e6091800d0866384c671806b085e028469780d5189e0e6c1bd80450bc603e469680e11a0e53dc12d97110d7d03e6091800d0866011407c8d0700a2540a07cc123001a10cc1bd8045232234b429180a11a5e15c42bd8513015a096c13c888b00f502860508123001a10bc2198c4f073601ac22380f919fa033c2f28e3d0bc22abc6ba45e59c6a048a2f0c06b0246003421780a101f233f4067837b0ad210cc627857907a617947388447027200e41cd83630bc23474a7b8e7f2e465c546e945e182460034217837b0ad210cc627857901420f4c2f280f91ce233f4223806b008a014419594891ba651146ac40f9824600341bd8569085e10cc627857901420f4c2f2806b0372011428984f50d7201448d3832b28a636f407c9535291239dc71f83632e3503e6091800d06f615a42178433189e15e405083d30bca1ae419594531b7a144c8d386c9088e03b407c806b0272048c006837b0ad210bc2198c4f0af202841e985e51cfa340c6bc8e45019e178235cc7070d721d5a60ec0cf155f52c445dd35b29991d5e091800d085e10cc05095a300d51c1e03584f50ad2048c006842f0866313c2bc80a107a603b41bd80f91cf11ae62238123001a0dec2b4842f0866313c2bc80a107a61794076806b008a513ca5786b919c2347c68a8d0906c6076410291911a191ae62238123001a0dec2b4842f0866313c2bc80a107a61794076839b00d6032435c94f70d861b6420494fd0bce358235cd4571a0233dc67283630d9a0814b8a8cec888f15a4091800d085e10cc627857901420f4c076837b1a8603e62f384088143048c006842f086601ac709806d014205cc0918e13001a10bc035844701f2140427d8d1d1aea39bca58944f0daa39acb7d40f980d6048c7098447016604e405081730a2e4dc4006842f06f639446d98d191ae213d40248e551cbe513c07c96fb1cb608242f0c3630e51111e0728123001a0dec022805100f50286072851726e2048c709800d06f60114050966900f6015c02a804700a601ac05981390246003421785132df6111c6d98e051aaa0aec9b188bb068622a2223c123001a10bc035850106be36e46ac8dd304021b321e4c35f23510ef61b191a88143048c00684331c2610bc035806d9a7a140469c400d8142048c698800c802b140c6d9400d801a5c54a298dbc801b111c09180a1077a39a403585131cca0f2467d800d235e119c21a8d5703b2519a006c3c90bc2111c67d812301420ef4734884b1c7601ac09180a1077a399472580d7086a34eca3386b300da07643948e7f0eae1ae46ab8d73001a0054a52809d08820fbca6543c980d6048c05083bd088e392c06b8e690a2a10d41e48d3b28ce0cec1b8884b0e5205d46b94447824602841de806b0372512c281844701aa0c646f4444780d6140c09180a1077a39a4383884b027a2abc01c806d0efa111c23f4aaf80d6048c05083bd086a519a555d30505224eba4aec0df2a65178601d80370bc1212eb8a86c8888f1104035813d02460ef471c804f088e112c72a8d55294a35c439484351a711c1e091870701411ca607a86b88e0f14541b88d2a8daf0ffcb7045e38ae215ec289851703fe) (ReplayFast.packedGroup 6 0x3e047c8826d1f0a094c02c8007000a016c02e806100be07748c18f7d03e208ac0f98f8b048e0a2c004872105761bb479b816d1ee60b3c0a141f385fe07c60268f8103ba460c7be80491dbe09b47c2814b03e208cc1188e8f1f164e1c0c5817f1f363e842808f7683e307740a5856710ae07c4b37886483e30134027852883bb01347c080491dbe09b47c2814b0ada4f2c6ae8d5b0a5a3e940ee95550b3a50cc9d78f7d1d1e08cc428851903c33e540efc371064907769e5804d1f0214b47d280491dbe14841368f8504a6052c2b78567000a017c6ae8d5b03ba173c7cd80e106e610149dc85a51d1e50cc8a58f7c83bb094c02d806100be0a34392874b0a91052e0248edf009a3e049e58d5d1ab6052c06f80e11f3607741388273016e160ca4f8fa50bda045440f41dd80923b7c0a580e11f36036c74780df1f0a01347c093cb03ee07f49f781cf0a5e14b47be824b1f4a17b4119811510b9052e0248edf009a3e049e58d5d0296077208ac1150b9e3e120eec0bf0056024c04a919503fd052e0248edf009a3e049e580471aba356c138826d04e654dc7c28f910b0602f41c2949f06523e940a581dd0bda0fb41b9929506a207d443681df100201ea0efd3cb03be233c3fd8307069e078447a41df8092011c02783e50b721d943f9867d0c561fe403d41dda7960ca41c280470ffe251c0ef81dd227e07d443688e3006a26a4183890703c30574158935883bb0124026804f069a567c4cc89a90b6a07720efc7ff008e01ea0a5d3cb0b9a173c8c58f9a822b0c647d3410f806e0124a3040f18856187a057c62f276101ae035910507b6440a035c3e107ba4402031c001001a0cbc30c806b00c635240c081790879018e035800100c605e40788d8d019a02ba078c00100d6018c0bc851701e24dc46be816d1aca03ec30d857b030a0b9c6c18569030e19e402d800d065e144cb3d96ef021e342c04380f91b120c8408a97151afe4ddc0e2853105de1aaa08ac1ad148d043e28b9371001a0cbc0bc967b2dde186c0b6857b030a0b9c6c18569030e19e4289832b01f24ddc2988ba505de3332078c06b00c600040bc8d81019602be6858119015d018e035800d065e186403181750879018e035800100c6003419786190c36145c08780af01e234a468580f3019a032c6c68d8126e259ecb8a8d7d2dde35fc091818b1b060aec08a93992935048e006832f0c3210f2078c61900d600341979702816700341978619087502be01f85170a2a4cda035c001001a0cbc30c806b01a202bc05991531b0102ce05980af00da38ac000800d065e144cb3d9715062e35246c88d9b26ee36242258ca928a65172036c60f0c3201b423940b380d6034406980011b1a37a418e8e5e815f01ac06980af1cbe034c0008d8d01a20c746f440af818a0034197857906fe02bca1a84c3292902be1bf806b01a200040628d810812179c6ce40a1801a0cbc6b6406d86e65152035c06b19ee015c672800119d2018c006832f0c32144c28a806d008205f40b28cfd19ce10dc08c944f06ea475c67f835500fa122cb0a406d80d633dc289851506b2338c672844101e6018c9cd406b80da0004674806b00c602841cd8ce519c603cc36f800c814300341978619286a10ea035c06b00db33e406c8cef00020d1c674406b800233a40be800d065e15e430c856907aa50d421b400180ce031400680cf019201ac000946d19c259ec1958d0119da03e467b83210a4601b467280b319ce03ec05080af06924f34a2d40af81f233dc006832f0af2112c67d837f08625252050c001019e01b4672806728da0324670806b065633b4b3d8d0101f233dc29180a1001a0c8402880c519c602bc22594f319f502ce00680f919ee0c84712953519c633fc22780afa73e1f22036c0cf000201aca36967b1a020324670832b19da03e467b852301420144a44806c8143003428980430142261a036c001019e01ac0648ce1065633b4a36967b1a0203e467b85230af6186c2898ce700da33c41738531059e33ca050c51919d501b60368041015e0004067806b019233841958ced28da59ec68080f919ee148c006824119d6146430785710af6186c2898cf3240214c452181ab01721a3c6ff8b4080db033c000806b019233841958ced28da59ec68080f919ee148c006860f0ae215ec30d85132b3a0904675851919e648042988a4303561a3c3808bf6800301ac06b80c5001a0cbc2bd861b0a2e00fc9b8800101665c946d9805101160cac7028dcf00da146472d80a1024635c417380f1015e34e470c82bb059e278c0d5864b1cc9048e28b93711b66003419785790ad250f469c937304565a6405540f181ae0004035800d0a2e4dc46d9806d0a32396c0598051007e022c8eb80c50c32186c087818700f60e0c73140a181ae0004006851700d64dc46d980b30656373c028803f0116475c078832f2e4a018c37f87050db6048c6aa80a11c31048e702803f024501b606b851700d64dc40008db301660cac6e78051007e022c8eb80f1001a0cbcb928e0500c615ec30d8e1905c201b437f87050db602846aa8123815e5ca469c40a180c60b149e8406d838a0194062949b03be08ac17982ed0156168461e40018192000403583191a41003e029807a800300040358051007e022c8eb814b24310006028803f0116475c035832b2cf6))) (q (q (ReplayFast.packedGroup 6 0xeacb85856487470bcc2ca87970f3e1d3c3d887190fc608fc1d192d684830904327826903ba17843748701110647a443d4701808200fc25d815b05ee0652374c64f04d21ba442787010fde1ab435c4701a3fe20f2374c6e9116a1ce43ee914923fe236a374c20f0b7609a42ca86530a1a1ba41798701229e1fbc8ff889c8e030e1c45346e9841e16ec134865325361ac43f283871b821ba41d09155114d1ba694d87dd229247fc3f2871704d2083c2ca823f03b622722f0c2690b2a1ba438088410bc223fa380c85920c5178628685bb0b2a194c10785e11e921f9444f8dc10e2e1ebc17981db22aa1bfe1d0823e8dd307744348833110e21cc39c81db057f1f8c39682be8daf077402080450c52526443f464f807e010c17f87c6863b18a4269941284d3077401f80430dfe1c4c13488791146210c32783090639193e48f858f03ba21e401f80432a9a0c763e288ee84d309a4423864f063a1c2a134c2690dae163c327871106121ba4380471183ba1c42374c03f00861f1236bc1dd007e010c44383090f8a23fa134c6ab0dd215542c788b503ba221c49f84d50d061fbc8b386d704d223fa374c6e9114e47ac32788b08dd300fc02186230e421ba43f786ad0cce19a425682eb2afa4db2390c045008218a43139499003e01dc1a8895f0e3716fcb6547138dfe01040228927117a216c2d2898b0b1e1c6c38986292932258a38dc1dd111a0c2c47047138c46077444685bb2a9a4bcc48282eb043a51ea388c87b23d6220a385d1eb10991c1e10a96be8cff0bc433f470191e647ac47d46ff8b2e077437f862b0e02223445e830b0b76188caf0470183ba00740fb866100864a44351806f0b3a21e4451891f12460c2c0ed81ef203d090631082408dff077402080450e02223437f94990b761f744b191490c52134c33e47018cc21a8c037859d11951ba60ee95b5238a16e443d46d786124d22366c6a300dd1aae2ce859f10851a7617d957a8bb70a9422344aba44e0d5638d95f086531fcc3cd963e848b16b42e942418c4622d20eec0750082011403b82452932236c0ee83e512b625bc255891f07120ca425792df0b5a16cc4c586e9130d07761228991065218ac1228241109e0d540ee88ff05d622d431195fc848309142ed87ef065209042dc893e84830ca431580450082526433d807500ee090433e45db8d5a1ce445a450b80961b32120c24112b5091634e832900820114a4c824511a618a4269850b087e10f423c840d082e235c2ed88e118861fbc8f1922d119612ac47386212285176e19488d309a618a42e185db2d96237491e87f10ee211441a188cc8bb7007c03b83508a1709142569307098a239a122c3290c56011402094990ca609142ed87ef0fea1abc3558c41008201143d28045008252644b291e306524ae449584c323c64ae4495840f008200fc022843f079e11e41f6850b104a06e4aca813f029e242c18382ad26951aae2868041008a188498384ad096210f42068417231e0a9445845db865201140209499048a1b5c2e383290c5601140209499003e01dc33e92270b72176c62086ab13461bfe39c88bc8dd31534b0846b98c424aca34ec3290d3a18ac022804129321f748a486d70d721ba42d6867d0f020782374c3290fba45244b191d312891b5e1948245065218ac33e923d0b722502364c6a30c991ae60228077003e0104a4c85c30d570d44b65469d808a0104a4c87dd22920ca446991d311991a4e42d929110a9193e01f8045072612f4a4945e58b5a1624a0945e18e7219a4178889e83e30e2425992de83c319ec0f081f08bb725143e588468bb3510c8aa452f8c02489a288c3f72815130626a85b928250f9620b8041008a0f92194c041008a1e0419444ab80ea00fc022807709810ca6957898111d60ca425589308983130491c83cf0d3a1022255d2af132a500c4d7862109620114020949912d218c4265840f0caa4c8443188c3054a5ac2194d2af13020114020949912d212bc95c87870fce230c194886325ae31044d744478a1a49b21f2c4b908790e0e20793f486b30104022878086ab0bd40ee43478b1219b21a2c3f70d250cd630e843c8657187421d432985fe0772192c409079d0c762c78597109d0ba603f80c71a2659b2145c50d0f621c4c8fd424589aa134c49b4241a4c2137449f41f192ae137449d41e183e213640f041f192d2136c49b41e189ae254a0eec2912af5052e2c491fc822b015402885810aea09fa02cc81309b6205a004c04d00924f2c7c08edf029600240f88e8f048201642ce943303ba3df47d281e11f0a08cc42e8851022a14647cd83bf1f29078606f82a080b34f2c0f082451f3601347c0824102960164a198f7d03e23a3c1d38845124208cc28c8f850bb63e92122c04d1f0209040a5805928663df40f88e8f27960dcc2ef85d9064a3e147d28f9504661464428405980923b7c9e580591f3603848cc4059848207c4747804d1f024f2ca1981dd1efa3e9408a898d1252146402c83251f2909060f88e8f029601347c093cb0b4a167c0ee8fa504820dcc02c8f9b022a24a2120c14b0b3e16940248edf27960c947ca82411f3603842024241a79601347c0814b0b3e07747d285a503e23a3c08a81f3874e24a20f8c00900924c1476f41dd86ee14b42a9405986e60dc47cd83a71f2900260248edf009a) (ReplayFast.packedGroup 6 0x1dc1cd8405103a0f9c12e82610b3a575c3ee92b28b3b09140208d371cba379c15d83151c050f9e0378c4113461654122954d22ba24121f2c06f1882268c12286230ca216f403a80770736101400c81dd017e00fc02180451b6240fc7778ea307564ac43f2959104c240e21cfc07500ee01bc1cd84050032077405f804307e20e7c6d88db51dde40e41d1c58b04ba098490f95d70f7d0e7e00c807503ba02fc020803f00860e7c7698f6b07460c6412343a3862a3d6c12e8f4e873f091415d803f00860bfc1238319219d09561f8858b00ea01dc037839b080a09140208043008a194431182550cd2199c1ac83ab207e0aec7b04359808200fc0218e8905763a8a180c03f008a3c641d58e8284ab0fc42c585bd070e01d403b806f073610140f0801903ba02fc00e87e50fba1d943cd85d50ba214f418083e71a2e0cf4aeb95a104aa07fc77b430187e2162c12e82571c2e575a0f0c24500de31040f081dd00ea01dc44b89af134e254c2d886510c46162420483f306b224c41c392b30fca1e6c2ea8301122208548f7926086b331040f089af0b12077444b85b1007e010c02283cf095a57c43f2879b0baa0a0414188630b4a0e8a1a2c2832aad0c9631195f086070a041a2430183c2077444b828105061a7443142b7860a5532122c1e111861a6403788bd03c2230c03a801f00ee091445592550812229c1a888b907e60d0c889424583c2230cad3880880df0c0415b8045008252640ee801d03ee4a443518c4100de167417582f706b20c0c12288e71322266c495896512f20a9431283248607077400e81f7252216742c2862307ca0c0c443887310d6222443c887f1106143415383248607310493f820f073e236c46e830311950e7e107839f11de246c18284b12b310e7e1078c4124fe17741cf85b70a62174c4b845dd91fe25b42e9c305096656621f2c1dd003a07dc2cf85cd107a1a4c3558849109a0a9428783258c5e182a180c1e106010ade0f082b7060322dc46142b798821a8c0378567007e010c3e381e1056e0c04a0789ae860307841798300860716dc1cf42b798821a8c0378567007e010c3e381e1056e0c06a078862856f3104351806f0ace078403a8077056e503c93042b780861782145c625268501ae0358f191e360f6478b42698b260a2a122c50d132107860f0869f24220c040f0c1e1117e0f9418181dd00ea00fc02183250542174c0f080750606077419282a1132218944d1858707ca091415b85bb007e010c473862b23fe17743f9890b1b821e6c17a82690a3e175475083a71255174e17586cc87cb078418189a307ca0ada122c1e10606268c15b824507cb0a0435e424583c222fc0f0830313460adc0ee801d07ca217c4c885870ba6083410a890b05ea51ec0fb88e70ace47fc3f987a70f36552c122899b0a7a55b22e9c1e10606268c4c885870dae010402285d30c9e1efc12285191ec60aec18790c08ba7078418189a307ca217c4c885870dae0adc2dd8041008601147a9957b2d4e0aec17a85d312161efc184860287cb07841f246d78606077403a803f00860c9414082a1062a1b36abe81e10606268c15b85bb007e01144c8864f0b0e1efc2ea83ed07ee24ac2d283d0864b078418189a3056e0c9435ec283068a217a192c1e10606268c15b85bb0c9e1efc19289908c9f078415b914923fe239a192c5870baa0fcc4a64303864a078445f82b70606083c2dd8653008200fc021804513221a8c286859303b601bc75390410b3a24ac1d083ab0d7a413ca4c84bb0f0e25943dd89788bc31a8c94643e583b62642192c325060600fc35083e50bc208cc1808eb88bc30c0c19286a107ca010c180903687cb00fc02192ac864b0f9417591f503c222fc0f083e505d60c0c176890b064a20921f2c1e12a820f944c845dd854e4e2a1f2c1e12a8222fc15b8303041e16ec32980430b26076c8fd828b0e2a1d3c8aa83e50d460c3c81643e5870a00fc0218045206e409c75085e70bba0e841e8892a86070c0c0f09541007e010c3e3885e86070784181885f0b3e1b32181c3030b360bac15b85bb10721a8417c88410612085415387cf27161cf4313871f251e215215bc1dd056e22340f0889123ea07740f0830111210ade0ee886903c2224444382b703b6193a15bc6d70b9a07840ee889100ea010401f8043008a01dc2f082eb0b4221e415b8e871e860e9c2058f44856f077417585a110f20f9444188870c4a14340208045056e5264305887e8bc307740f085e11121193e8b988328bc3077401f8043008a0c042d08ea1206221e41d584c520691596177824087471c3c1e8434585fe55ea192c041007e053cb424269807e010c10e82f528590906184870683c30904020804504d20c943ee914903c2310ca4c891883c3130c0f0432584d2078425682412be2188c26188a284d309042d681e1095a09a462181dd00820114a4c887f23fe234a134c3f70b1207743f987ef0f361ab42ea86b90cda0a04175957b110e0a0c42741e184d20104022843f08f20904a4c843d082e07841928c13068a255a192c7f50d5e4f9a134c041008a09a4a4c843d1232105c48d94170c46228a134c2410b9a01d401f804500ee0c92120c241117a188c13492b30fba45240ee888d23fe23821cfc2f30b2a14340ed83a322aa0e7c96b87e50e2e1bfc3d7439f873e)) (q (ReplayFast.packedGroup 6 0x70442748738b124d9c621485f806e00f442f486b8c464b6242dc03b007a163c42d440581ce1012434c037007a0e1c2c583f10761218e3ed91db23a51eb607282a08e571eb439547fb86161fea42fc3f7075d2176aee91548a3f00ec01e86250a3d216e310851e90b30c2caa3485781f6050a3b1c0d1040639b40b44705a6e60aec38286db0e41178e31683430b6a135c1c5840f0ec60f8a00cc0190bc5215600c950290a30064b6e484f80322402426c01929e11f8600c87e0909300648a245f3803217ca423c019285d11d600c847484430064110484580325752212c01908490d3e00c834e9087006493748418032543241ec01925d9126600c849890730064981441f8032107a419c019257520c600c92a0904b0064905481f8032369a40ec01922e10e4600c839090330064902480980324642401c019231100d600c80348ff707bc3fd48018c42472a3ffc14f24051fee8dd91db2bfd1fe62868625054a463a3e7d69b2d711f2e00c837f24991f16265941087f3162c1fc43c9809e0f222dbc5970b6d004e162801284f3033c13c42bd854e0af21f5c4d707d51ac632886b08f4b133c618479f8caa5a523cec6232be51c3e310870e84ab0fc412a472f85da1cba3c0c5971a4d1d5e2ba94d88c1316ec3044741860a1e72390c13327a9006e1ae801a8e330324a4747138b5a59ca349c4150d25002602580088337066ca124711853a0bd4aac470f8ca24c7a2b0c6550ac116ae2d590528e171944ac847078ca658ea380c62525011bfe31195428dd31954ac746df807a4b7236bc4cf22851af62c595828793035c1e446ab874e0c022eed389256101ae20a84830871016641880591026135435e881107de105c03586d70d56177236bc819102201c40108025096a0eac414917303ce02ac4018ea303b6202a035c0590d7a01cc013833b1026105c02b80510d5601aa366c4ef256d1af602c8417256e1aae34984ee8d3b03cc09986de8d27015c02984830bc318dc239405989da01642f0464f9f2e0f6c7cd40598c9e016440985dd102e12c4414464f80b2204c2ee8817095e500c408460389fa40222f0c4ed130a255426685dd095e12c449a94031361177602b805111e1174e95c927d0fa116de10882f12d6e19a2009c2590406004a2cec63f27bd15f650384b514250f4e094812f08d24f7a0a9c3d502a60f4a291c5b909aa103c1c595b108a213f41f143e7846a05a2060d29f018202f420484030126170ca8f43e589aa1334520439f803245ea199c32106ba0cca1acc1d1056648fc0fb430d823e4c941864353882a18dc6e443038a4a15f41f14301819e533215fc5af0f361d941f895e484ab0e1c2d783e2848b18dc79841e185224d1c13a91ab2a4d07760ed8625057d072e1b3833080f704dc0904077848e01d60e5824c80df006403d404582f605bc0d6400f8032003a021c019228e0c7a020c037019e52ca01fc5670aee093a00fcee704c63f4200ec0431e65006600f81dd0082006401f88788033011400e81dd04aa078492a81ff00860062022c25503c2495403780770aa5010e87f82632101010612a81e124aa011400f8041007f0784037803e8083248c29f891e8033006403a81dd017e3c4c00e81dd04aa078492a81ff003201d405f82450082010c77d8ef11daa096415d8f05061e3c3215ec6230579011603781e1003e249c01fc075007e011403b940f08124cc215ec2ef2bf5095634c81e0803f078434c801f00de25141fb801f04aa211c181807500ee01bc1cd8405048a01040218045057a0c0481f8f6105760c3c85f4301803e31044a6824500de01d403b839b080a0c043e086ad06b10c0600f81dd10f601bc4a285b1188225342ca85d4857b01bc03a807707361014850425583ba007c43d806f128a16c4620894d0b2a0914311865100ea01dc1cd8405007e0114115820f05e60a0c1508eaf2126379c1d583a123e1007e0ee806f04aa22341f885af188222442ca838700ea01dc1cd840503c2091400e80430602132400f83590fca1d943cd83e30ba20cf429e82bd2b4207fc44485232045007e03781e1048a0104021804500ee40fc7b082bb217e007c18992550aa5007e0f08045048a010c81f80411ec20aec85f9107003e0c4c92a401f83ba007400f804500ee07fc1a9888920d2148c880430183c221b418043598b2a188c334866707560d6215ec1dd05790c060ee806f04aa22341f885af188222442ca82450c4601d403b839b080a006405f8041007e007400f8043008a07fc1a9888900d60e7c18083e11d8e3da4824907107560f92180c1dd00de095444683f10b5e31044488595048a188c03a80770736101400c80bf0082010c7778ed306023bdc1f2c2bb0cde148ca05439f9882077444885950c46010401f80431d823d9482183ab057619bc3f2879b0ba20af628c888684ab09541f7807500de07741cf82a100ee0e6c2028019017e00fc15e828307ca08cc1f38e82857b1664107807500de07741cf82a10b7a0e1c03b839b080a09146208041008637ac7a790291bce0af415d914f23be1f043f285d50cd2268a12ac39f00de310442d825510bd0f9e01f8eaf04ba3aea1cfc3ef00de0e7c122807500ee0e6c202801903ba02fc02083e507ce3c9c76982bb06263c2a1f3c39f07ca01bc62089a30b2a0914311865100ea) (q (ReplayFast.packedGroup 6 0x2a7455287db153d21ae42d8a2d09a228e242dc4d509a6288a429d27724e500ce018803305651f8626a84cf14491f7e44288d90e8225ca3eccbb7054a2d9a3e6cbc5054a2dd234fc389095e1252331c5570bf6198c248466f87ee4da225cc88d0f0e585a17ec62305de5a0a17cc3090dfd0b5e1cb8399006905860b082d70d3e2b4216bc1610cde2b4c542885305f22b0c25d883d152a0c1c16b86a315462b3c25a83f7080243aa17cc1610cde2b4c542862b0962133c3518acf244e1fbc35687cd2b7505860b092c115a10b5e3378ad323c24adc09f84c90fb20b5a0b0ca850cde2b4c0b08a950fb21f34b41416185f22b440b082fd096a2b0c9f48aa282c30be4568866f15a62a14315885309722b0c0b087e123c213245398aa32dd24acc3ee91490cfa16e455644b985f22b443378ad3150a18ac25c813f14e60a94b7492ff157209143ef86812c661fc49a087330a9a225c56647df8cde2b4c18587de897319bc56984cf0c56455c53942f98cde2b4c542862b2a820be4a018673159e48cc551856f095a12e41728ac3027e133c1c4933d244d05860b089c08fbf48fc52f47d985de29ca337c6990cdd0bf625884af15a20bf455147cd8c4629ca337c66f255e297a337ca852676270427284e315722b0c556866f24aa2b32337c1ef1c8e174c258866e8f07030c01581f68edf138c9e0470f827e51ba36bc5090fbe19b2337c66f15451b2630f8437065e0032337d23915a1156e29f934c898b0ac40ae82e2885b432c7b482bb20910d562d887b0861b3a341d38f6a85734c1c5d541f1885a0d5418682b903e2103426184bb095a13146338bd51832132c5c282ad0c460bbc2b0866a898b10b41aa830d03e212ec2ad8623098a48dc61b44c5897607c4186842d0ab6188c2ca82b9098a456420684ad054e0bbc33787e30fba111c90a92b9197d156e2168355057207c420684ad16ca2dd4156870f175510b60f884c5176a0c3426281f1097633242618c7725721e0c1aa8c4b0572456420682a7088e33521efc58b07ee59321aac1f10c3a13141aa956514a90d5618681f10976187426195651482288495c87870fce21ac4f8430d83e210545f584bb03e2105465384c318c2131465b82b9095a2e6420a840d24ee0a94311856125b10ae60f884150986131425d82b918c2329c65b8c45057210540f884bb24ee329a15ec30505790ae631881f1098a30240f884c3097618c45fa8631099631145ea42a989962e620f8c415098612ec36482a903e218a45bc8889171d07c615486c9082a103425d84ad03e22e3c2698b9b0c424c1c15a87e30fba2e7c3b89149247a22f45ce42ab94e20bc45b641f1881a105436482a90dae188415581f117210aae2618b7c83e3103436484cf0dae188415481f10fb20f7c2d9876f174e22f45d242a98d9212ec2629159082a103426182a9055618a464f84cf188a316a155c6230dae0aac2698c6325661f8c3ee91490cfa156c3e682a517d90ad61aa8c428557188c36b8c9e85531b2431184150c3a103425d84ad260e1f748a482a918860aac36b870f054e0ad2155c6c9095a4c1c3ee91490552310c90a8415081a130c25d862b17c2585c5e442a98d9212b498387dd242a12ec2629159084e105420c842d0c22187420684c3055218ac313862905720aac2a68be48573328cb0b8c5c855719343518be6855312b498387dd22921f8c3b8858f0c461b5c38782a5054e0aac15482b509a64cac91e867d0b5216ec5f78533067a1154228813706190ad645a8c26855312b438782ab054e0aa498387e51b82216c3f1858f0c4614f46b18dad269a0ad415c88bf0316060c0bb88cb18660bec56348cb8a9a536c3238f671d1a3d0479e804f0642033ca3b80812b2d22fe3238f58856b0ad42234889899e3112364c4bb098a1054261840d22b237843648c5f0c52222445f8c6b0fde2e0c3fc8bd2913b0a9c22348898976131420a84c31bc21b2463284ad18be31cc2d692df07163152364c4bb098a103420a84ad0d92232c91687870fea222444e920718862fa244ec89d1809232e652897712f63314314858b07ee16b491387f30fea1e6c35785d52c7e142428288c381aa082c1b7813d245d1b2625d84c5081a10548ac86c90f0e585c65288bf0fde131425d8cbd082a3294314840d17e61fe45d046c9884e105430884c50fea1b2445fc62925f622fa364c7f5247a1b2465848bfa47a109c30884c5097622fc66186c98a9a1b2245fc6290cfa48f430e840d098a12b43dd87830ee21a8c4438d05267e14c49298c00917b1a8c44348b9826a06ea45ad565145d22c607d8135059e48c40dd48ad846651e2455c0cf1c5d229e00781fd069a5242009c0132955228e2c5879b2af21eba363d4cf074e1b1a44fc0fb02891a0e35196d08d03133c44686810d061e1c9aa489d86160c1c5a68a512a7e311a44bc62b0c6e120c20a82450a7a0b2408d8d448a4722343ba924f0686148a446c4cf0fea1a0426787f50d0616e431584cf0fea5a2444b888d17b9225e3fa87e7099e12c49a8489186e65482446c7f5099e1a0c44687f5099e16e43d58bde911b579c444c4c5095a133c3fa87e71112483c34086830bea15543338bde9113133c3fa87aa910f18d438d854d067a193423c8450910716ccb5046cbab161b2a43fc2832add21ee32a965e90f3) (ReplayFast.packedGroup 6 0x116193869903120b0431981890e7a18ccae9817b0c66196c34480450ae238cc67f404582f6121caf7890b00890b062e684010c661a64160873da8de15d434442c18e7a1a648948c41058214ea39ec2c115a512fe89490ad0b9e44e2160cc41064e10ac08c818505d612fc32d86330d321cf430f84e30d12159c2bb88890c661a6492a82a308661734200917d022211e4850935f29720d6432592a711ba318c66f862305821cb43f18c5a91bb0a0c12c890102c122268ae94b9049512fe32d8327085618cc34c873d097e187a39ec5710d1112fe19382a30d3205ec21886330e7a45f458b82eb24aa14049af82ff11c2323c8568cb90b9e0c1425f473d8d321734200864b150914ee6278a1f0962286a25fcb1711c2592439e87a70f3621fc444432785fe1a6429d84e9097e105c2e684870cb612ec4c0843d0b0215d4193488987ee222229dc5cd0802121c29d88dd00a201ba46ec6990c661a242b8865b037e33fa29dc6330d321a242b8925522fa196c06281bd03fa4f840d6930501be063c325842f150a23746528f53254e3dc4102853a99ff4f840d64a85a0363f9229dc5cf15090e5604680aa812f0e5404b41d18a7653bc0e89186879b15a42bc83cc99f715a42bc83d499e733cc7f84987a86213144c340498096012267bc25904ba3b9267ac02b03c9093e2b4857b049d33ce7ec85cf1fd133be2b6931a99db159cae4435786ea0d5a675c21128c5339e286850f199d325e2d68c9699cb12c42de4ce3970612c45bd4ce1895e2e8266fcaed15d22b942f18ae6999b0fcc5ef4cb987e60fdc5e344298852307c19d4a958a7e2a52654c9b905de2712653c039027248ba12bc03510320cb2116c22d04ae0ba2652d6cf234252c2547c2ef05e62a3a647c5890b1a58f2645c5892816316a642c4c307aa0f34053840898c72ca459a8b490bc62cf2394c1390e51316e31196b88093013c0244c53818a10222d3c3f32c410c9e197800d064e169a628d6ef2dfe0582627c4af096a28fa618c56f2d5130a60438a42983f14549444c1d86fe4f125f5cd1128b52f9609a8ddd03752f567ba8f3f1fd23f343828fd2978b467ca7b40918122538a5d2ca7329f9145e97781e70a2e187a0e6c1cd03c926361fb83f3122d233e27d850321491c2646787088dbf2634239430d841208148114117974a045c7b88f631e723d347b3830d026a081436f4ba59e823de47eb8ad51ff92ae606b8ab88d8f0d943634a9d9dd63a7c03f8a9c972301444854b659f6e3acc355909495f752dc0554ad5858a4e82568c8bf16052b3e567912d06c6444a567c36d06be447a566cacd15a22b3a569c3f707e6285a568c0d3019a3a02567ce99018e3ba2566c0cf01ae03247414ac380a2036c0374ab981923c9a557caaf2b4a428a557c50309fe4272086c37902192ab67a98f871d6625ec03f8f0695471404850491f923e1a1254ece9f1e8225ec7bc410d81ce043254ad29b0c424dfa1b8c05706e201ba542ce891e6a3d8401b804b026a539a539c1392981297e7488a5f1d89004e09a80128093012476c4a5f86c6142a521cd5f01610436a5b810c877b013c1de49af8892525a4d1c1050259266e2618400822f04e4a6081168c1b266c30689a3135e396428186491ccd26be27c84fb0c9239324d4c0f52985266e30689a31b1e19244cd42a991ea0aa2306c31b24ea0c6c30647e1837e4b52306c7e1135205f44d786170c1a5b1c0e0806e935f185c306895306e256ca4d4ce7509e639ea4d3c30706122bea3f0c1bf1cb2197432d83e58fc20f9451649a39cc2367c27d8e7a84a30d94128499b9b3213dc6c9499987b652a4369801a932b090cab9499180fe1b1a4c6c1a708d9262e13681f6930f4c9c01a4981a8de30a24bdcc1f013525e677787051e1525c678383db213125be34883dd07b23c821aac21506a90cde19b80348b7b165c1078651071616f44b787af0f0a1f9491185fb266525be30285f9236125b63e1964e8e0f13542dc859505e2084480e866d0bfe1c1c3f24391881e4b2caae4011872200424b4c0eb073d19fe108867e92cb45dc8a482ad060e4ffa358c38b0b5e1ac24b1c157264d257e25794f692b7165cb60495784220bc4a004953882a120421d494d8caa0fdc1c485d50f82478cb21914e90ab014442a49478c864ed24a2c61d086d2506073837929a503de1c080f6927f0e6c60e493b8ca2570a498c931152d24de9fb85cf10c524c65318a870e822b52495cae909c62722482c02b120924a60e881fa924f3e9c162907e92470a9c1568b64920343bc81c851921c123fe47f8a9314ba240454149219242133c2698ab692432b2c2658ac0923f18ac313862917c9246e27381b092332d541568b66922b0c141848bd4922330bc2658c369217037c0374907865e4fe40069288920b00a41594901842a5002057c2a5015d23fe2d685bb14c523ee29e824491eb133c2698b8e85530aa45d145d985da1762384c709225523ce318860a91df0a2c6d1915491d708dc28c816091cf01e415044718c6e11c2471d34f11c30fdc1f98c0a91bb3edc7e185cf1f91236e1198eb691af430c1678fbc91a7544c26984cf145d233e27d84f9224923362b785672509232e4f0830b139122fe18389de917b0c241828a04916b18ac16345d9854e57649f8873d0e76370439685d89113)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c33b84ef10d6128c2d08581253e495c20b84a30b42023c5568cd91972318cb518ffb09fe43d265cd0ab1da2067411a8ca8990b43cc87585031ff1318e25a8c6316ce0bcc5464c6385de0bc45354c538d46573a567c941087d180e5be82ef1821101e2d68407092d16863018ace8b3719e42cd85a10801227632b889c985305442544acd959a30a2556caad18a52fae7fd90f509fe43e2569cad324a12a965528bea98a743447f684f921b130a68688fed0a0643225eac6110c992b3e5678c2909f213ec8904acfa01a404c27b90068c072f543014aad959e2ab203cd2f528de469403c93ec959b2b3427f8501218d313e10d80349853449c281912e97d7405489884f9226d129627784a49683082c8d44ad3a452404427e900a8c072d04301900e954b2a945694bd589e213d42799004968313fc2809122967303246144b23a3ca505a56ac62128252b4e80c84ff22652b3e27884f51fd52b367f584fd1fd12ab67f784ff21a52a9627884f520212a762b685750bdd2a565a8902f18952a1663a83ef1935245658e89151831298600683ab074a33e252fd1552cc60b0a060c0e10181286e60784b51869275e2cb821105b527061bf9520936b00341b4835d1c85214625e8850932b492ca87498d947a133451446638cda198c335498989622602400c8010b1e1e7c3f24981a3ca19ac3ee921522921f5a4bcd2fd0f1925be2c7816092b730cc1838bf0928f133c25885049217311c1838c0492035c4c4c448e1a46a09aa16bc4bb05ad1dfe1fb83f318ad1a2e2c4877e8c7718ec34548bf8b1254641a348bb8b9a4f8a3d1c7a30616273244fcea904b2097477e434986420d741a4487f826a211e07d8bea908303eca2d47e993ee135450247cf8b5a1f3a3efc6550fd11f3649187cc8f470c1445f472f8b1a21fa1acc10106b11a462c4964e82c706940b143cb89c60f2a132c5b104c90c0e2da83028bc7188c89e45478c7a211a212c65d0849150e32f88408a833d1c1198e8a897f150487840038006516a24fc087113d11de06988ba8443576c110443d86da151a214c5670ade09da213d0171fc2173c8044327864e035c06a909e864f3f8406c9008861b035c0648f2485bf03540648f02856708c411a8e9483a752e415981d304910b5e16b946e85832df429f8b7e83b347342ea41cd8b0e16340b0419d93e226d44f789e312b62722021c043221d05ce1e2840081df25bc3d18690808b033406c8f0680870f84791401da676011400e816d008a00740b88043086618cc34c8326811b058429f8ad68087011400e816d0c961a64022801d0c6605bc32d84330856010c2e692550d1215c42e4861f08024ea40b2930b063e0a0423b912d2212433c82588eb1d91010e00e80450d3210ac319865b02de1a242b881cd007d00762e6804306fe4f1400e40498192033c742401d80860dfc34c85cd003a4954b6f8408803b007434c863318824abc024804500860dfca57865b0b9a4954ae9868903fa122424f849b0ae2100420493e3061a187ca15832f05460bac16f80e5011a0a0c49588ef13ad02364e089c5136626d44dc89b70b0e0ada00ec6990c6631049578049008a010ca9a837f07da52bc32d84790b9a0674271840127c64954344831f18a60234a9d81fd0ace15d417582a3190a0cbc00e80e50506337c4778b4116722c8c2f18b2e81cb42447c3905b15aa3d4a00ec161153a2ab42c3801d18c62a54530401d803a594c754825d050a150c52f81d91dc102362b889470c3e109c186404980861a642e6837f08120bfca1540438c96010c957890b0092011434c85cd0119010e0218633008a1a644bc80498c66011432d804309d2126c24f843d0d3207e42144043921618cc02286990b9a45f43448043009202360b98900809359dc9324043808a03bc0ba804501de0234319869924aa0d5c0d4917d121652bc0fc81fd02e60c7c0728043132a009c115833b26f226345ea8049159e0b04896411785fe065a077c0450352242c56686330d321a242b8925506ae45f4a57865b01de109c217861f2752053c0bb803f063e0a040fe8477219e412c7b582bb022d11de58b88e12c46169c10a872f19720fdc55283050b5503be34c863303f20114344856724aa06a48be84e3121619c40a7819705d60c3c25f80ef00de222423b84b10fbd242e31980450d3206740b3890b12f3574c344849b24c9242e34c8045033a18ccae9849b093e196c0fc843d08534c2c214490181521eb418f41cf839e07da0bfc9ef136a0bc44f14045808a47840bf84e884bf2404177825e920312c454948ddadfa342a0dec5a5049905fe02286990b9a121c261817f037a10244808433079e05e446e49018b9a0114261869902fe58b22a0c5cf21fd06f605381bd032505fe26184870c661504204817f086606141e7417f8986048c261917d0cb61a24932817f260a33fa2a0c4c30c66029c0de818f08660c9e344830d8ace58aa160c30d058204d491780c91da625e477b42c19f1e3dfc79a8edb1ef6098c09c80c90a81011616084bb0862011434c8487064e063427488ddabde0392193c2c109760c9a072c31f01ca01ba193c1bf09d10b0634c8633064e0b02444c92d095e25f239ec4af15910c9e31986990d1215c4022917d0cb606fc0c98191260a040c09681ac85831a24ae9857528dd) (ReplayFast.packedGroup 6 0x19344c9967b0aa600640008df70b9a18546ec8207009a0acc30d839f01fa038407c870d1a1a48bc46e42b3809a003401e805300ae1c34686922f1aca33a4159876291bb2374963461b873e03844184615801a00f47038d6b1a3e33c46d28ddf1b8a0d9c119804d0ec5005630a861b1a5602cca29800d2896191c693818928e6093c4d0946b11d600524d0c24f1342003200ac0151b6d34ae0598615030e186a000c0011b0203446744d299b7a003401e832f18a200049174d27a91633a2686cd0d0019348e30a81710c35347e6c1813d1c0d1c363868d1e9a431acc3a48332934335f46c18ce911d6366a481c903134249e268fcd91026e352268dc04d00963532103c20704063682205c07300e2102a68cd70d2dc605823b6c3db0ed9345e878850321ed206640c84388943197425048cb919627c268ac0eb2315344e86d90d709fa433a687c3c5288d34361ae83671c75342e241801c99c313a43db84ec930f276c525874114210eee09183ba82bf261c0af80348b4b33842d24d09840a0ef2683c039007a3d8a4a9c37912a5237646e8d8084cf16ec133489f913e424482d82631e0d1f1e3e38ece8adf15bc9314d058c56455a680c41508e5338612c8ce099bf4174841825b1e11318e9c08cdf18c5107e2378057083d1ade6f2846c8007012c37a86f90dc2000c35b404380860f641ee8f1e99ff13dc7ee4cf9840a082c82b4485890a01ba670c25d1de90b9e9d482e68a87120c20a86370dbe057c2a14cdf89f213dc7f445a5a0a23bfa03bc5a500ed0eee1dd843e997348f416c496da37e155c4b6466f89a619bc6214ca98422195cabf4c63a196140c7f7499586122654b244c538f0e1fd49034beb87de58e22b0c40f099615823b6c35f0ed92f962258504880f103c2034acf8c62176a557c59723652a8629e8a978b8e564a4d1c58d0506083c11e49a193422a520dac1b5134606ca50dc86f27c21846308843a900314344004a0f871646e4aae4945a1ae3e3422490dc857f162c15f430386860c0a4a0d5df287d186e307861a9277188c49d42938b860a4cab149118c920c7a46dd16917d51fb624388328ef709741319058897f12fc84846c9947e282c17789e88c37186c30c86c88177487405d47098e121dea3e3ce9f0a063b2210cc21923451c26384859a8ef71c24808473f800a001c0a246418102021c74243e7a53e177c2eb87ec851f08d414783e682ff0b7c0bf4097844a025a2f3c6410c3d166e80c84f720150f0624f941926f50e56103872685bf32a417682f3142501e6050807885b7087494e42a985224b2412fd3a9048d058e31182a705b501e63bd85a10b3601e207bccdf2066236c843407980f203dc437819081ff44c47d1844b223501e63bd8aa5063203dc0c9877b00f206c49c6407981ee064c3bd85a1155a01e40d788d30ada250407f8fc720263cb47d0808705be22c207fcaad03261cfc29d80a9128a0b8c0f485e7072a08c427f8fce81ef01e40b1877b01fe268c55280f702da2a5c18c8aad07362abc11a8853202644bc09e896e81ef16845528197014e0f0442980f7221a002489783670632244207fc2a9032e1dec5568aa502c61f1c03c8853143603fc11a83190e7d03fe42980ff027e283c66c825f15922afc559840f07165052507c1572862248601a8819262d1cfe85284ff1fc1179e12f89c4872b4294118904c85531dec0b185a102da283a0b1c7c700f21dec55685a1072a1cfc54b8163029e055c46994e3202644bc09e80cf0b422a947968aa100fe08d46eb8aaf04a6179c62941638ef61f1c2d083950e7e2a5c5568aa500f20aa40b188910ada248411a9471155f42ac85184f91fbd24864909013225e3e8488c80cf08962b04548830717c90aa63bd87c70b420e5439f8a97155a2a9403c8aa1046a0c6415490aa95432484809912f1e5a033c09e807f289a06ea54bced11d9613e474d473f8f8e1dec55680790e7a1cfc0a7853a94373a7427f8ecc8e7f318c39f82ed19c22e0a39fca1b095e305a39ecaa10e7a1cfa4b7d52f268924468559013226a3dbc7d080d5041603ccaa2477b80f2139a154d25d0ef60aa417789108f8f01e455787c700f225bc0cb80ff159e0cdc18c8a96990b184421b4beb861246f219bc5a519de485c1ea821f04360cda567c4010f8f01e43e38aaf89ce168254bc4e715491f1e54b8075853a167c03a87c6952f05b454b477b8ef6497417782a8952f2b3c0cb46cda33a389ca3c456d99722faa251caaf26ea128c7ed439387261002251c4fd1fb9127620b843886530ca4b4440798d9a064c0c880790b422b4c41e865d09460c6431f946f02064f842b68393093a06b430f81d3275d1d5e31a8756894701e425146cd80f21b32055ca9705e62dc2042c0ab190a13f427f8ff48107021404187ae80f301e41c9946f02a201e41c984ef2569337e66f8eb1046e40aa66fc23504623a9203cc0790801290e0648a42997332e427c84f11ff132e687984f51fed2b4656889cc872b039c1ca4c5391ce4f224b7d44902da10fa03cc83d00f121ae1119508865b0de41b9832c8d9b5a942d046778b2e25ba055cc8521d214047fb407980f2023e34d86cc80f301e4629829f011e51bc0c983990155023e0a8808f094713bc2d0408f8bce128a03ccc53011e01e40c944a389de2a92047c15118a6)) (q (ReplayFast.packedGroup 6 0x240684681991f6e04a408382e3025200bc84882cf0fc23d4c0f2902d0576278a0ccc19923f108661238ced04310e061c0880891d74e3478348e183720c7a46ec1751f6d22f60b28f5291134e94a7c48518752212e9c8809c9063122c04096c4900f13fc85647b1935e3e1a3b5cba51ea507260e4902c8ec72154783475f826a04e47c392d51ea5193e3278ede8eab0beca18821d05f602a4aa94737897620f2398c4c3104a0cda394c62b2c650b5e0ad82d68393460c0e491ad2b251c461678856823f03ec162811e8e1b09746f946ff8b8e469a339c0390076208c33988068d1f130c56942ab8d1e0aac17982ef15251a3e61a8ac905da2e82338c651155d08e62cb86712a9e08e22f4c0532299110e22684431f3d111688b84451f31156631b85e8891f123c8f7448d8b6a143c1c586570b2e08446758ca927f61f742468780879731041e58c0d0d1e1564630468f98be28641e58c0d16f22f2434792af16311a3e15b83050dfe16242588c5d241a31621e5ca1918be2de4311814f05ee55948ae82e5243a184c5e48a9f0aee2c642cb82f30e0e31841e5868f18b231342648ce48e0f0c2c31595b88ab32f246208c5f05fa2de21dac55912ca0ed2381c637082a148a33fc5890f8919e6153862305de4d84a8346738c460bbca8382a70e6119c62cb86688c8b16bc3d846178c2e10e22a1d1e102aa584c10f8c4e803f33dc00f43b7877e0edc2a1461f826e4e7230dd5610319186656888bd142918562e2940e894318b4181400180021282307c0011435179e00085e687cf00041f345ef8002509a2f6c001298d17ae00093e08023000400843d380020f4a2cec0010b39030600080c081e3000407845e980021c0a2d3c0012cd5160e000921a8af70004ad5457980024aa2135c00104d5042e000810a8ae300049dc456980021cda081c0010205150e00085828a47000430f45158b1258fa238c0010cbe59ac23845138b2e16545544419870e1af41f887590ebe0fa2203c5f52be110162e1953087ab077c239415fa862057a173c71105ea087417343cd8c4618845be439f9892479c61043918222178a1b2c5ad2d360d1a16dd1b50567000406f88e08553188c8e8415d82ba150a147c4d9080d058e177816284ff16ec4ca425189622c8a127c2f50551093620c931680270354009424b85ea0b6a110c4b32392489c2fa83890c0256dc24842078eaa08820c2c58b1299048e01b876281f3135c1c840b3896a1c1a050c5970cfd01b6316852280c7034414740198ed60cc2007c07100e61022006c4c308050006031807300e2003403680190ad2003c33c80190001005644484b1096a2472006c57900c6003419780b30ad20064038801501420f543d040b3803215a4338800180c60004006832f079a02840598165247603e444484b114c2247207cc06300ae081c00c8051001a38f468e8e5119fa0c844c840b38032048a050c019000205e4091406d8d461022031c0150002018c243881e80c7006400a864b0c920004091945302f2028200cc00f002a006418b8000803300040c0857b0ad20934324864b2e12092a00ac001001a0cbc30c9152801f0004007817b0245003e0c1800180da0054324864b28a600041bf80ed00321f2c426800d065e144cb8689008003005432480f9001e005400086490c96514c0c3824f0495003e091806d28a600543258001001a00f419785790ad202cca14884d109626d4128827f06fe0f1400c800f134236f40318185245d09fe00a806d001a0cbc2bc85692852192c324860f0ae217a4150917d25322144242885309ce39e2128c0b328a60004054824e816701b400a8487172202cc07687a0849700347078e7d1a0623ac6df40b3a8a6005432580010ad219242b8857b0bd25c5413f8e7d1cbe02cc2d3824a8167383c6a182bb1b7d01b600a864b016615a432485710bd601b4006832f079a307467d424b801a0cbc2898ba7175a2d84b7b8aee8167130c036c0150c9200542b88569049617aca29806d06fe1014050406d84a215ec2b4800100da092ca2982490ce60acc91d8e7301661cf4b828d7c8567514c0b680a084a301b41259453030e0282036c24b002a01b41bf85690ae217ac000857b080a0942036c06d024509461269709014101b600a848328a6144c1258e2d0ae215a42f784bb00da32346558ccb18d2174c65d424b8c960052000c30f0001081e006835d06ca38e20c2c139026a3492000c001001a0cbc12582510002092c0c28015040e0dfc006832f0af252544e080712d9909460c28cfa849700040914207802a19242b48571040e17b4000800d065e0f347168e7328a6048c0c28a6100da31a2103c001002a191407cce731b3a02ce2808e5e800306240bb8000814315ec2b4824b001a0cbc68c406d801a40846df4001802a192ca2986490a261454036837f0032120c6de9625109626d40c580010f96014c03180a11b3900066de800d065e15ec2b4800104963144050cd430e5235e2036c0150c96514c32485130a2a120cb12884b03165c546de800d007a367472f8d431af2340c09c8250802b02cc69180a1016600540c394530312093c103864706325c5407c870d00d903e607e80f880db01b468d8e2b1a1a34a207cc60f0c32014c43792d5106203e435b4207816600540c394530312003401e860f0a26) (ReplayFast.packedGroup 6 0x3b8409a80571e4211941ae80b11d0a012411b8e370d661c141d58e7f1dae3cbca3c81711dc502c60588ed702da01c403980e315f606e47718f152bde4594167880e81c7014c77180571e420c841ae8ee1026a015477e839b06621d1c370811f1e2902c602a8efd00a63b8402b8f2100e201cc382822b15f60e6c34e401386223bac02a8efd00a63b841878f15002600aa048c35d06c23c742198f2a80fb0a64779404585761c82015c0911fca01147c3802b215204dc09880b11ea603948578121027642b403e8fb702ce38a475980e31e0e2224850407d81223f940228f87005642a409b813101623d4c08986d50dda048422080e5215e04942748489028a127c03e86ca827702447f281811d6605ac7db8081008a3e1c01590a90242110407290af01623d4c0988137024a13a4244814529fe044a090c0b11ea602447f2802b2152011430f8f8681cb02c47a9802b215202447f280450f6102c60488fe5016242840bc8eb302ca3edc040817b211a05f4098802b215201147c380e300f61b8c37787112121038e0488fe501d601147c38441089642641b992e923265252058c0911fca05f4856802b09fa42a2015c64b01223f9401590ad03023acc0b58fb70102060c84680451f0e05f47a9813303824614388884d0de21b643729585023e0aec0e4905a805702447f28125016200ac8c280451f0e03ac1bf880920b60b14406806e816302441888fe4805742340488fe5008a3e1c098802b1d66038c0b381791f6e3d4c8c282cf0266044c07286d510121bb41bd8375028e425484c84af0d3900ae85084f3215e0ea4015845b01623c1c4b893928163428427990af08ae12b40488fe5024a037491a9365257e4aac25484ec805742841d480911fca13cc857812501624d94a6a84ef044a00aca6840b1824a3c1c9c9897109de027692a83568123024455190ad02423edc0b88f530122428409284fb215e126c19984e8812304847db8091013a05c47a981a91d66033cb6782790ded024609281211f6e02c40488f06816306a475981211f6e05dc85481250ebe01fc0588f87295e04149eb90af21320f8452140b183523acc03f8177215204847db809d02e23d4c25683ed019e37e46fa842f29fa525c4bd90950daa16641d0926b01625cb426891b32cc902760bb90a906fe06a475980cf02423edc092875f1bf642b427a90af295e03047c38f07027606a4759807f019e04943af8359233e02721acd0ad03523acc0bb90a907561daa0d4c125271a06a485688bd02423edc0b68f5302ee42a4a578f871e0e0324092875f298906a646e8121824a06a40bb90a90d8242b4551837f02ee42a41ac813f0d8210cc84a842b215a15c47838087024a13d455190af024255847c392d1093e1bcc27486c522ea52d4a238eb282431b0485684f5215e05dc8548359086642542b88f07010e04943af844108ba116c7c3909901f604849ca832106ba1b8c25792c28d8305dc854843106b115c61ac8177215210c43a68177215204946fd83c586fe03021accca51ea50cce0bb90a908821174a4b8f8682ef23840bb8189100d05de7a984ff215a05dc7db94b106663acc06781250ebe5302199c18b100d06a606780c911d63aca092c1bf1fca0d6478386c1215204940d48fb6824b0d6478383c5214206fc7f283331d66033c0928e7f0d8242a43f08f87026a03ec180839b11224264224cd1129050f1636090a9037e140c7f243338d8242a40df8fe50ae20d647838333275e036c36090a9037e3f9427f90ad260a25040b943338d8242a40df8fe50a0642841e28806835306a44b241258fc23e1c0df8fe50dc61d8c09287c9108211247a941258dc642443f08f87024a0b1482d87630d8242a40df8fe506b23c1c6fd844b21324c141388273066615c628190a0866715c444841258d8242a40df8fe50fc23e1c09a83591e0e264419981248ec706fc7f28eb3019e1bdc3f089928d8306fc7f2876321421f847c381350d821bdc06b81ba8d8306fc7f28763154642b436081870d8239fc1ac8f07037e3f943b190a109f642bc0d4843316c91b0636083591e0e06fc7f28763214213ec85781a9129a3eda3b1c3590ec51f861ac8f07037e3f940d590af0fc2215448047e186b23c1c0d58995215d1dae219909486b30d647db876b1f0e069c85781bf1fca0c7c0bb87e08ed706fc7f283591f6e03243b5831e932b06fc4ca8fe4908f1bbca5f47198882211a1acc9a10e3204fc05681bf1bf642440d6826320b603f41ac8703025926860df8fe501923d4c5398f53037e52c47f2499589f242a238cc1bf1fca032438c899524d61bd40df8fe5037604d409e8f872152120c4374995a4d61bd40df8fe52d9e3d4a4c9c8b91f0d264609a937c92cb13e4857476b82de1daa4a6d4b11ea5240627d90a0917b13d485747e189ea42b23a6caa3215911260b68fb6866711247db81a9215d04eea628f52826301147c380fb01e622f47db4045837e47e402290a10fc23d4c098813b21520dfc19941318fc23d4c7db80f5037e0114850805312d242c4199837f02610cce0228843214104c6854836f1ea60de41b990952132044c36d874d06665a9c48094df026124062208776808b0c4402246cba9aa3c1a022c7e11ea606647db908d01ea42441678901033e06847838045215e021c1ee86cb26f5))) (q (q (ReplayFast.packedGroup 6 0x1c40399528804300644c2801500e201cc0108023098e100a011c0250b46219c0f388c5132e076c8274021895e48e449a4019802a01c403984030d3620b200ac019002a008c0108025004e2084023956a802b010c00a80510026015c1028225008e08d4162880c808f0054112820500a2004c02b81bf25c62ae409a81bb0dea49ac3708235058a09f4a564043802a010c028801300a6255440985ad036e06fc47b95ef027e234418387d51f263ff410b81351485010e00c801500aa5634021804701de1a344a1887d11a207bc83340ef9292010c077801d00ae014c4098939037e345c96d40ef89ca204a023c0150032010c02b8051046a004a021c047008606dcac6881b102620340f78204808f010c07c8115119a15ea021d17f00862424447830511c9010e023917f01de2014319887d26721324ac6888b2b4e54044408043110903be02380ef060a20348bf804701de085418285b10b12569c319950111aa2364100850f03be06ba100d58d11bd077e32884b1141d03beac685312672132447b880f09c6569c47e804311f1011e0238c411219011e8bf869511260c14474401981de0064023835903be06be468887d060a23da023c955008e0d5c43e40478612204c0db88f68033005487880ef0b9a015c873835f00a2004c066805520ce014c7c98047004e01cc14c903d0076080400c90e306760e6c3b6850b026e3d7c21990f680330154833820100ae439c1af8051002603340298f93064206bc7af826100320ff2130c3a5074e43ec0c38ebe835f0d7c066850a81df005410280510026015c11a826301de0d5c0d78892844b0144009805700a60892077c01501dd08965df8f9881df0814028801300ae08d413180ef099208941ab8881100a0c440df81b7110a5744af788770716103c41b813f092e1e243c3924b0fce16da112c7b7040a01440098057046a098c1ab8225062206fc0db95d104c2226c8f68836846b43c41ed90e6844b1edc102805700a203bc009880519c2098c11290f107de2042102c0510026015c02a906f07b641ca0d7c01522c103e60db880480870d0c31685b50716011c2588e472aba03e43c2878708fa11ec3b287a70fce0f8c3ed930707e60fd410287fd0d69005634c8015035e0c44199804280b3541c4594015808608d43518279002a0164199c69309cd005600a83110665005626485ad0d2600543f78c130cfa0f2c6228958802b198400a91e30d5a57c419285fb114a48b44594359836e204a02cc4bd0622016213cc821004e009401080232ad61a644d581bf131e163c8f5827912e90d5e02a80512b9906de0df81b6866712ec02c4311837e09e60a895ee84c3261447e8309110908d662082610d32269402189b10d26259c62187f30fde1d948f18279046a24b213cc69312ce015495c897d097601640a8895128de1f443ab899c84c3010c26480570d421a5c38d89b1133a48f43f987650d26259c11a892d0fa2254211ac4c300b21a6c273422589c209e20dbc14f2bdd06be03880731059010e34c8c4100a2014c11a8225071606dc13084d70086474c34387ef095a478c02c9421027e06fc0d7404380a2015c02984d70c9e103c25881a900861e143c3875b0fce4c1c26189350b2a0fbcb2a879908d64442130cc41044a06dc11a805700a209844b584b10bd2010c23c8799098624d2130cc41044a06dc11a869323d2015c02883cb0962130c02141b7846a06dc3498966836f26c426d838b23a61a1c20787ef095a478c02c8497027e06da112c693188208d402b80510622010c11a805100ae014c130885312b2193c112805100ae1924794431180a2015c02984ad04c2130c4c2885312b2247432791d307de1fd488886af0896456a13cc4bd00b108d6351823484c312eca5d815100b108d64a8895512921a4c45489390c46505c15a893d096a4adc48b4225889613f488841df8b825634028829725990746923866c8393137c95b848306a6077c25d92f4838b16bc8ee41a9899a488a0c1d3bb087e077c2364043808623c20bdd67f14a105de31c81d082db13ec67f4147a49219aa09dc631026312c42b04125988e2ec41768ada824701e40b2849c824316bc1c383f107d1047e2ca85b90ca212d426a92b30fca1f743ad876522924504812920f0cfa0ba413085ff2bad043625d870e81cb0d5c9de864c81c729a41788b6281630bfc051d3132ab60de405493e300ed027e9128583253e21aa04bc4cf0f0a1fcc2978490812311bc20a961925c901f63c287f30fad01260518096808b130c4904037899211c44694013806e004c7874037808a3bac01b81791dae015477e80531dc20124382807c8093011477580250456079c7798231016100de0228eeb00ae3c8402a8efd00a63b8401284651d0a00dc024816502fa3b8c797864101f6024478e835d06420eac19887470e8a1a9436181c5013e4eb4779409180a63b840228eeb009205947718e8500ae3c8402a8efd08ca02442198f2b026e0c5c01582350245012676b80491d0902c618b802a8093014c77080551dfa01f411b8704808b01f40298ee1026a015c79080551dfa00ec10080491e3a038c0588ed70e0a011411586db021a0f2479340b1830e02c2071c0491e3a015477e80531dc23a1411b87051dae10d4058c4331e5e13fc795404980aa3bf4100803b00a6) (ReplayFast.packedGroup 6 0x9ac22e800d1fe6068486e84fb09ea13e486790db21ae0dfc6879209031909ae0068ff30342437413584f921ad09ae06481a121ba384422f90c507b20f8486783c51e1d032622e8f59001a3fcc0d090dd09f613d427c90cf21b6435c1bf8d0f09223ae478781a5138224fc7dc408b9c22035406780c9211a3ae4787808b260a0ee41e3826a88bb00347f981a10333437427a84f921b610c486b400d834243740cc90d7001a13dc867400d8332435c0d090dd09be05f40d080eb08ba06644a9800d21ae437426fc4f121b513760bc8eb8833306641bf8842833306647dc845d08be431422081a121ba433c26f819f1e1e266486084f309b9137e0d0845d08be0664094810721ba431486783d9217a18ec17187e9145a0c1c50444dd885e436a263c16b21b512460d090dd07c250dc862445d837e04ba0d0c45d0342131a22ecff308ba137486b94a51f7242f4248813d1e1e021c6f9825304c6524483044dd88ba135e70886430bd512460d5938d0c3511a63618745092111762348f5908ba435c23390c506c2110426381a71f7203d43bb44c79c220f4a234ce1107a6131c2348ff308ba435c09e81a703563ee485e8f0f25461904386908d28761932263cff308ba435c254c18709fe436a045c08b01b602fc9d784a9287e1002254c0db2bbd0f9e06a80c9211a3c3c55580c91e1e022c06a908d01ae433c0628e1107720f1c1f3449d9c22034c06390cf1e1e12660d180c0892705f486d447788ee4e8a248c32106ba0cc2082c105034a04a2246ce7f0f510f9e13580be830710540c143c3a9064f34225834885670f9c200929707860aca242c6a30a9a091223dc5ad2cad0e861d08609092511d610a872288e3135425a80550bea4b9a19fc58b09ba18a401191d30fe61e6c28a820b070e16bc3b283e901960f8c19f804f0eb621a43f786ad096a015435c86bd08fa3482203c7e50fe6101c913446facf21422236d2e5234e3402235c41d281211cc27083d2845b0e1c2d7858b0eb61d943cd87af0766409411681c4860714fc18144658102034c428415f898a057a222c1c5088a1efa22bc20b26ad111632a838b0c890e3e153879c871b0e341c786a48837106c1588522884b133c1fb8022881704fc172440987e6189c26a93e487fb12c4331435f939a0d7c584840907eb0ff458895411626102c3ee9149242a0fd458a84b10fae2c1a205cb0d06be2c244e69681260e49ec58543fd939a0d7c58483fd0813586c58543fd87fa0fd458a84090b12479c583440986be2c244e684ad2b7e2c2c25883fc86bf0fd458a8ae106be1f748a491d3160d0d7e1af8b1107ea2c546208b130c461ce4a0b92b314b22c2c582833b26a50d7e1fa8b1509a631045898629139a21d4438922706be1fbc58286ad0d362b8458584b106490fd658388b708120fd458544098ede27321fecc4116250fd658883f30b5e18cc6858699188219345898ae10a7a1624258940b06490f2646d83a0877b0fcc5e342138b9a028a044c6010921005e04482150426005a1d4d6c9198e132c65a4115895a04521d3c2f1042208e219bc56f066e5b421d2c50309ee109a1d0c5bb2d2d0dee140964086bf134c1af42bf8c6a0afa1afcc430fe61e6c31485ad096a0fdc33793f32c82230c02a4163842a058a091c13d26ad003e007812286b3003c39b4045801e01121abc00f0e610b5e00782d68677003c2a1415f801e057a19bc00f12d10cce00788188623003c2424299801e1fb213ec00f124101e6007807884f3003c19b4207801e081a12bc00f04ad0046007801084c3003c43c4235801e1eca112c00f0f95081600791968403003c42741df801e21220ecc00f0be506de0078474835f003c422416d801e109208ac00f107903e6007849881df003c41c4073801e20ca037c00f10490166007881e80af003c40e4035801e00d2029c00f00dd0146467909a808f233c84f40439f3e3de42818f9c804b3f840b68fda804716b40ec4021917204d41de86fa802b04d409e8f9e80273e0c837844b20ed003e349800f0046011c62080f9002a004c0108828802b003c08a802318820054021897d12e648f43f786ad00b225d40078023002a010c349867b00ae1a8c2738025223900860df800f00461a4c33d84e72acd004e07c840f001e18a400a83ed096201cc97e847d0eb21e3428480210986003c12884b1002a010c1f6805108161a8c0098a43167201fc3de95890b662492010c4b1002a0fb4007840f0c524bf43c6850900e611f423c82510086015c028805300421a8c077879316723c7c2258edc81f3008c620801500861a4c007867b00a2014c4b0896712b2205491e84b1037e03e43c941158d26045447c81b7102904560078023188204540db88171052505c311880a822b003c0118c4111fa2434a0b8623114103e609f964481df134c33d8c431971023e2c3968680471a4c007867b004501ce4bc850480e30a942464055a2da19f2023c4d3099e2562021c07100ae01cc021401988861112007c0190d46003a021c71b0811008e00a807100e6023c201401980460062013c6330c9900964b983431279008e00a807100e622dc204402180ae014c07f40198032261401089b10046005425880572236014c7d183ed132e4c1c3f386af0d2625ac2658be48047005426180231269003e00780148047)) (q (ReplayFast.packedGroup 6 0x1e40fc860f0c2205c40d684ef02fe01a2064c1f90c22184c0b882e2818f1a8c14f80530aa20912057c0c70cc202bc17982ef14f5031e5448bc305da2d8a060c34b08e50276501809d13c102be0718b52813b0bbc4f9408b93e228541778a5480f727c44f183091391019e620817e80cb2bcc5a882f314cd01663d186188083041ca1c403d81520d5a01cc53d015d006e13691b4801b00e400d8039018a01640068041128a00f478781a32a6601ea01ec05921ae00347c6804108964314220803900ce019401e8f590266033406590cf211a3454a9d943b0b9a14849d586dd21bd01ee9c68039007a384475c819501a6034486782b3211900e60068f8d007a3d640798133022600347c6804b007a3d6401c813300b2435c03d90cf06d61b6c8d480410896431422092a3062e00ac105820321be4634830407b801a3e3401e8f5901e604cc03d94c31fe501ee03d90c506e6030203dc05921ae00347c6844b008101660068f8d0116437403d90cf007a3d64079813309f63fcc08994970db6113c862837500b1022e03d90cf001a3e3401e8f5901e604cc064809d0116066c0b38f0f1d722224263409d80f6433c01e8f591f7202747f980d719490276064807b219e11e47dc800d1f1a00f47ac80f30266044c9d086d524d61bb406381a31e1e42f4043809d060a215a063c00d1f1a00f47ac80f30266044c36a86ed292e11047dc84c9018e0654a3e8f0f25a2127a064c08b04a600347c6803d1eb203cc09981130daa49ac06481671d725cb47148f0e819300347c6803d1eb203cc09981130daa49ac0458253099201ec86784791f72027478780c729d20652063c00d1f1a00f47ac80f30266044c36a86ed292e06e425681810a0e3ae43c784770102478c1ce87bb02890276066948e811701ec867800d1f1a00f47ac8ff301ae2e9202cc00d1f1a00f47ac81330072012c02c864b0056437c06c836d168101ee1bf80c1001a3e3401e8f5901e604cc7f9826b2985010601e8f59001a525c7c6403d80820814020803d001a3e3407d807b219e03ac04580c921ad022e03d90cf008203ac0068f8d290643141b98052807b01ec86780410dc639fc377803d21ae0dfc21984312182436c0bc8eb901020274a5a403d8dc61bbc0068f8d026e00f4787808b21820d9c375877d00f6433c0638373218a112c23f40c7808201ec86780c181d6014a04ec00d1f1a03ec040849d028a122c86e408b801a3e3407d807b219e0104708837902f23ae4040808b21b60514245849921b9022e03d90cf06f2010407593b2807b010401e80c709b900f6043800d1f1a04dc37386cf0dc603ec020807b219e03ac025948f04a6022c846943b21be014c1bc83732182431401e832107863424353852120c2070c0ff408b801a3e3409b86cf008201ec86780eb2a5a41841c090df06de082c08784dc80f701040be80e91e1e03341ae8fb9001a3e3486d807b21ba122c1ee83c080f7436c0748f0f019a0d747dc8087018200347c68433218201ec0458eb9296a4e3c24f407b808203a4787848900f653b426e407b818203a4787807b07b6139c04e90c481d303040068f8d06ba3ee407d83ed008205f486d80e9034605e42198eb921820f3c04094cf0d7e1bb40a284890cea14ea074d0db001a3e341ae8fb901f6010486e848b02f2119475c40c1808205f41f68d1280f701040b280e921ae01ec86e804109e2124a03dc00d1f1a3ee407d80e9018243042208041034243140e581791d72020486d90d7001a3e3403d86e31a2639fc1b9849d2969072e0be804083433ee400680e9018243041908f8d01f6435c220804102fa05e486d8eb9075601eca2c81ca81d3030486080410862120486d80e908b643140b281791f723ae404083ab093a11a4a5a40e98082081486e843121b603048608441008200347c681791d720eac04080fb091609ba060c4330082137400680c121ba435c22080411f1a05947dc8831092503060458eb921ae110402081a1040a0de4020800d1f1a04dc70880fb010201ec37186e71cfe1b3c074817d0182436c787895f2c9503a602081a31e1e42f4063972d295a0974830908d01d220241b88379218a5284867435d82ca0102102c1651f710686020817d1a25022e0bc80418116435c0208ff30862436c28090cf0333039c064c37f00a5022e02084a91fe501060068f8d1fe604d475c80cf019210c421a90d721820d9c95181991f7203ec0d0808b008211248624041805654ec020820b0406437c2969060808300340208f8c8117032421892a321ae00347c680ed0116112c86283730409022e75c81991f72022c7f941a19d7206647dc8ff3001a3e3406781350e3106660b880c99fe6436c06484ff21ad0326034843321823fcc86d8501219e3ae41d581931fe6033c0068f8d026a54d45e28f0e8117033c006887f1f1901a60cc8ff2803709ac7f9400d801a3fcc0d090dd09f2435c26b800d1fe6006c86b81a109f2437200dc00d1fe6068486e801b09f6433a00dc00d1fe601a4045801a80d300347f981a121ba04e47ac84310771006e1ae845f218a013c22c8461088203240068ff30342437470884f521b610c42178f592182341c291801b0ea61d443548069275240da1aec45f218a00347f981a121ba0d74860842f077313d486d426b819e0f9c75c40c98192) (q (ReplayFast.packedGroup 6 0x166662091808b2731043e94583988245622bdcc4124e115e662088268ae7310441145719882253a2b7cc411295158662089768ab3310466a454b988226b22a1cc41180114e66208bc28a6731045f9452f98822fa2296cc411679147e6208b488a3331045784515988228da285cc411669141e6208c228a03310464044fd988228aa27dcc41171513de62089dc89eb310450144f3988230b2278cc4116e513a66208a3e89bf310461a44dd9882330a26bcc411761131e6208b00895331045ef44a79882302224fcc41142512766208a4c8933310464a449398822942248cc411651122e6208b50890331046584477988232da238cc41189511ae6208cda88d33104659446598823012230cc4119a111766208c9888b731045a644599882327222acc4118ed113e6208cdc8893310456f44319882311a217cc41190d10b66208cc888473104662441b9882335a20ccc4116c50fbe6208bb487cf31044f743e198822e5a1eecc4114ed0f6e6208c5487b3310463943cf9882287a1e3cc4118c90f166208bd2878731045c143c19882305a1ddcc4118e10ee66208aa6876b310453243ad98822b221d5cc41157d0e766208ab2870331044e2437f98822a62191cc4115ad08966208ada832f310465e417f9882291a0a6cc41168905266208c6a8207310461e405986260162075c0d12505030e1588034811731040454059988219741bf85a702921a6418c831b0d4618fc324864709de1564075841d054612ec1ac890500b20444081832328724bd4236832f2ada582ca9380c302fe0674112814d06be19e44ee40598cba06440cb810b271a5aaca1c8275159a0164042437f82921a6418d864909c20dfa0a4c31b0c7e0e040a8865d036217ac25d814880b3310402c809c871b078406d82188703197418d86490d3218fc2d3938506ff12ec03c43758cba108c60f436d9fce140c85a436b959a126c631435d93e20bcc4e3435787164b5c3f287dd2d7a19c21aad6091a0101fe1a089b700fe2a041aa961b15050d565458a7f18822a24128c67723d501fe6208a8b151209444db807f15150946541825114fd0d0645b8355150d01fe53f8c411512134c2dc91d30fe61fd43ad87650d5e105c34d84bb14fa12d42ca9655280e40948a0834100fd0d5653f89b718822a241aa84b5096229f434d8a8286ab31045448a690c4620ec41f824714ae2a041a5940d15050d2e25895f10fca1e6c3b28589099a0fcc8d8913b0c0a1ba2193cc41147e2904505813513f509e66208a5480ff01fc13c405183b6189442e4025804a011c27c8050822703d494981128097013c02584548647040ca5c852286430fbc2dc8470862b094c186c2cd140227b4177898685670fcc194429f841e1c5c45189a283db0544a6441c78b76083c0ed85930a1a194c152862b06161a143f987f10fee370443d87af0e66176c28f934d22aa0c8cb14841306d20cc43a3838d03da071a14ec6270ab64704913427b860e55248b487aa8343162c0d04279865e1b1cade426f83b61d3c3968a5e829b270c4778a448173582c9fe81f5069d01260a680b90091081626d820484d7061c7a8425783ba2922123c5890cce1f9c35787e50f360fcc26881c52c9e2c3c284824384160dbc23e961c832b02a417f8193032a0c5c08c80cc844f01bcab942258b4a337a0e5d2e927f214ca083c1cb020d08760a78a0083074b540c1812e840f18d429c40bb81760c4c89540bb817640248768fc12196081c76380cf010222c496a8f9a840f02ec0c385a10c9244aa05dcfc121da081c86582cf1ed2063407a8c4101761bb40a18087271a3c9205dcfc120123da40c690cb02721bd436a96cf2b0a0314193830d085a02ec121817e840f3f048048f690272081c0c58ec7019e26a2103cfc120123da40c8912b062a0c9c6524047808e3f82102c7df0fe648f2101c57304f506de17284c50aee08a42a3812c82b730d42668c22804f06dc5fd802702b62ff2013c027116e2fe20dbc0272a822fe2013c1b717fa1a640db8bfd13fa569c5ec925517c6007426883f317ee080c2718bed0716128429e8026840706dc99d8bfc836f056c6208bfa82b708145de8bd902b62fb425891e923d64c545e686770cb22fe20adcbd9040a2ef433d815b040606dc5e6869b094d06de25a95e317c606dc4fe4205840e2f341018204840f2f644fe869b17da26241778b5c840b08045ec42038c462d72100c0b3023d07e6972807883971dec77c82591e0505de0bb84d32705070e2c08229044e095a0dcc2010be1048e2c4838b0b5e133434883f3038a55741f483e30a0a142410580cb06c6048a0d0c389095e0fdc1d68096833714642a54181829e064a0bec21d048e4ea41704179add65bc463b4177967e132c59b400182aa056cb3e800082cf0f2c62a8c7717a62c6c3fd8c70828b164c56a4137810e04f46f94135860e0ab431583b482671ce44df410f85de0032083d065211e096c78840fb8c4227aa034c8b700d103ce4818a9481d7197423540e98cae0d52071c5c502ed03662d78418819b02a406640d78cbe106a069c6170775000e09a8002819b130c13c40c98cba081a063c48700a501a6351829f00a6121c063830f062e01a403c84bb09ce1c22034c29f00a6154418780c70d46078c14b829d18820c5c11285df0bae0de403c85790192) (ReplayFast.packedGroup 6 0x97a00bc0170f3622dc249869924aa127406b83f3011e05fa00bc8b70926005c1f980d6802f005c01984e9099a035a019c1c90a2a134406b40178066127c1ac8033093e22dc24992af09ee16c400b853b0eaa175c1c083e70b1a17543e1874f02fe156c30a849c802f13a4019849f0f0a22dc24992af09ee16c42b9857900ee0f3c91691f30826104409f8017030a45940bd407789d200cc24f8785255e13dc3aa84c30702083c07180d68067033c01984e9255e22dc0b4828102f60bfc054807682d34abc27b88b709261e1406b84c3071608540b48195027e125c30284450b0e05fa0b4c8b709260f9c95784f7042a195c16685b10702019c134817e81c70e2c95788b70926488c24a8605027e06542eb83810b1a1112067c03309d24abc27b82150f221e1445b84930b620f3c29d858b22de47cc0c285050a12033c1418169027a467a019c79104ce141423c8633059a15a420b82a3030614f40718377006607241a84267916e124c25686330ad2342c20b81c925ea0a8c0c192e90a7a038e95784f709ea038c18291b709390976108826682670fc41c387e50fba1d6c3b2879b2292546c1d9812104aa487c907923d04ba5cb436983488147035c2e684ef07e6028c28a8a390ca2162442d91eb145e4adc1e58401096a394c11684068147035c05185f70bf204cc95b82d70c4627c41f9833f13c90b5e26883f30b5e1212099c0a302660f9c312817e8267028c06b86210266474c52441338b121fbc2468a3a8147173406b82d709fa19fc52082b5188614ec3f786ad014627a43aa813289fb160c13c84e91886103c3f883e702fe2b3c27a42d781ae13441f985af0b9a4adc2008e571ca60b5c242c279079e310c2c5838707ae1fcc3d7849d0eca1e6c89d83e30ba213dc19e8aa085af4adc2d782d7056a20bc415824685af162425a8a2106b20c744f282ef0af9035e27e85b701ae0a7c5118039145a0b5c27782b5256e12d450b4039853e288c06b85b70a22197c27e86510c660074957869924aa27444f385ed01ca19344fb8a27003200e214fc4850392035c51685ad090a13f406b85890b6e144431b848327d2060c14f8a16890b0b5c06b85b709fa289425895f10fca1e9c4fb92af0c2a274451385270a7a198216bc0d70b6e13f451284b12be21f748a48a2d07ca481c4fb40d78d2a18dc51485110cbe1c0c06b82af116e121435192d305ae13b234aca29144616dc28884fd116e28b4a0b86948b6f16dc27e469586b228922dbc62313cd144650484fd13ee16dc2888a2c8b6f27dc50484fd255e274418289e72a9a5ad42cb8595145226f4afa8a168a230bf44f34113896a16da043c0870225123625891e30d5a59c40d4443d846e1b320cdc36903350a7e29e823884cf0c1c95e87ea8473144495941818c0a18048a8415f82be00b4a1884c5029e06040c882e52ae630c4219827c83af0bcc329820f0b620a0c2c687390c4655443f292f304721c5c38f879b0bfe189c0eb89a304ce1cbc2ea829f29ee123421e469385ee057a346c0f92621028e2c492b32d7257c417584b100ce182405182c727d62792343c4c3032919d6302822c8ce747e4b33812885f70bec0be4671896a12c45e546638c4618845b743df8a7e0f7c8e786b887fb478c35683fc8783029494e42c7840e2eda14bc4cf096212aa103cc110782163c3318c19040e14c460584d5247a1fc439987f31b822d9c315862109820bcc54682eb0ee630543ec86a32abe0d7c3fd830b112e0f2a103cc0b040e2d9c1e086230cc6306431584c10b1e3042103c2c7182a081c1e08b6705e60a5c546859f06531a8c94542c7840e198c60c8c0b0782162426a920723d61fcc607879b2c9e14f431a8a9703060dd424194bc840f198c60c835f06160b1c60a941f0fe61fbc3cd86ad0ce20bac31a866318320f0460a858918162d9c1798a8d11c6135419491eb038a14f460782810ad20dd40c18483090e0d4410392e127de549a338c3c118b62d9a163c66318320d7c185862b181616e41e091c50fde1ab41638c112d02303c32e84170a6f1c6c31a8483183e52f2163c54d0cc630641af830b0c56302c2dc83c1238a1fbc35687f10e66304498384ad0a6e07ac3ec82c68a6f16fcaba8ba90a6e4ba46424663940e19c4607920d0cc63052338c3c10ce20f2c2078c0b096206a43c387e7260e3042338c4e50cc61e2c60a46638d32198c60792af06be0f045b386230696302a331c6332a02281a330c6990489060e02c864c8123060c048464fac0a581c05c4547ad66487417282e30aee08a415885468c8b070406341c383860b922bfcac7096208922b5c56b0afe0922321d23f00e6080c13a80410bcd190622d8b3b0c42163c3e2463ba60e57c465545d388460f64234845d0ba6106a31cc4e309c201e230fc5a30ba9186e328932c8c3301fc22483ab06461fec1ce41679882059a0adcc4102b5185e620924488f7310423d406598820192057cc41015d0276620809c82f731040bd412598820492308cc410ce50aae62082aa8c1f31045f5460998821b222f9cc412ad103ce62080f28bd3310439e45df9882242a2ebcc412cfd05e66208178811b3104046419d988206722e2cc41199917066208c8e85bf310416f45b79882338a29dcc410a7515f6620857c8b6b310453645a5988233622d1cc412aed))))) (q (q (q (ReplayFast.packedGroup 6 0xd4344857705c218748be88b724aa0c7c00388e70906154c32640078536001c03740098c661a242bb865b05ee4d7c0e0943105c2042c0ab80530c8a18740608034800f0c440604005800a11e4016800700364e34004805f020a04a40978031005e00a40fd80bd29aa18f40708421017653740128503074a166c74e8fa900c60c4c6314005805a001c00d938d0012001402f804f0f06094c0059437214a3b34023914b2099011e004804f00be00140168007271a006c3c18253001650dc8528ecd286608ac391400ba12e3b0c04d8722800f001c023802d0012025406f8253034a016c02e805f0e4e08aca19800b00c250dc7e2904d1eda535c15d90d3062644ca030c04f1f7a439415988d706264472005c007005a002406f81a5009e03f40058e411f7a4454159953d01e20b34020400b801200b404a825300ba037c023805f0e4e08aca19805b03761bdc3a48007016e002c030943706e24134885823306623b341cd8092800f002406f805b00ba0184003886f088206ec37c877908fd001e00480071eba069479d8479008e00b404a80df04e609c4129805d00be1c9c159822b059e50cc7ab85410126062c069400781be001c02d805d2985011e0168009033e025413680b7009e425ca1b880906e6011a06fc009033e013c800802d012a09b47f080b704a62024401837106e6405c7ff842700b6017c14687250e96018409580df0a9104ae02d805f051a1cac0cd40df8a42460c7e7409b845608cca199044812b00240d29305012a00b40fe886d27de001402d805d03761bdc73f80df1d263eec7d5809b04f608ccb59898b1f69037e02d805d03761bdc73f86f50dda001c0028143059a09ec75e903b087a22b485d830f211d0256004819f005a013c800809501be229a04ac009005a067c7fd93051d3a06947f081fd27de21b47e7827b0466459441a8865061601fa016c009005a02540cf9364812b01347ea802d009e41b40048095252e04ac838845f05ad0256026802d260a3aac027906d0012016c02e81a51f5e419415981bb059a1bdc73f8301073609ec4368891234e41c4355906a805b01340168009034a3ebc832819f1faa0acc167905f009a0c4c83f409380ba017c9d7822b0e4d00b6027804d20da4e3475582f529aa00b40498095062e10a482c827724424f6c37f93cf2a2a41ac1e8907d20e2173c0f942f5809a3f54832938d1d56001c02d805d05ea3ebc159857903760b3c37a86f720be1bb473f873f060212cc83c94c303123d2a17ad1f900110b5e28190748567016c02e8847233509ee3a1827b11920c24476427b8e860c2c182891284f3013c1b0922f0a1109a60df86a300d20c7a133c6770ccd097e2ac844903b60fba127c2ff0449088e286855883bf0fdc1f983da83b309ec17e8a74839318840e441d5a536316c5d541c983b60e9a0ccc4b10b2e0e0c2de8af882ff30dc258847082f715a41ba84bb23c24fe419a416987562a441778a6e823b13cc1d582ed07c1041e307845c81c708ac11b92ef1f95037600b8278819f0bc44eb40778c56134c8b58727023a0b22008c01107ce192c00b827901c613dc2dd80dd00ee033c28a84f50c56134c34287f30f36041c1408069092643f4b2084eb0d1a0f3a083c0cf0a2a005c13c84d300ee13d415280e309ee03740088107092612fc015817b03320bea083c62b0b761a143f887330be222d442a81eb09de041a071c07701ba033c28a801704f2134c87e924309d50376008807709ea005c13c830b09ee037403485c310d617c4af589c081bb124c05180cf8906004203bc0110906127c27a801704f20c1c28a84d309de43f2008c0cf0022005c13c84f5060e0c2c24f84f7044601dc0bf80e280ef033c00b827909ea0c1c24f8077061613dc06e801102d105fe0fd82f7286105a6ae586370c3a193423983770aa503760678011002e09e428a84d3025e13d4183830b093e13dc06e92c9243a24a449384eb0936077a071c06924410376067801704f213d418382f7093d028e00b80a2819f033c27a8011093a0f9c5ea801704f2189c32982450a2a134c44187f1001e13a420785db02fd003e25d8439094a05bc00740cf81ba005c13c853d0aa2124c0bf8587019d037627a801704f2004424e83e7054a037407181690fe21ccc44b4169802e09e4008849d0b66189c8e38685092613240f185a7133d038e29e801704f2004424e85b30a2a038c30b891e81c71fcc3d387db01ad03761f382a5002e09e4008849d0b66189c329817f0c4a091428a80dd0926471c29f87f30fe21e9c39993290a4a113416440dd80a6004424e801704f207641ff84d3079e035c44187670fa1004631a80110c9901de27a801704f20c2c339822309ed00461f3801704f2194c29e854d0a9e124c0bf85870c4a01dc27a862b054a03748e387f30fe237043cd8447269a1474206838103aa0042067c0cf01ad004617a865f092614f400b82790bce01bc15882af2a4e00449f983ce81bb0f9c03b84f5054a05fc2a7853d002e09e418584f70b8e014c03991c315860374127831f07020bac38040cf89aa0aca03bc3e7093e0a9c0bf86250a9a124c2c3854f0a7a18d400b82790ca613d431583070bb20e048e387f30fe2370439684470a3a146c20681d5065e01bc019856b08760bacacd4033886e148c1958189030e) (ReplayFast.packedGroup 6 0x19dc3118031005a00aa018c669000d00ae3f280070cee00c410881dd1976334c5228c8d07065b0c0158caa8063001c33b8161158e15fc56e89c315620e0c4008abd0057567c015402d800e19dc018802d158e47ac5584031800e32ec8f58c8c805b0774003402b800e298c0ee8b4280532cec9578cc680171a64005400981560bbc1788a74800f0024003844f005a177c00484830012001c227802d086200ac01484d7049e4fc4925968f08b900a624981bf005242dc7f3836d09fe266c85c40298012001c2278029084622343ae8787092606fc0158031095a130c34083d90fe61a7c09f8039031a526404c832f020e0eba01cc0290846130c1ec83890012001c227802d0862061c09284610b22116c1488218806300240df802d00d6021497281190802049419c803c800f1a64003402d892600ac01484230012053c232923f05ee457422d87ff09ae089422781c708c100ae0148423099a1172014c4932c3600262328029089e002424986992d5d00a600484932a7e002424984690052108c26c840f0ca618c422d85bb06161a143f8956509ae0a8c223846080530d64004c009089e11a4269802907b210c4183849308ba57fc2dc860f070e1fcc3f7876523c61f441f192b908360cf4211863502a212eca3785690aea1d5cac99439020205ea014c009089e124c2348431060e00a4aff845c80531fbc23084310cae18c434d8423081e1fe426b40098d32002423440258c664b3a00ed0cd21aa140c7f8401b829e13140e1401982a251ba009c5cd0f59002e92a88b70c6645f40038009001600745998caf17ce07f40f79067060a30acb578a34801722dc0058007001228d445b80070012002c2348633172a188c8be8b332a02328c25896af18562f9c1778146801718cc004800722fa4954005802b002654040df831f05d60bfc17b801905062a0455d8741152100662858b31163e2cb45738af914b60d7c317862300e1004e319917d24aa002c0fe8009000e035c51989d313f20fcc0f7889f252e41ca005c6330012001c99c84c922fa22dc140830f062e003400582a10f5a03b4009801b2ba5004e34485a92a022b4c3e396af055605a4117818509860f2a005c30f0c6645f492a81fd062e0a0400480070d1216a445b822b0536002ca808013260a02fc67a803e80270064009850118fa31e463d8621002900662858b31165a2bac597801589625a32009c01500322e4c2408013194100661f9850f03de376c8338efd1fae41cc83b83a309fe04f483d896f02e63ab200acb5917c214bc009c6230695002e06b8a3313a627e451883f3011e1e54aa54009804a006400480070c6645f499c925503fa002c1a1801303de41dc833847d08960c147c180d710de069c0d58f4d1f62021c77e40138032002c1a1863322fa49540fe8009000e2d5c00a800d061e004c44f401589520bcc177834117725abc92095d280274ce4319917d002a00640058343002600245ab802900560c7c14182ff068100a6254895d061e00349ae82ef1771002e319917d24aa07f400c80090d12159c99c865b0016439c83781ef04b2098c0158f2105b62574982801503563efc762900311563e62009c0250c6645f492a81fd0032002400388b70cb6002c014834317ba07bc0094029a0de00a40f78bdc80531a242d490e720de07bc1318a0108ca54045f884b107d500960038019001218cc99c84c922fa22dc92a864503fa009418f889f260a0bfc34482eb24aa00742ba856722fa0bdc49880292a0200b42e984c302a500b62cb802d0e822f740cc8bf0805b30cc1c18c208053124c18a8a10804b001c319801d0032002499c88b705020c3c006848700de0094ae996af015e049439a80aa804b138c00dd6ad00cd0066003801924aa22dc00e8c93083611e4004933909922eb431192e718de106c5d6862319962ffc2c782b70f8a14c49f48cc0803318cc326853d0016002400386890b5245f445b92550cb6004c2f5801904b200aca1d831715a6010c25682c517fe150c1548b5e802b068c9b240138bd607f4009400b800e18cc92a80e48013001c004801d0c661a242d49339099245f492a800b06be005401292f9003500961f9851f15da0bbc97c8c8a80370fcc250896d0fb50056319917d00160d7c00380090d1216a499c9255164a00545724019a58a439a00ac01d0da218b428784910b1218cc32d82a72a0e188c49d87e502621e9c590852509c617b4221400b800e18cc00596af2ba5002e99c84e3002e4ce407c80090c6645f408a800b26222c5a005c0090b1218cc99c84e30912001c00e86890aea15dc8be92550016126c172920105d657e433680e500321f8c49589d90c36272a005d1292a76042407f40098c6645f499c88b7164e002427189da801319045a14007a672139433d80dd116e18cc344933909ca56a40038009001628442d484c90b1200e4505838b07e612343b08d0b06a9002e99c84e50c6645f445b92550cf6002c18680dc8017002cad4933909ca18cc8be867b01ba27542c489e9056e27ea005c0092672139422086330d1216a4264867b01ba00e4308858909620e2c1f9848d0ec21e3c3e083e307d214142848691038a013c1b080cb08f2005422b4009a672139432d83d2800f4ce400384e50c661a242bb8672800f002417b94310cb618cc9ae810b02ae)) (q (ReplayFast.packedGroup 6 0x92c00040bfa53a000203ac075000102f62e688e68177173447f40098012000205bc887000102d6b06800081571734a7040a5abd6000204dd43f000102569a98000812757d400040918cb20002044d5d10001021e0d78000810b078c00040738a9a0002038c6a3000101be2df800080d7167c00040658aa20002031c5cd0b9501861ff800080bf17c4000405b82d605943228332809f013c02e804300160bdc4b194310cbe18fc324805906320c6c2d3805b0546018403c805f22ca05d417d405f80be0002030c4ed083d016e32f82e101de17ba027c2f700ba013c986805b0019013e17b805d0c261874030831f001a013c14d805b89ee272417989b2809f0174021804f0002002c15092410eaa277c02d84f680c30704322864d046a454a021c2f712c601a4351831f03820984322833700a606e4b068bd505c20cb4021405d80ba0bdc134405daaca0bdc1518359029e0b9410691650016000402f854700ba122c5798065167e2d2c2c486232d721f943ef8b2a80bb053c172820d0a8e00048b2805d076a14b428f858d040a124202ecaeb0002162402e814f22ca0a5c5748a5d05e61304590405d8c56189c02e405f8b0605dc0e6805f167e14b45748a5d165a16b457582f30639017e030805f098e1464285814d240e103c56787f080bf2bac25884ab056a017a030c48b1606019459b81d515d604ea02fc62b15f101760a7854715f9016e4ea8221139d013ea11800b13bd010e15780c2807f13342469212805b162c212402b8c060522012c069065100260348682800f04fc3434001805a0004b3a80248003009424184410002001c00492e5095a00ac01f8bb30c46130c3338c750fca1f9c3ad86af19362a14266965522821e642848367027a11fc3bc86f9233900fe24192e5005612b402d848325ca12b4463802b000e044401f82ef054e178a01fc0070c4612b400386670fba485400084cf23b204fc021805c805712b400080070aaa155c2ca858f00562e9c66984cf007e0bbc02791650002001c09f8d050439013e26182c6807f133c99183fd0fba1fbc90a80890cf900260168025007e0024027953f169d013e0ae805f000e013c31180438002001c25884cf0cce1f748a4923d00860b62027c001000e12c402d400982ba0cbc003805f00c22ecc004804e80c30004003862300c212c433387e51b82459456e915519a501860038623009d017e0ae91650055013e00080070962199c8f387dd229247fc5ee403f804a00b40008007007e12c4027858f19a62e9c02f82f91875017e000800707ea0bf457f404f800e0004258805b00ba013c1778b4f13122c9a02ec001073e001a02dc001000e2ecc8f38b88809f001c15b8565180d00f617f803c807f120c31b8415007e016c8d386b7009d016e18c8295046a0912027c275040624a4381403f8c6e00fc36f8a970d6e11cc1be8642807f171c0df834d06e201cc05b80b527ba080c1a7810b024e06b201cd2e5118e12b41c8402d800212244c68007000200e4012802d007e294c023c98901ad010e17b8546807f001c00084b10cd61f7490a803f142227b414f838b092a04fc8b289c306ae010a01fc007000212c414f803f00874abc4ed403f8002001c4008a448073001c00084b1004a00fc3f287dd242a00e452982eb0002001c522850d0b1e503c2bb85c913b60a7c1c5879f092a102c508403f8002001cb408a4480730bac0038001096248548a491d90d0248f409f82cf1496151c508402d805a001a012c025146a001c000800b14a6505c016c62313d900ae33b8006804b002c00080070ca2009465a840f19a6143431096810fba2ecc37e8c06804b000400384b1004a4bfc01591e918fd00ae00080070962009497f81bf09120ea41e5863b0fba48548ec813f172a00b417582ff05ee00ac615402d8fce1abc3f18cab0986000400380790322064c23c842b086602a44a38abd07da0774179826f186230ac15182e0804b001c31180098c422e9a000c00106b20092000c00b0012000450840098002294c003803905fa27b4000c02502a20024003800b005a1a6cb1a84c9007e2dc43118000807f001c01f8bb318ea2b7425a86230f020774669403f80720764003402d837e009417f802982a212ecb1a8639032602940634001800200e40038c2b1892081c318859509823082004c0250072001c1758009037e002c11581512b5a00a431182ef1892081c08f8c20805305440038bb3170212ecb1a8b890c7211e41904025800e28f4012802918660bbc5cf4029805a001a012c00b198e009451e8c332a7e2cec01c8007173e188c8ae8ac70b2e1c1a012c029001600946634029859a00e44ad83050051009601c82ad0002328c31895c7007d00060008a3d0002011c5638043004a331c01c8007173e0bcc17b814f2a7e50c42a38b3b03fe4c646604047a2ba010a012c025008700040218001186600046638039000e0bf45cf4001ac360d6420e86370906000425d843925ea4b541ea40018c6e120c20e84b708724b542398183008e11b429592f523c215a4003816f02ca000405883bf00120daa023c483256e12ec0484043acea28f201cc03917e100fe003929b197500e6500800716c20d6434d876f0c462f045ee8bd10402301a018c4c92781009627282f7029e0092016cb9f05e64574563402b800e) (ReplayFast.packedGroup 6 0xcb40294095aa7e001a046c1cd06460234204839c80b3016418f40938c4e0a5a048c3f30b5e1d943cd92f681171624258848d099a0fccb284087858e0a9c48c407b88c606ac1018275008217ba03bc34d25e101be0df800680cf45740034063829e001a02dc05b0016018a02dc2ff098602a418b81bd032a086c10f805a80c70bfc26180a9022e046401e8487067207e2023c1b1000d010e1a58ab4806f1124141848a800f002c003401783ba009a008c623048d001e008800713e200dc4e38739002e0bdc12b8a14806f0bfc00bc017000e00dc0068359011500de02c8017806e0bfc00389c7002e001c0088a0513e2188c1528a4109624b5c09d8a390fca37044f88a4911f64d3200bc011000e290425889f1138e4b5c3f386af10561f7490a87e50f3620bc3b2801700e100de01b8071000e290400389f1002212c419287e70d5e20ac3ee92150fca1e6c4178765002d00de0088007006e0d7400640378022001c52084b113e2010c50a80370b120c943f2879b0eaa28841fb804705020a442ea85b1009d011e0038a41002227c425883250fca1d6c2c4875514420fdcb2d809902f900de0038043142a2814035809f004a07f44ef8a4f03de13b40608011000e2904258803720f205d406f4043800e27c40878010802f048c06b40078cf6011c03d8063000e18241934007800e011c03b80670022188c00b89b90b2e27cc3158042802f001c023801700c601dc033808700220bf406b806f00d2004403f80b300e601c405289f4810f0044311866b0fba452406b84d5240e27cc03f838f004d019e00880070c46018c03b866b00ce0bf40438873016200442c480d709aa04cc4fa4087802e01ac0124067845600440038623008e019a03bc0470022001c31182df05e60bbc033c067058e12f4043406781ba0042031c047000e0044031806705be0bbc03b406780c6004425a8047000e019c03b82fd13ea018c03384ad010f06540aa93132ab60de417f80cd117601a203bc2ff01a215f2033c0630022011c003862300ce26e42be85970e724adc8f087e5141a05540ac8dc1269a14f403b835f0e0e27ca03bc0170cf602e4277406780c6004425a800700ce26ec39c81dd1439019e153801105fa188c07c91e080c7004403d8047000e19ec3048a0b054e0f9413f89d5012626fc39c81dd1475005e03d80470022001c31180910c4e018c0338017014626fa00bc011000e01ec048862700c6011c0338017096a027404a82a705fa188c03b808701f304fc067807e810f004425a80871376028e2cb8042812b0a9c9c5809513aa58c44e7409d8022005c023806300ce024431385b300f6001c31189b9141615f42cb9581256d02560088623054e4e2c06789b280c70244313807b008e004400386230cf6018c3048a0b054e4e2c4ea80930cd61f748a483e52479024e990853a80c7024431380470022001c33d8017096a0bfc03182ef054e4e2c03b80f9139e0cec04a407780220bbc313862300ed018e32e82c72626556c19d9321076e018c04a40178122011c0088007002e48f43f786ad26464c1c1778a0c8123001c023853100220bf44ff407b808e001c06b8011131247ac177858f1419011e003801106b2011c06b82510022188c4df859705e6130431589fa808f011c1ac89fb01ae004425891e9262a02444fa404786b2004400386230cf618ac06b83e50b7219f43f786ad25661d5429d93071439001e003804706b227a2023c0a30cf6232c00884b10d021fbc356968113d5001e05189c9008e004433d89e3033a01ec04986090962133c3d283a1000e2792049c011008e028c33d807b033a278c4e482eb013a024c25a89e501a30cec1098094813b08542dd80110ca217d42fc85fd0cca56d43f987ef0f5e459c1c2810d2379024e008809d0bba4c2404989e48147011c00880a313c6019c178932113ca034406ec11f01ad034607d80108147011c1758011243a04fc92189e90962133c3458000808f00444f58621008e278cb4189e0808f028c06880470021034692189e88147272400889e123fe1fbc356929b13d501de2c480438982035a016c2e92cb5003e20b800e802f135406b401181ba194c27a8017093e0c1c02185ad005a0f3c2c58077042a004427485990712060425c401180b2004203bc0dd09ea18ac00b8043093e0c1c8e387f30f3600b41e793f30b5a590410583f70b161fbc8b383e727e21fc4399875b055a028c16e80ff0ac6085c39183b3076212b419792f508f2120c03b85148147037427a862b002e010c24f8307238e1fcc3cd802d079e4fcc2d6964104160fdc2c587ef22ce0f9c9f8875b002237f4b2d805909d100b606e84f50c56005c021849f060e471c3f7916707ce4fc41c084c326420654a8284f6802f010c27a802d014603742cc92070fe61d9427485ad002e035c276838b07e60f8c19e8352805b00b49f483ce805b0d64021858b01ba16b41cd84f50c5615e42b984e9071214ec2cc83f7012e0684016920700aa1d6c3cd87f506ce596c9f986af01a211ba07fc4e901ba1664629869e808701c4008400180860002058c5cd016103f6134800080d301a400040f9a4b20002078c537000103be1e08000804b009400040ed880a0002072c1b90001027e04f800081bf0b9c00040d385260002063c5cd0725030e54e80008183))) (q (q (ReplayFast.packedGroup 6 0x1a7c2828509028204f40158215030a458c06a828504f100ae32b858b1be60364812832f0ec252648a7818703120b4c1688eb4803f13341fb86570b16448472792e5200e08b4197813d0f0a03648bc869f042a35da00dc4830033002c23b8019000e054400094c908b2006c23585f31871006e1cb8575097618d43ab8569039650e408c8334803300041fb800b08e2162c216817909964ae420790b30f0a1d9400c855f042a0844174902508b100661c492b90f0a11c432b847b23de1562007c387071210ba000c001001e002c22a400f8016007c1638001170a006c00c82ff1552003ca8340198002001c0df802b095a05e4adf815100b2006403c81930732121c113402b803e0b1c0008b850036541c3f386af0fba48543f2879b0eca162400381bf125e24cc015802f006a058c58e829100b2315c0918c66806b007c16382ef00360004a8387e50eca001c0df80350abe158c16982151fce3d5458e8139052235dc02c8c570efe319c26683e8806b007c16382ef0036000415386230b12001c0df95f7006a0a44636805918ae1ac46334035803e000448a402f803e0b1c0008b85006a006a015c01f058e00045c282ef00360034a8387e50e2e0a9c3118589000e06fc5548211019e04fc015802f031a00d60888678805f06fc04c93af047a06cc0d68281040601ec2ce812c805700045c28b1d068a31b200fc01b000e000404a915d00ba2e14554955118d9006e003801f00360b1a00fc001003e0a9c5c2401f80022e14038801e804b0b0c11f969f01ea0204425401f85de000400381bf01122aa428993eb0fc61cb41458c6c801f07746364001800e0004007801b85ee03f2000c01f0036001c00083cd001e004c8ae87cf2d121fbc356826702260bcc2f4401f86b2003a00dc4cf2c6d003e1638001001e0bf400d8b7b060e2ddc2dc961f12ae1fcc53584170976001c614961b070a15d41e5801f004a2dfc9fb88630ff60fb429e80ed15c5009620b865d0c6a01cc0788182803f1e6c26a80010b12071449b8b7f0c6a024200dc2c70002003c17e801b09b62dda00dc00f058e494c3f786ad00020ff4b40802a801f021c163800116aa0bbc00381bf001e19c45e58981178d003e00784d5178d003e00080070c460bbc13f8af5178e003c00d84c10b1e009a00dc0690c52189c1e58bcf00e2475403980b4801f2f1c2dc80010c4616242f283bd063a189c64583cb179e14f4270864e8013586c0034001878a003c3158001001216b48e387f30f36007c012800722ba54fc00d804e804b0f1400783c3078e18ac8e387ef0fe21ccc3f98765054a133c2d68007005e0094019c11b059100be0df83c322ce0f1400782c727e20ee417f91e30cf60f2c03c84ad2aba0f6a012c6371a020cf41ed81df280900061e18009078e00041e28071010a01a41638025079618dc1228483082a241c29e814900664edc1dc4025801e22343ba84cf00e218ac20780b7077601b41ed400f80260c1c1634009801e0f0c0a4807100d20f1433d800900be14f403983bb0b6600ec1e584d3009a0ee406981668013010c03880690cf6002405a803505fe02fc03580ef0136511c01282490f420dcc0b381e517aa17848ea802f025100d61dc83c507b600d41e5806300de01a402c406385d60bdc12e82c6806b01a403880b50069010e0a483db0b7213541e2853d00ca511c02183b9009b4d349db8797058e4524009969280870bfc03a403b818600d68ea8006801f0f14007863707b6135490387f30f36007c0c1853d0b46593a007c3c3078a19ec1e58c430fde459c20b84bb06b2007c163800f060e06fc9df93f10c720bfc1dc401f890619141e58c430fde459c3f883c507960f0c329801f078e103c5678148803f0f141e18359058e0c1c9f883b905fe00a4003401b8772170414181df0ba900561bc843a80270bdc037801300d201c418f401380c6459404a800b000e0174009801500fe0c2c2244015802a004ca18800b012a018c8b282e3000e0d6402e82e50aee184c0fb85350036129c23583ef0ab2097c312948c80370c2c2a184190a66009c267829c802b0254037806322ca001c00a8647063d0056a1880bd172206b40db8768802750c4005809500de018c8b282e3000e0d6402e82e50aee083430982a30cbe007c14081f7017a00d400a95251722057c0d681b3002617ac0c68467086a006a00ac535002a0c2c01386212aa22d6c0498b5e802b16242d8803b0c4255445d18015175d00ee6738583175632fc0138ccf0c460bcc39c81ef0c5e3eb43f2962f0fc500d603f830b14f22b2c3118042803f50c4005809500de018c8b282e30562001c02e82e5045215dc309831f039e191c3248535003e01fc0b0830b15b201141ef8aa8803f0b8c30982e5039e15dc29a943103ce1624003805d0b6208a415880350b021874166828300760bcc026801f013a17543e0879b0d5a027c27f84f9080e0ae204fd09b01ce03da04ec3f70a06027200fc01f01c6036c74b409da14e03dc05382c0809b0b34171861d05ca1604a188229056200d400381e700ba0a0c01d86130aee14d4029835b065a027425183fb07ee027c2819057214e33e407b804d194e09aa04fcfe309860b0204ed02920aa08dc1318eaf260a3c0201dcfd9210e3ecc813908b056604f401d820906de4c749179085018a) (ReplayFast.packedGroup 6 0x340419e8255009a306c5eb830726d500861898244801f001c007802900460084016800f06b213cc2d6852f00ca57b2016c0072c36003a011c021000e003c0168653075656fca0e84e100fe12b400094e5073a18ac26a92271ca608b43f94021800e003c0a8802d006600842c285570b1a17041da816d073a171c9fb8322804300cc62187f30eca1d6c007800706b2134c314802d00460a04027869b097607b400094e5070a15d402a802110d215ba02ac1510a0e010c09080ad019100862698629005a008c14485ad18861fcc3cd85d104161fc43b88007037e194c10896270302362c72784ff08a60084228404f800e003c1ce8c430fe6134c016869b03da00042ba82bf00a900ce62187f309a61104007800700660a0c34d81ed000215d41ce82bf026100ce62187f30f3600b42d681cd0ba9003e0168007037e005c2d685330c56164c217800f0066025499084df075a1634af6802305020272019c0170a5a00cc00b85330c56489c3f9879b038a161c0cb4033802e0a0c02d83ac801f005c299862b0b26489c3f887330fe61e6c3b2842f0ac200b400381bf0b5a194c00094e50b16487c0078121280e4fcc065833d06c614f410580330a5a03cc89d825b0f5e181c6c594b3059500ce0168017152e13740478196805b005c1f9842f00570fdc0448000802f001c01584cf0442000426184b10b1247ac00b81bf091200b4021803306161ca41b290f91c3e188c17580f10e062da4b01848300ad00ce5dc8b5700260504311814b17b500b62c482cd00b601ac09a824115ed005e0158589012a00b401984cf09620884000932100d619b409a807f002e2d5a019c02b005a02545dc8b690c56188c14b402d8b1247aa015c489005a164c03680330882310c3f987ef22ce00ac027838b073a13ec94384a8809f310c3f887710912110407886290b2602540df85ad25be0a3c256813f0252046c91584790ada0c1c031402b812a1224283837f071616340278635005500ce016806d0912164c04a85ad006614e4279850706fe18ac9038483082a0e2c1f9858d00461fcc14087650f360f8c2e8833d0a7a0d4c2f0807b048901b617f9321052200040ef82190b160e2425780992cb61d6c04b40338912164c2d6806d00fe0e741d5862b060e481c156838b07e6120c20a888d0fe2493c39983e3067a00cc2f0406d8b5a084403684fb2bd212a2036c2110b1a12242c9802d012a16b4329838b040a01b429785430c6e10542e3857b083202bc04887f300fa19f425685f50bfe026c35d406d842216342d6838b07e618ac18392072802008c3f982312c4e07a46d4405586460f5c1ce402d81e601542638043092218ac26d960f0a321fcc3f7875b0eca459c9f883b500b600042c583f1005a0482031c4190a5e14e4207889d004d015607984890b5a194c02a86010bfe18ac254806307165a443f987ef0b8a1d943cd91e32c2e44ec00087af00b6073202ac0f30b5a47143f9871f0f3601b402a808d0b1a0a0c0e284a90f72126202ac22b00b600041c4858b0b5a47143fa86af0fde478c3f9879b0eb61224329805480db03cc2d691c50fea1abc3f791e30fe61e6c3ad84890ca601b4115805b0002162c1c480558b26077c25781a1097259049f9958700aa14241d9802f06d21814142813d010615c4075406d891205042c980f30b5a47143f791670fe61e6c0e68103042a01b42bd83c9027601d40e284fa808f03c40238e210bd5050631a81bf0cbe053c17b85470bd604a2079c01301e504ee3f887f30b5a194c1768161091e111a081c4cf0a72010c1bf8103038e13c2036c57b00da0b5206fc0df01c60adc073413980b60002085c10b06be570407a40e580d201c4072805f0c96070456940ab898600d2005c00b015500de00580368267002c0bf413180161862079c00b01e501e60058078825f002c0bc412d8016325a095c00b0f9904a6005891a824f002c42941258016248a08fc00b03e1047600585a4822f002c38941158016260a089c00b12fd043e00588c0821b002c430410b80162a6a084c00b0ab1041e0058c02820b002c5a541018016226207fc00b112903f60058c2e81f7002c64140f980162e6207bc00b165503d60058c2481e3002c27340ef801630da076c00b121d039e0058ba281c7002c59f40df80162fd206ec00b1911036e00584a681b3002c24540d7801611da069c00b08e10346005846a819f002c22440cd801610b2062c00b07dd030e0058b8c8183002c5d740bf80162dd205ec00b14f102e60058ab4816f002c56540b380162b02058c00b187d02a60058cac814f002c64840a580162d1a051c00b197d027e0058baa802b0054201409d85d60164155409b84de009a049c281038a01a2044c69b000d021e003802985fe06fc0144081a34e1ada03ac51905060f72039c3f9037501b61088215076901ae54785b480cb04740b482f305e22daa030c0610d1d018e0318532806b00d413e406389b612a2027c50709e614c40ad83f30c5a0c0c081404d8c462e1a021c05d06bd00ee261846c806b0464199402f87ee06a42668674803f0e1c2d785890ca2589c385808308e9006e84484c3000253941fb908480330064000800b001210b40bc801b08e2116423d94e5003e001a015c5c70121007e0df801f044613341c483f70cae152c11687850f22)) (q (ReplayFast.packedGroup 6 0x2c1a580a68017002c0078003000a00241a5800d2aa202e2006c005001e0024001834b018500263108623013d000e007800b00062bac08080ff000a12c413387e50fba1f9c3b2879b242a1abc09180f6800b0014003869b00121f943cd8007000a00041fb800f0b120d6400184b50042023c28687e70d5e1f7432e81bf0016007c9e081ed082e12ec31a8517022e539408584c9070a401c823861f2d1603a4282813d07290026005800f000a001c1ac811d18b60d1c00884b500010016001800b001e038c05b80e72aa2028a001c009012a002c007811d0b1200343118c5b0fca1f8c3ee87170e5a45dc00b80b701de4c3c10882a700060e6c01281db0145000e005800f0012005c05b8589012a04740068c5b0fca1e6c06e81c505120fcc2d787dd22ee03bc9878005022a001c0df80030906094c00094e52ae239246c584f9026e006a00bc0950016003c08e800d18b61f7412987e50eca485400b84b10016003c05c809501ea0e3c0534017896216242d783f3007e0e2c04584cd07d204dc24a400d80120254005800f023a162405e810f01ce030c25885af07e600fc1c5848d0116133445f80d50ec21e3c09e828704f20f8a004c0090007002c0078007000612c425a80010022003434d80b680231a6c073400d801e002c04a8007000612d4000811d18b61a6c002c4b1026607740514003812a002c007811d0b1219b43ee921522ee000c002813f001a514407380ef261e02da002c007037e000c093800b001e03c40d980ad000a005c05e810d0166004405c4017802e000c04a800b001e04742c4866d0fce1abc3f2871704225a7400e83f300361b5a00ec00f01860774053401b8b1219b43f2879b0eca003c2d783f30d2207141f481d104160dbc1c5813d022648ba00bc095001e03b405f80fd002203d2001c4bb000e054400180c728dd000e001802b062644a2006c11d016603f498780f880070254005800f023a000c0378589001a000425a866d0fca1e6c00b828101260254005800f01ea030c05c81c9014d005e04a800f023a016448894e501e2318a006c00300de005c14c800c802f2444006c4c300f1000e03780950016003c08e86370906003400383190006130c0248aad015601ec9ee846c8007001c2418017012a002c007811d001a0c64b0d844100de1624000812f07ee19b43f2875b0f36539400d8cf318c6007486383f9027a06ec03d820b06de000c7c44017812a002c007811d0c8e0032005c00722ba0bfc00780170256008c14881e1071a014c99786470c9218fc8ae800b0b12003c04f80a901620bbc20a8077010200e2011c017000e45740168589001e008604f802701620af40524017827200b498387e50eb60bfc2c483f7002e15741d98099022e04b414893dd2b89007e2c4800f0a62041406082bd020d005e00f802d260e1f94310858904720fdc1cd87e30e5a1d6c003915d0016003c07d80f5002e049406180dd05de510ca8e401f805a4c1c3f2879b2c820a043108589047215143ee92150eb61434003915d00160bfc328800f005e450404c801f19de03f48ea80ee802f18dc25d848306ea4bd49fc8182801700b400b8589001e021c33387e50fba1d6c90a800b2642000442f92b9022a091c06e400b802e162433387dd2292485403380870b12003c02d80012572037c00540178c42188c04f800f8b5a005c0078023005200b401880210c52310c26982b50fe61fc43fa85fb0f361dc4357804b00b622bc00083f70cde4fccb2082430a09008601880230042005c5c74031801e00a401680230042005c31182b50062004c61382fd17c100c60078623005200b415a80230042005c9848be0805b12d409c40298046008400b8007037e00a401684d300622a4c009814f2aca184c0234031805a310c3f786ad0fe61c7c00b8023001e00a400385890e722db404a801305ee053cab2805d05ca2d6c309820f0f720a0c2bb8265173900b60148007004600840078017184e2adc04a801300ba075c5c740298042008c00b800f0b120b3415585ad0052188c18e8ab718b6077464f402980460b3400b82ab0042003c2d688f5171e29c431481451735008e0448001001e12d42d68007037e008c02c82812c821e6c01884068047001c1fb800f096a0bac43996f50fca1f9c3ad879b0d5e4fcc01885090a0a04f41b7847f24d201ca010c0090042001c00b80230026269c5dd830b0085008e00480170046587ca0f8bd6804700240118001001e12d400b87ef0d5a1ae41928b9a804700840048483082a130c9b78437049a046419c803d000e1a4c00780170b5a0aac05d8023134e0282011c00f002e2eec021866310b1008604a8009004200049908023061e005c18c82ab0019008e24180290992001c04a802100024c8400b80490012003c2d6802d04ea080c011803303ea02aa011c1eb0c6e14a419e80231a0100ce562853101420c1c5f7402d8052001c01080010c6e06ac01693dd007500b602480aa8053001c0df80210002012424184c3049a00d41a985a127ba5452011c0410e05008600485ad00461e6c1bd80208047003c25a80170fca101c95984d5009900861cd94e5000e06fc04a8009002e1d943cd93f30a7a008418f864900461834b02864f18c61c0c49482ab0852074a011c649001e12d404a80090c6e162400b84c900f6) (q (ReplayFast.packedGroup 4 0x192c00080050006120c322806900be21540da40058976000c24180f0800700040428069000e06fc002800b0986047c0048637048a241c0018189063d00260058007037e0024006886f02e204a2006c007037e0034384800b0986047c00a80e10369003600381bf001203c2005c007037e0024552800b25ca03c2005c001000e06fc0048aa515a60014042837901e218dc20a824500a60184483400989764bd40f68ad306f24fb2002c001037e01a417b831e800710ec08f843e8003000c0078001019a0d6400780030002033404480188003000c00780c50016033c000805b00310006001800f018a001400580cf0c4a002406b850d0eaa036c00082a511e5002e001800f0012035c2078655000a18942c3850d0456076c00580d3012a004c06d80d9006e2b3c31882a5041e1c5438e860b0f6a08eca8886e92725002e002800f00060b3415382ed0032130c005872d0515002e1768211000a076c24480090b0e1c5439d823f261e026409f8007037e04a4437818e80130014001800f0012002c06980c5054e016c2618483082a4dbc067811d25ca044419780508017001c17b80092862258c2628483008900260028003001e006404a801305ee036c06c800722ba053c06780370a8e083c2d580d0800b000c00781088007003c00280090006) (ReplayFast.packedGroup 1 0x80710002001c002800309061914034864b01ca215405a81b503da03c2002c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31772 : (runProg 6 (evenMask 217) (s31772,get4 s31772 0) p31772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h90 h92 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31772 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3971,Z7471,(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R (R Z4962 u15 15) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5501 u91 91),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2921 57),Z6542,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4220,(R Z7632 u64 64),(R u1 Z180 1)⟩,⟨Z1182,(R Z5093 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2270 106),(R Z5723 u103 103),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3234 u64 64),Z6716,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4400 u114 114),Z7797,(R u65 Z421 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5220 u91 91),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2469 48),Z6022,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z693 78),Z4646,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1863 68),(R Z5359 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3735,Z7224,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4108 u15 15),Z7494,(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z5001 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R Z5538 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z6592 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4260 u90 90),(R Z7677 u64 64),(R Z254 u14 14)⟩,⟨(R Z1231 u84 84),Z5130,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2336,Z5791,Z2336,Z2336⟩,⟨(R u96 Z3305 96),Z6796,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4491 u114 114),Z7833,(R Z515 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5260 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6098 u64 64),Z2613,Z2613⟩,⟨Z3545,(R Z7021 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z738,Z4708,Z738,Z738⟩,⟨Z1931,(R Z5395 u90 90),Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z6350,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3784,Z7287,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R Z7545 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,(R Z5035 u15 15),Z1113,Z1113⟩,⟨Z2189,Z5577,Z2189,Z2189⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6644,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4309 u90 90),(R Z7747 u64 64),(R Z332 u103 103)⟩,⟨(R Z1311 u28 28),Z5164,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u106 Z2391 106),Z5828,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨Z619,(R Z4534 u103 103),Z619,Z619⟩,⟨Z1776,(R Z5298 u114 114),Z1776,Z1776⟩,⟨Z2672,Z6162,Z2672,Z2672⟩,⟨Z3611,(R Z7081 u64 64),Z3611,Z3611⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4915 u15 15) u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1963,(R Z5427 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2834 117),(R Z6400 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3827,Z7385,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4185,(R Z7596 u64 64),(R u4 Z147 4)⟩,⟨Z1143,Z5068,Z1143,Z1143⟩,⟨Z2225,Z5679,Z2225,Z2225⟩,⟨Z3158,(R Z6672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z367 68),(R Z4354 u91 91),(R Z7770 u95 95),(R u68 Z367 68)⟩,⟨(R Z1495 u95 95),(R Z5194 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2440,Z5954,Z2440,Z2440⟩,⟨Z3422,(R Z6916 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z641,Z4604,Z641,Z641⟩,⟨(R u4 Z1827 4),(R (R Z5323 u90 90) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R Z6230 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3682,Z7146,Z3682,Z3682⟩⟩,⟨⟨Z888,(R (R (R Z4937 u15 15) u90 90) u91 91),Z888,Z888⟩,⟨Z1995,(R Z5473 u91 91),Z1995,Z1995⟩,⟨Z2902,Z6456,Z2902,Z2902⟩,⟨Z3875,Z7431,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4058 u15 15) u90 90),Z7476,(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R (R Z4968 u15 15) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5508 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2928 57),Z6554,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4234,Z7648,(R u1 Z192 1)⟩,⟨Z1198,(R Z5100 u91 91),Z1198,Z1198⟩,⟨Z2295,(R Z5731 u103 103),Z2295,Z2295⟩,⟨(R Z3259 u95 95),Z6742,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R Z7807 u64 64),(R u65 Z428 65)⟩,⟨Z1568,Z5226,Z1568,Z1568⟩,⟨(R (R u48 Z2478 48) u64 64),Z6034,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3498,(R Z6992 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z697 78),(R Z4676 u114 114),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u53 Z1879 53),(R (R Z5369 u90 90) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z6322,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3741,Z7251,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4116 u15 15),Z7506,(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z5008 u15 15) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2164 106),Z5554,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),Z6602,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4272 u90 90) u103 103),(R Z7681 u64 64),(R u78 Z274 78)⟩,⟨(R u57 Z1244 57),Z5137,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2346,(R Z5802 u114 114),Z2346,Z2346⟩,⟨Z3323,(R Z6809 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4499,(R Z7839 u64 64),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1698 65),(R Z5266 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6110,Z2639,Z2639⟩,⟨Z3550,Z7028,Z3550,Z3550⟩⟩,⟨⟨Z746,Z4719,Z746,Z746⟩,⟨Z1939,(R (R Z5406 u90 90) u114 114),Z1939,Z1939⟩,⟨Z2806,(R Z6365 u95 95),Z2806,Z2806⟩,⟨Z3794,Z7304,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4154,Z7554,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R (R Z5046 u15 15) u114 114),Z1124,Z1124⟩,⟨Z2196,Z5583,Z2196,Z2196⟩,⟨(R u124 (R u92 Z3097 92) 124),Z6653,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4315 u91 91),Z7755,(R u4 Z339 4)⟩,⟨(R Z1364 u28 28),Z5170,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3382,(R Z6873 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4540 u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1789,Z5305,Z1789,Z1789⟩,⟨(R Z2691 u60 60),Z6174,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3633,(R Z7098 u95 95),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4921 u15 15) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z5445 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2847 117),(R Z6416 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3833,(R Z7397 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4190 u90 90),Z7606,(R u4 Z155 4)⟩,⟨Z1155,(R (R Z5073 u90 90) u91 91),Z1155,Z1155⟩,⟨Z2234,(R Z5694 u114 114),Z2234,Z2234⟩,⟨(R Z3180 u64 64),Z6682,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4364 u91 91),(R Z7782 u95 95),(R u68 Z377 68)⟩,⟨(R Z1499 u95 95),(R Z5200 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2449 u103 103) u112 112),Z5970,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z681 78),Z4618,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u4 Z1834 4),(R (R Z5329 u90 90) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6242,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3689,Z7160,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4944 u15 15) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2001,(R Z5479 u91 91),Z2001,Z2001⟩,⟨Z2906,Z6470,Z2906,Z2906⟩,⟨Z3879,Z7447,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4076 u15 15),(R Z7482 u64 64),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R Z4975 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2100 57),(R Z5526 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),(R Z6568 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4246,(R (R Z7659 u64 64) u95 95),(R u65 Z212 65)⟩,⟨(R u96 Z1210 96),Z5106,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2316,(R (R Z5742 u103 103) u114 114),Z2316,Z2316⟩,⟨(R u124 Z3291 124),(R Z6763 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z440,Z4418,Z7820,Z440⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5231,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6066 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3505,(R Z7006 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z701 78),(R Z4686 u114 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u117 Z1903 117),(R (R Z5384 u90 90) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z6330,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3761,(R Z7262 u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u15 15),Z7523,(R u65 Z32 65)⟩,⟨Z1087,(R (R Z5023 u15 15) u114 114),Z1087,Z1087⟩,⟨(R u106 Z2175 106),Z5561,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3015 57),Z6618,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4282 u90 90),(R Z7687 u64 64),(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5144 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2351 48),Z5809,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z6824,Z3341,Z3341⟩⟩,⟨⟨(R Z545 u91 91),Z4510,(R Z7845 u64 64),(R Z545 u91 91)⟩,⟨(R Z1734 u42 42),Z5280,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6130,Z2659,Z2659⟩,⟨Z3570,(R Z7035 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R Z754 u95 95),Z4732,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1947,(R Z5413 u90 90),Z1947,Z1947⟩,⟨(R u53 Z2810 53),Z6377,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3801,(R Z7331 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4167 u114 114),Z7568,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R Z5052 u15 15),Z1128,Z1128⟩,⟨Z2210,(R (R Z5657 u103 103) u114 114),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6658,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4328 u91 91) u103 103),Z7759,(R u4 Z346 4)⟩,⟨Z1455,(R Z5181 u114 114),Z1455,Z1455⟩,⟨(R u48 Z2406 48),(R Z5858 u114 114),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z629 78),(R Z4548 u103 103),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1813 u103 103),Z5312,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2709 124),Z6202,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3642,Z7113,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4926 u15 15) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1973,(R Z5450 u91 91),Z1973,Z1973⟩,⟨(R Z2880 u64 64),Z6430,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3840,Z7411,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4197,Z7620,(R u68 Z160 68)⟩,⟨Z1167,(R Z5080 u90 90),Z1167,Z1167⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R Z3205 u122 122),Z6694,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z387,Z4376,(R (R Z7786 u64 64) u95 95),Z387⟩,⟨Z1509,(R Z5206 u90 90),Z1509,Z1509⟩,⟨(R u48 Z2455 48),Z5990,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3445,Z6957,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z685 78),Z4630,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u68 Z1848 68),(R Z5336 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6270,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3719,(R Z7172 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z938,(R (R Z4951 u15 15) u90 90),Z938,Z938⟩,⟨Z2033,(R Z5484 u91 91),Z2033,Z2033⟩,⟨Z2910,Z6482,Z2910,Z2910⟩,⟨Z3883,Z7451,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4100 u15 15) u114 114),(R Z7487 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z4993 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5531,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),(R Z6578 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,Z4251,(R Z7672 u64 64),Z228⟩,⟨Z1218,Z5113,Z1218,Z1218⟩,⟨Z2322,(R Z5748 u103 103),Z2322,Z2322⟩,⟨(R u124 (R u96 Z3297 96) 124),Z6787,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4478,Z7827,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 (R u92 Z1650 92) 96),Z5249,(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨Z2576,Z6078,Z2576,Z2576⟩,⟨Z3534,Z7010,Z3534,Z3534⟩⟩,⟨⟨Z732,Z4695,Z732,Z732⟩,⟨(R u117 Z1917 117),(R Z5389 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),Z6340,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3776,(R Z7277 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4126 u90 90),(R Z7533 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z5028 u15 15),Z1098,Z1098⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5572 u114 114),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z3036 121),Z6630,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z321,(R Z4294 u90 90),(R Z7737 u95 95),Z321⟩,⟨Z1296,(R Z5159 u114 114),Z1296,Z1296⟩,⟨(R u106 Z2380 106),(R Z5823 u114 114),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3355,(R Z6847 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z557 4),(R Z4520 u103 103),(R Z7851 u64 64),(R u4 Z557 4)⟩,⟨(R u106 Z1749 106),(R Z5286 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,Z6146,Z2663,Z2663⟩,⟨Z3591,(R Z7052 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4907 u15 15),Z758,Z758⟩,⟨Z1954,(R (R Z5420 u91 91) u103 103),Z1954,Z1954⟩,⟨(R u53 Z2820 53),Z6386,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3808,(R Z7361 u64 64),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4172,Z7575,(R u4 Z143 4)⟩,⟨Z1134,Z5059,Z1134,Z1134⟩,⟨Z2219,Z5672,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6664,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4340 u91 91),Z7763,(R u4 Z353 4)⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨Z2413,Z5865,Z2413,Z2413⟩,⟨Z3415,Z6910,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z634 78),Z4592,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1817 u103 103),(R (R Z5318 u90 90) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2725 53),Z6218,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7136 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z879,(R Z4932 u15 15),Z879,Z879⟩,⟨Z1982,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1982,Z1982⟩,⟨Z2897,(R Z6446 u64 64),Z2897,Z2897⟩,⟨Z3866,Z7424,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4206,Z7627,(R u68 Z170 68)⟩,⟨Z1178,(R Z5087 u90 90),Z1178,Z1178⟩,⟨Z2242,(R Z5717 u103 103),Z2242,Z2242⟩,⟨(R Z3209 u122 122),(R Z6706 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u1 Z396 1),Z4388,(R Z7791 u95 95),(R u1 Z396 1)⟩,⟨(R u96 Z1530 96),(R Z5213 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2461 48),Z6006,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3471,Z6968,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z689 78),Z4642,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1857 68),(R Z5354 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6290 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3727,(R Z7201 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4957 u15 15) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2046,(R (R Z5495 u91 91) u114 114),Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z6491 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3915 u91 91),(R Z7457 u95 95),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4052 u15 15),(R Z7473 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R (R Z4964 u15 15) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5502 u91 91),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2922 57),Z6545,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4222,(R Z7643 u95 95),(R u1 Z181 1)⟩,⟨Z1186,(R Z5094 u91 91),Z1186,Z1186⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z5724 u103 103),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3235 u64 64),Z6725,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4404,Z7800,(R u65 Z422 65)⟩,⟨(R u78 Z1546 78),(R Z5221 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2472 48),(R Z6026 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3491,Z6979,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z694 78),Z4647,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u68 Z1864 68),(R Z5361 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6310,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3737,(R Z7226 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4113 u15 15),Z7495,(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z5003 u15 15) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2126 121),(R Z5540 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z6594 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4266 u90 90),Z7678,(R u78 Z263 78)⟩,⟨Z1235,(R Z5132 u114 114),Z1235,Z1235⟩,⟨Z2342,Z5792,Z2342,Z2342⟩,⟨(R u124 (R u96 Z3308 96) 124),Z6800,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨Z517,Z4494,Z7834,Z517⟩,⟨(R u1 Z1677 1),(R (R Z5262 u103 103) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,(R Z6100 u64 64),Z2623,Z2623⟩,⟨Z3546,Z7023,Z3546,Z3546⟩⟩,⟨⟨Z740,Z4714,Z740,Z740⟩,⟨Z1933,(R Z5396 u90 90),Z1933,Z1933⟩,⟨(R u117 Z2788 117),Z6351,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3786,(R Z7289 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4142,Z7546,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R (R Z5042 u15 15) u114 114),Z1114,Z1114⟩,⟨Z2191,Z5579,Z2191,Z2191⟩,⟨(R u124 (R u92 Z3088 92) 124),Z6646,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4310 u90 90),Z7751,(R Z333 u103 103)⟩,⟨Z1313,(R Z5166 u114 114),Z1313,Z1313⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5830,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4536 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1782,(R Z5299 u114 114),Z1782,Z1782⟩,⟨Z2678,(R Z6166 u64 64),Z2678,Z2678⟩,⟨Z3613,Z7087,Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4917 u15 15),Z811,Z811⟩,⟨Z1964,(R Z5429 u91 91),Z1964,Z1964⟩,⟨(R u117 Z2836 117),Z6402,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3828,(R Z7387 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4186,(R Z7597 u95 95),(R u4 Z152 4)⟩,⟨Z1146,Z5069,Z1146,Z1146⟩,⟨Z2228,(R Z5681 u114 114),Z2228,Z2228⟩,⟨Z3175,Z6674,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z371 68),(R Z4355 u91 91),(R (R Z7775 u64 64) u95 95),(R u68 Z371 68)⟩,⟨(R Z1496 u95 95),(R Z5196 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2443,Z5958,Z2443,Z2443⟩,⟨Z3424,(R Z6931 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z651,Z4606,Z651,Z651⟩,⟨(R u4 Z1828 4),(R (R Z5325 u90 90) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z6232 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3683,(R Z7151 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4938 u15 15) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1998,(R (R Z5475 u91 91) u114 114),Z1998,Z1998⟩,⟨Z2903,(R Z6458 u95 95),Z2903,Z2903⟩,⟨Z3876,Z7432,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4060 u15 15) u90 90),(R Z7478 u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z4971 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2082 u112 112),(R Z5521 u103 103),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2929 57),Z6558,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4236,Z7650,(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R Z5101 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2299,(R (R Z5738 u103 103) u114 114),Z2299,Z2299⟩,⟨(R Z3260 u95 95),Z6745,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,Z7809,(R u65 Z430 65)⟩,⟨Z1571,Z5227,Z1571,Z1571⟩,⟨(R (R u48 Z2479 48) u64 64),Z6042,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3500,Z6995,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z698 78),(R Z4678 u114 114),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u53 Z1885 53),(R (R Z5371 u90 90) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z6325,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3756,Z7254,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4117 u15 15),Z7507,(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5010 u15 15) u103 103),Z1076,Z1076⟩,⟨(R u106 Z2166 106),Z5555,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3012 57),Z6606,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z277,(R Z4278 u90 90),Z7682,Z277⟩,⟨(R u57 Z1245 57),(R Z5140 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2347,(R Z5803 u114 114),Z2347,Z2347⟩,⟨Z3325,Z6815,Z3325,Z3325⟩⟩,⟨⟨(R Z541 u76 76),Z4506,(R Z7841 u64 64),(R Z541 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5267 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6114,Z2645,Z2645⟩,⟨Z3551,(R Z7030 u64 64),Z3551,Z3551⟩⟩,⟨⟨Z749,Z4720,Z749,Z749⟩,⟨Z1942,(R (R Z5407 u90 90) u114 114),Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R Z6366 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3795,Z7317,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4156,(R Z7556 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5047 u15 15),Z1125,Z1125⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6654,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4322 u91 91),Z7756,(R u4 Z340 4)⟩,⟨Z1367,Z5171,Z1367,Z1367⟩,⟨(R u48 Z2402 48),(R Z5853 u114 114),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z6874,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z626 78),(R Z4545 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1793,Z5306,Z1793,Z1793⟩,⟨(R Z2692 u60 60),Z6178,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3635,Z7104,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4922 u15 15) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R Z5446 u91 91),Z1969,Z1969⟩,⟨(R Z2857 u103 103),Z6418,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3835,Z7399,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4194 u91 91),Z7609,(R u4 Z157 4)⟩,⟨Z1158,(R Z5076 u90 90),Z1158,Z1158⟩,⟨Z2235,(R Z5696 u114 114),Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R Z6686 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4366 u91 91),(R Z7783 u95 95),(R u68 Z378 68)⟩,⟨Z1500,(R (R Z5202 u90 90) u114 114),Z1500,Z1500⟩,⟨(R Z2450 u112 112),Z5974,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3430,(R Z6945 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z682 78),Z4620,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1836 4),(R Z5331 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6254,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3690,(R Z7162 u64 64),Z3690,Z3690⟩⟩,⟨⟨Z917,(R (R (R Z4946 u15 15) u90 90) u114 114),Z917,Z917⟩,⟨Z2003,(R Z5480 u91 91),Z2003,Z2003⟩,⟨Z2907,Z6471,Z2907,Z2907⟩,⟨Z3880,Z7448,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4080 u15 15) u103 103),Z7483,(R u1 Z15 1)⟩,⟨(R u53 Z1036 53),(R Z4977 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2102 57),Z5527,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),(R Z6570 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4248,Z7661,(R u65 Z213 65)⟩,⟨Z1212,Z5107,Z1212,Z1212⟩,⟨Z2318,(R Z5743 u103 103),Z2318,Z2318⟩,⟨Z3292,Z6776,Z3292,Z3292⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4419,(R Z7822 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u92 Z1645 92) 96),Z5233,(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6070,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z7007 u95 95),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z702 78),(R Z4688 u114 114),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u117 Z1905 117),(R Z5385 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),Z6332,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3762,(R (R Z7264 u64 64) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4122,Z7526,(R u65 Z33 65)⟩,⟨Z1088,(R Z5024 u15 15),Z1088,Z1088⟩,⟨(R u106 Z2177 106),Z5562,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6622,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z304,(R Z4284 u90 90),(R Z7733 u95 95),Z304⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5146 u103 103),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2356,Z5812,Z2356,Z2356⟩,⟨Z3351,(R Z6828 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z548 4),Z4511,(R Z7847 u64 64),(R u4 Z548 4)⟩,⟨(R Z1736 u42 42),Z5281,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,Z6138,Z2660,Z2660⟩,⟨Z3575,(R Z7036 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z755 u95 95),(R Z4904 u15 15),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1948,(R Z5414 u90 90),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z6378,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3803,Z7333,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4168 u114 114),(R Z7569 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R Z5053 u15 15),Z1129,Z1129⟩,⟨Z2212,(R Z5658 u103 103),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6661,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4334 u91 91),Z7760,(R u4 Z347 4)⟩,⟨Z1461,(R Z5182 u114 114),Z1461,Z1461⟩,⟨(R u48 Z2407 48),(R Z5859 u114 114),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z631 78),(R Z4550 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1814 u103 103),(R (R Z5313 u90 90) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2715 u84 84) u114 114),Z6206,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z3644,(R Z7117 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z4928 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R Z5452 u91 91),Z1974,Z1974⟩,⟨(R Z2881 u64 64),Z6434,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3841,Z7417,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4198,(R Z7622 u64 64),(R u68 Z163 68)⟩,⟨Z1174,(R (R Z5082 u90 90) u114 114),Z1174,Z1174⟩,⟨Z2239,Z5703,Z2239,Z2239⟩,⟨(R Z3206 u122 122),(R Z6698 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4378 u103 103),(R Z7787 u95 95),(R u1 Z389 1)⟩,⟨Z1518,(R Z5207 u90 90),Z1518,Z1518⟩,⟨(R u48 Z2456 48),(R Z5994 u95 95),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3446,(R Z6958 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z686 78),Z4632,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1851 68),(R Z5338 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6274,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3721,Z7185,Z3721,Z3721⟩⟩,⟨⟨Z940,(R (R Z4952 u15 15) u91 91),Z940,Z940⟩,⟨(R u48 Z2038 48),(R Z5486 u91 91),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2911,Z6486,Z2911,Z2911⟩,⟨Z3884,(R Z7452 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4104 u15 15),(R Z7488 u64 64),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z4994 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5534 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6582 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4252,Z7673,(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),Z5114,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2325,(R Z5749 u103 103),Z2325,Z2325⟩,⟨(R u96 Z3299 96),Z6789,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z493,Z4482,(R Z7829 u64 64),Z493⟩,⟨(R u96 (R u92 Z1651 92) 96),Z5256,(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,⟨Z2581,Z6082,Z2581,Z2581⟩,⟨Z3538,Z7013,Z3538,Z3538⟩⟩,⟨⟨Z733,Z4702,Z733,Z733⟩,⟨Z1924,(R (R Z5391 u90 90) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6342,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3778,Z7280,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4129 u91 91),(R Z7536 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1099,(R (R Z5030 u15 15) u114 114),Z1099,Z1099⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5573 u114 114),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3037 121),Z6634,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z328,(R Z4296 u90 90),(R Z7738 u95 95),Z328⟩,⟨Z1305,Z5160,Z1305,Z1305⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5824 u114 114),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3357,(R Z6850 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z561 4),(R Z4522 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1761 u114 114),Z5288,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,Z6150,Z2665,Z2665⟩,⟨Z3593,Z7065,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4909 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1957,(R Z5423 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z6390,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,(R Z7367 u95 95),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4174,(R Z7577 u64 64),(R u4 Z144 4)⟩,⟨Z1135,Z5064,Z1135,Z1135⟩,⟨Z2220,(R Z5674 u114 114),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6666,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4346 u91 91) u114 114),(R Z7765 u64 64),(R u68 Z361 68)⟩,⟨Z1472,Z5188,Z1472,Z1472⟩,⟨Z2415,Z5868,Z2415,Z2415⟩,⟨Z3417,Z6911,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z635 78),(R Z4598 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1818,(R (R Z5319 u90 90) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6222,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,(R Z7139 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z882,(R Z4933 u15 15),Z882,Z882⟩,⟨Z1984,(R (R Z5459 u91 91) u103 103),Z1984,Z1984⟩,⟨Z2898,(R Z6447 u64 64),Z2898,Z2898⟩,⟨Z3868,Z7428,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R Z4210 u103 103),(R Z7629 u64 64),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R Z1179 u95 95),(R Z5088 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u48 Z2247 48),(R (R Z5719 u103 103) u114 114),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R Z6708 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z4390,(R (R Z7793 u64 64) u95 95),(R u1 Z398 1)⟩,⟨(R u78 Z1534 78),(R Z5214 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2463 48),Z6010,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3472,Z6969,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z690 78),Z4643,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1859 68),(R Z5355 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z6292 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3729,Z7209,Z3729,Z3729⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z4958 u15 15) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u48 Z2050 48),(R (R Z5497 u91 91) u114 114),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2917 57),(R Z6492 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z3931 u103 103),(R Z7458 u95 95),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4056 u15 15),Z7474,(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R (R Z4965 u15 15) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2079 u103 103),(R Z5504 u91 91),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2926 57),Z6546,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4224,Z7646,(R u1 Z182 1)⟩,⟨Z1189,(R (R Z5096 u91 91) u114 114),Z1189,Z1189⟩,⟨(R u124 Z2276 124),(R (R Z5726 u103 103) u114 114),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3237,(R Z6730 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z424 65),Z4406,Z7805,(R u65 Z424 65)⟩,⟨Z1564,Z5223,Z1564,Z1564⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6028 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3493,Z6980,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z695 78),Z4648,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1871,(R Z5362 u90 90),Z1871,Z1871⟩,⟨Z2753,(R Z6314 u95 95),Z2753,Z2753⟩,⟨Z3738,Z7235,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4114 u15 15),(R Z7500 u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R Z5004 u15 15) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2128 121),(R Z5541 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R (R Z6598 u64 64) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4268 u90 90),Z7679,(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),Z5133,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,Z5794,Z2344,Z2344⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩,⟨⟨(R Z518 u15 15),Z4496,(R Z7836 u64 64),(R Z518 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5263 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6102,Z2634,Z2634⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩,⟨⟨Z742,Z4716,Z742,Z742⟩,⟨Z1935,(R (R Z5403 u90 90) u114 114),Z1935,Z1935⟩,⟨(R u117 Z2789 117),Z6362,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3787,Z7290,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4143,Z7549,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R (R Z5043 u15 15) u114 114),Z1116,Z1116⟩,⟨Z2193,Z5580,Z2193,Z2193⟩,⟨(R u124 Z3095 124),(R Z6650 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z334,(R Z4312 u90 90),(R Z7753 u64 64),Z334⟩,⟨Z1358,Z5167,Z1358,Z1358⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5833,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3376,(R Z6868 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4538 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1787,(R Z5301 u114 114),Z1787,Z1787⟩,⟨Z2679,(R Z6168 u64 64),Z2679,Z2679⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z4919 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,(R Z5430 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z6410,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3829,Z7389,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4187,(R Z7602 u95 95),(R u4 Z153 4)⟩,⟨Z1151,Z5071,Z1151,Z1151⟩,⟨Z2230,Z5685,Z2230,Z2230⟩,⟨Z3176,Z6678,Z3176,Z3176⟩⟩,⟨⟨(R u68 Z372 68),(R Z4356 u91 91),(R Z7779 u95 95),(R u68 Z372 68)⟩,⟨(R Z1497 u95 95),(R (R Z5197 u90 90) u103 103),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2446,Z5962,Z2446,Z2446⟩,⟨Z3425,Z6933,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z679 78),Z4614,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1831 4),(R (R Z5326 u90 90) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6234,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,Z7152,Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4940 u15 15) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1999,(R Z5476 u91 91),Z1999,Z1999⟩,⟨Z2904,Z6462,Z2904,Z2904⟩,⟨Z3877,(R Z7433 u64 64),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4064 u15 15) u91 91),Z7479,(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4973 u15 15) u114 114),Z1023,Z1023⟩,⟨Z2083,Z5523,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6562,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4238,(R Z7651 u64 64),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),Z5103,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2302,(R (R Z5739 u103 103) u114 114),Z2302,Z2302⟩,⟨(R Z3261 u95 95),(R Z6747 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u65 Z431 65),Z4416,Z7812,(R u65 Z431 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5229 u114 114),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6050,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,Z6999,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z699 78),(R Z4679 u114 114),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u53 Z1888 53),(R (R Z5372 u90 90) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z6326,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3758,(R Z7256 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u15 15),(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5011 u15 15) u103 103),Z1079,Z1079⟩,⟨(R u106 Z2169 106),Z5557,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3013 57),Z6610,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z281,(R Z4280 u90 90),(R Z7684 u64 64),Z281⟩,⟨(R u57 Z1248 57),(R (R Z5142 u103 103) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2348,(R Z5806 u114 114),Z2348,Z2348⟩,⟨Z3331,(R Z6817 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4508,(R Z7842 u64 64),(R (R Z543 u76 76) u91 91)⟩,⟨Z1706,Z5277,Z1706,Z1706⟩,⟨Z2649,Z6118,Z2649,Z2649⟩,⟨Z3566,Z7031,Z3566,Z3566⟩⟩,⟨⟨(R Z752 u95 95),Z4729,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1945,(R Z5408 u90 90),Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6370,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3799,Z7322,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4158,Z7558,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R Z5049 u15 15),Z1126,Z1126⟩,⟨Z2204,(R Z5654 u103 103),Z2204,Z2204⟩,⟨(R u124 (R Z3099 u122 122) 124),Z6656,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4326 u91 91) u103 103),Z7757,(R u4 Z341 4)⟩,⟨Z1447,(R Z5178 u114 114),Z1447,Z1447⟩,⟨(R u48 Z2403 48),(R Z5855 u114 114),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z6875,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z627 78),(R Z4546 u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1799,Z5308,Z1799,Z1799⟩,⟨(R u124 Z2697 124),Z6182,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3637,(R Z7106 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),(R Z4923 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1971,(R (R Z5448 u91 91) u114 114),Z1971,Z1971⟩,⟨Z2859,Z6422,Z2859,Z2859⟩,⟨Z3837,Z7405,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4195 u91 91),Z7615,(R u4 Z158 4)⟩,⟨Z1161,(R (R Z5077 u90 90) u103 103),Z1161,Z1161⟩,⟨Z2236,(R Z5697 u114 114),Z2236,Z2236⟩,⟨(R Z3182 u64 64),(R Z6688 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4367 u91 91),(R Z7784 u95 95),(R u68 Z379 68)⟩,⟨Z1505,(R Z5203 u90 90),Z1505,Z1505⟩,⟨(R (R Z2451 u103 103) u112 112),Z5978,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3441,Z6946,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z683 78),(R Z4626 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1837 4),(R Z5332 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6262,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3691,Z7164,Z3691,Z3691⟩⟩,⟨⟨Z928,(R (R Z4948 u15 15) u90 90),Z928,Z928⟩,⟨Z2030,(R (R Z5482 u91 91) u114 114),Z2030,Z2030⟩,⟨Z2908,Z6474,Z2908,Z2908⟩,⟨Z3881,Z7449,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u15 15),(R Z7485 u64 64),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R Z4978 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5528,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6574 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4249,(R Z7666 u64 64),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),(R Z5109 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2319,(R Z5745 u103 103),Z2319,Z2319⟩,⟨(R u96 Z3294 96),Z6779,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z464 u42 42),Z4420,Z7824,(R Z464 u42 42)⟩,⟨(R u96 Z1647 96),Z5234,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R (R Z7008 u64 64) u95 95),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z703 78),(R Z4690 u114 114),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u117 Z1907 117),(R Z5386 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),Z6334,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,Z7269,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4123,Z7527,(R u65 Z34 65)⟩,⟨Z1090,(R Z5025 u15 15),Z1090,Z1090⟩,⟨(R u106 Z2180 106),Z5564,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6626 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z310,(R (R Z4290 u90 90) u114 114),(R Z7735 u95 95),Z310⟩,⟨Z1293,(R Z5147 u103 103),Z1293,Z1293⟩,⟨(R u48 Z2362 48),Z5813,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z6839 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z551 4),Z4512,Z7849,(R u4 Z551 4)⟩,⟨(R Z1738 u42 42),Z5283,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2661,Z6142,Z2661,Z2661⟩,⟨Z3577,Z7047,Z3577,Z3577⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4905 u15 15) u90 90),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1950,(R Z5417 u90 90),Z1950,Z1950⟩,⟨(R u53 Z2818 53),Z6379,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3805,Z7340,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4170,Z7572,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R Z5056 u15 15),Z1130,Z1130⟩,⟨Z2215,(R Z5661 u103 103),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6662,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4336 u91 91),Z7761,(R u4 Z351 4)⟩,⟨Z1469,Z5183,Z1469,Z1469⟩,⟨(R u48 Z2409 48),(R Z5862 u114 114),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z632 78),(R Z4552 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1815,(R (R Z5315 u90 90) u91 91),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6210,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R Z7128 u95 95),Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z4929 u15 15),Z864,Z864⟩,⟨Z1975,(R Z5453 u91 91),Z1975,Z1975⟩,⟨(R Z2883 u64 64),Z6438,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3854,Z7420,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4199,Z7624,(R u68 Z164 68)⟩,⟨(R Z1176 u95 95),(R Z5084 u90 90),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2240,Z5704,Z2240,Z2240⟩,⟨(R Z3207 u122 122),(R Z6700 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u103 103),(R Z7788 u95 95),(R u1 Z392 1)⟩,⟨(R u96 Z1528 96),(R Z5210 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2458 48),Z5998,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3469,Z6961,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z687 78),Z4636,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1853 68),(R Z5339 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6278,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3722,Z7196,Z3722,Z3722⟩⟩,⟨⟨Z956,(R (R Z4954 u15 15) u91 91),Z956,Z956⟩,⟨(R u48 Z2039 48),(R Z5487 u91 91),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2914 57),(R Z6489 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3885,(R Z7455 u95 95),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4106 u15 15),Z7491,(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R Z4996 u15 15) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),(R (R Z5536 u103 103) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R Z6586 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4254 u90 90) u91 91),Z7674,(R Z250 u14 14)⟩,⟨(R u96 Z1223 96),(R Z5127 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2332,(R Z5752 u103 103),Z2332,Z2332⟩,⟨(R u124 Z3301 124),Z6790,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z503,Z4484,(R Z7831 u64 64),Z503⟩,⟨(R u96 Z1652 96),Z5257,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2582,Z6086,Z2582,Z2582⟩,⟨Z3539,(R Z7015 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z735,Z4704,Z735,Z735⟩,⟨Z1928,(R Z5392 u90 90),Z1928,Z1928⟩,⟨(R u117 Z2782 117),(R Z6346 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3780,(R Z7282 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4130 u91 91),(R (R Z7538 u64 64) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z5032 u15 15),Z1100,Z1100⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5575 u114 114),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3039 121),Z6638,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4298 u90 90),(R (R Z7740 u64 64) u95 95),(R Z329 u103 103)⟩,⟨Z1308,Z5161,Z1308,Z1308⟩,⟨(R u78 Z2383 78),(R Z5826 u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,(R Z6853 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z564 4),(R Z4524 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1765,Z5290,Z1765,Z1765⟩,⟨Z2666,Z6154,Z2666,Z2666⟩,⟨Z3594,(R Z7067 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4910 u15 15) u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1961,(R (R Z5425 u91 91) u114 114),Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3823,Z7380,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4175,(R Z7588 u95 95),(R u4 Z145 4)⟩,⟨Z1137,Z5065,Z1137,Z1137⟩,⟨Z2222,Z5676,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4350 u91 91),(R Z7767 u64 64),(R u68 Z365 68)⟩,⟨Z1473,Z5189,Z1473,Z1473⟩,⟨Z2418,Z5871,Z2418,Z2418⟩,⟨Z3418,Z6913,Z3418,Z3418⟩⟩,⟨⟨Z637,(R Z4600 u114 114),Z637,Z637⟩,⟨(R u4 Z1822 4),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6224,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,(R Z7142 u95 95),Z3677,Z3677⟩⟩,⟨⟨Z885,(R Z4935 u15 15),Z885,Z885⟩,⟨Z1986,(R (R Z5460 u91 91) u103 103),Z1986,Z1986⟩,⟨Z2900,(R Z6448 u64 64),Z2900,Z2900⟩,⟨Z3873,Z7429,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z175,(R Z4212 u103 103),Z7630,Z175⟩,⟨(R Z1180 u95 95),(R Z5090 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u48 Z2249 48),(R Z5720 u103 103),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3232 u64 64),(R Z6710 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R (R Z7795 u64 64) u95 95),(R u65 Z415 65)⟩,⟨(R u78 Z1536 78),(R Z5217 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2465 48),Z6014,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3486,(R Z6970 u64 64),Z3486,Z3486⟩⟩,⟨⟨(R u78 Z691 78),Z4644,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u68 Z1860 68),(R (R Z5357 u90 90) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6294,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3732,Z7212,Z3732,Z3732⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4960 u15 15) u91 91) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2053,(R (R Z5498 u91 91) u114 114),Z2053,Z2053⟩,⟨(R u57 Z2918 57),(R Z6534 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3958,(R (R Z7460 u64 64) u95 95),Z3958,Z3958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4057 u15 15) u90 90),Z7475,(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z4967 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5505 u91 91),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2927 57),Z6550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4230 u114 114),Z7647,(R u1 Z186 1)⟩,⟨Z1195,(R Z5098 u91 91),Z1195,Z1195⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z5730 u103 103),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3258,Z6734,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z427 65),Z4407,Z7806,(R u65 Z427 65)⟩,⟨Z1566,(R Z5224 u103 103),Z1566,Z1566⟩,⟨(R (R u48 Z2477 48) u64 64),Z6030,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3495,(R Z6981 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z696 78),(R Z4674 u114 114),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u53 Z1874 53),(R (R Z5365 u90 90) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z6318,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3739,(R Z7237 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4115 u15 15),Z7502,(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z5007 u15 15) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2163 106),Z5551,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3010 57),(R (R Z6600 u64 64) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4270 u90 90) u103 103),Z7680,(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),Z5136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,Z5795,Z2345,Z2345⟩,⟨Z3319,(R Z6805 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z532,Z4498,Z7837,Z532⟩,⟨(R u65 Z1692 65),(R Z5264 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6106,Z2635,Z2635⟩,⟨Z3548,(R Z7026 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z744,Z4718,Z744,Z744⟩,⟨Z1937,(R (R Z5404 u90 90) u114 114),Z1937,Z1937⟩,⟨(R Z2805 u114 114),Z6364,(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3789,(R Z7291 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4146 u103 103),Z7553,Z88⟩,⟨Z1123,(R (R Z5045 u15 15) u114 114),Z1123,Z1123⟩,⟨Z2194,Z5582,Z2194,Z2194⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z6652 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4314 u91 91),Z7754,(R u4 Z335 4)⟩,⟨(R Z1363 u28 28),Z5168,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u78 Z2394 78),Z5834,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3380,Z6871,Z3380,Z3380⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4539 u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1788,(R Z5302 u114 114),Z1788,Z1788⟩,⟨(R Z2690 u60 60),Z6170,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3632,Z7092,Z3632,Z3632⟩⟩,⟨⟨Z833,(R Z4920 u15 15),Z833,Z833⟩,⟨Z1966,(R (R Z5443 u91 91) u103 103),Z1966,Z1966⟩,⟨(R u117 Z2845 117),(R Z6414 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3830,Z7392,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4188,(R (R Z7604 u64 64) u95 95),(R u4 Z154 4)⟩,⟨Z1153,Z5072,Z1153,Z1153⟩,⟨Z2233,Z5686,Z2233,Z2233⟩,⟨(R Z3179 u64 64),Z6680,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R (R Z7781 u64 64) u95 95),(R u68 Z373 68)⟩,⟨Z1498,(R Z5199 u90 90),Z1498,Z1498⟩,⟨(R (R Z2448 u103 103) u112 112),Z5966,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z680 78),Z4616,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1833 4),(R Z5328 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6238,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,(R Z7157 u64 64),Z3686,Z3686⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4941 u15 15) u90 90) u103 103),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2000,(R Z5477 u91 91),Z2000,Z2000⟩,⟨Z2905,Z6469,Z2905,Z2905⟩,⟨Z3878,(R Z7444 u95 95),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4068 u15 15),Z7480,(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R Z4974 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z5524,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z6566 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4240,(R Z7657 u95 95),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R Z5104 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2313,(R (R Z5741 u103 103) u114 114),Z2313,Z2313⟩,⟨(R Z3263 u95 95),Z6761,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z436,Z4417,Z7819,Z436⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5230,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R Z7000 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z700 78),(R Z4680 u114 114),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u53 Z1891 53),(R Z5382 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),Z6328,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3759,(R Z7259 u95 95),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u15 15),(R Z7522 u95 95),(R u65 Z31 65)⟩,⟨Z1084,(R Z5021 u15 15),Z1084,Z1084⟩,⟨(R u106 Z2173 106),Z5558,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3014 57),Z6614,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4281 u90 90),(R Z7686 u64 64),(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5143 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2350 48),Z5807,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4509,Z7843,(R (R Z544 u76 76) u91 91)⟩,⟨Z1712,(R Z5279 u114 114),Z1712,Z1712⟩,⟨Z2658,Z6122,Z2658,Z2658⟩,⟨Z3568,(R Z7033 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z753,Z4730,Z753,Z753⟩,⟨Z1946,(R Z5411 u90 90),Z1946,Z1946⟩,⟨(R u53 Z2809 53),Z6374,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3800,Z7329,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4166 u114 114),(R Z7563 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R Z5050 u15 15),Z1127,Z1127⟩,⟨Z2207,(R Z5655 u103 103),Z2207,Z2207⟩,⟨Z3105,Z6657,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4327 u91 91) u103 103),(R Z7758 u64 64),(R u4 Z345 4)⟩,⟨Z1450,(R Z5179 u114 114),Z1450,Z1450⟩,⟨(R u48 Z2404 48),(R Z5856 u114 114),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3386,(R Z6877 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z628 78),(R Z4547 u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1805,Z5309,Z1805,Z1805⟩,⟨(R u124 Z2700 124),Z6186,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3641,Z7112,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R Z4925 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,(R Z5449 u91 91),Z1972,Z1972⟩,⟨Z2878,Z6426,Z2878,Z2878⟩,⟨Z3839,Z7408,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4196 u91 91),(R Z7617 u64 64),(R u68 Z159 68)⟩,⟨Z1165,(R Z5079 u90 90),Z1165,Z1165⟩,⟨Z2237,Z5698,Z2237,Z2237⟩,⟨Z3183,Z6690,Z3183,Z3183⟩⟩,⟨⟨Z384,Z4374,(R Z7785 u95 95),Z384⟩,⟨Z1507,(R Z5204 u90 90),Z1507,Z1507⟩,⟨(R (R Z2452 u103 103) u112 112),Z5982,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z684 78),(R Z4628 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u4 Z1838 4),(R (R Z5334 u90 90) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6266,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3718,Z7167,Z3718,Z3718⟩⟩,⟨⟨Z935,(R (R Z4950 u15 15) u90 90),Z935,Z935⟩,⟨(R u48 Z2032 48),(R Z5483 u91 91),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2909,Z6478,Z2909,Z2909⟩,⟨Z3882,Z7450,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u15 15),Z7486,(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R (R Z4991 u15 15) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5530,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6577 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,Z4250,Z7670,Z225⟩,⟨(R u96 Z1217 96),Z5111,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2321,(R Z5746 u103 103),Z2321,Z2321⟩,⟨(R u124 Z3295 124),Z6781,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4472 u103 103),(R Z7826 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5247 u103 103),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6077,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7009,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z704 78),(R Z4692 u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u117 Z1914 117),(R Z5388 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),Z6338,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7275,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4124,(R Z7530 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z5027 u15 15),Z1093,Z1093⟩,⟨(R (R u106 Z2183 106) u122 122),Z5565,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6628 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z315,(R (R Z4292 u90 90) u114 114),(R Z7736 u95 95),Z315⟩,⟨Z1294,Z5157,Z1294,Z1294⟩,⟨(R u106 Z2379 106),Z5816,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3353,Z6843,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z555 4),(R Z4518 u103 103),(R Z7850 u64 64),(R u4 Z555 4)⟩,⟨(R u106 Z1743 106),Z5284,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,Z6145,Z2662,Z2662⟩,⟨Z3589,Z7050,Z3589,Z3589⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4906 u15 15) u91 91),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1951,(R Z5419 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2819 53),Z6382,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z7342 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4171,Z7573,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R Z5058 u91 91),Z1132,Z1132⟩,⟨Z2216,(R Z5662 u103 103),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6663,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4338 u91 91),(R Z7762 u64 64),(R u4 Z352 4)⟩,⟨Z1470,Z5185,Z1470,Z1470⟩,⟨Z2412,Z5864,Z2412,Z2412⟩,⟨Z3413,(R Z6900 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z633 78),Z4590,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1816 u103 103),(R (R (R Z5316 u90 90) u91 91) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,Z7134,Z3651,Z3651⟩⟩,⟨⟨Z875,(R (R Z4931 u15 15) u114 114),Z875,Z875⟩,⟨Z1976,(R (R Z5456 u91 91) u103 103),Z1976,Z1976⟩,⟨Z2895,Z6442,Z2895,Z2895⟩,⟨Z3861,(R Z7422 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4200,(R Z7626 u64 64),(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R Z5086 u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨Z3208,Z6702,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z395 1),(R Z4380 u103 103),(R (R Z7790 u64 64) u95 95),(R u1 Z395 1)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5211 u91 91) u103 103),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2459 48),Z6002,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3470,Z6965,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z688 78),Z4641,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u68 Z1854 68),(R (R Z5352 u90 90) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6286,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3726,Z7199,Z3726,Z3726⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4955 u15 15) u91 91) u103 103),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u48 Z2044 48),(R (R Z5494 u91 91) u114 114),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2915 57),(R Z6490 u64 64),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3886,(R Z7456 u95 95),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4107 u15 15),(R Z7492 u95 95),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R Z5000 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),(R Z5537 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6588 u95 95),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4258 u90 90),Z7675,(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),Z5129,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2334,(R Z5790 u114 114),Z2334,Z2334⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z6792 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4490 u114 114),(R Z7832 u64 64),(R Z514 u15 15)⟩,⟨(R u96 (R Z1656 u95 95) 96),(R Z5259 u103 103),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2585,Z6094,Z2585,Z2585⟩,⟨Z3540,Z7018,Z3540,Z3540⟩⟩,⟨⟨Z736,Z4706,Z736,Z736⟩,⟨Z1929,(R Z5393 u90 90),Z1929,Z1929⟩,⟨(R u117 Z2783 117),(R Z6348 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3783,(R Z7286 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4131 u91 91),Z7540,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z5034 u15 15),Z1101,Z1101⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5576 u114 114),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6642,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4306 u90 90),Z7742,(R Z330 u103 103)⟩,⟨(R Z1310 u28 28),Z5163,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u78 Z2384 78),(R Z5827 u114 114),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,(R (R Z6855 u64 64) u95 95),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4530 u103 103) u114 114),Z599,Z599⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨Z2667,Z6158,Z2667,Z2667⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4913 u15 15),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1962,(R Z5426 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2833 117),(R Z6398 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3826,(R Z7382 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4182,Z7594,(R u4 Z146 4)⟩,⟨Z1141,(R Z5067 u114 114),Z1141,Z1141⟩,⟨Z2224,Z5678,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4352 u91 91),(R Z7768 u64 64),(R u68 Z366 68)⟩,⟨Z1479,Z5192,Z1479,Z1479⟩,⟨Z2439,Z5895,Z2439,Z2439⟩,⟨Z3420,Z6914,Z3420,Z3420⟩⟩,⟨⟨Z639,Z4602,Z639,Z639⟩,⟨(R u4 Z1825 4),(R (R Z5322 u90 90) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6226,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3680,(R (R Z7144 u64 64) u95 95),Z3680,Z3680⟩⟩,⟨⟨Z887,(R Z4936 u15 15),Z887,Z887⟩,⟨Z1990,(R (R Z5462 u91 91) u103 103),Z1990,Z1990⟩,⟨Z2901,Z6454,Z2901,Z2901⟩,⟨Z3874,Z7430,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4218,(R Z7631 u64 64),(R u1 Z176 1)⟩,⟨(R Z1181 u95 95),(R (R Z5091 u91 91) u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5721 u103 103),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3233 u64 64),(R Z6712 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4398 u114 114),(R (R Z7796 u64 64) u95 95),(R u65 Z418 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5218 u91 91),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u48 Z2467 48),Z6018,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,Z6972,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z692 78),Z4645,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1862 68),(R Z5358 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z6298,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3733,Z7221,Z3733,Z3733⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4961 u15 15) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2072,(R Z5499 u91 91),Z2072,Z2072⟩,⟨(R u57 Z2920 57),Z6538,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3959,Z7465,Z3959,Z3959⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31772 ok31772)
