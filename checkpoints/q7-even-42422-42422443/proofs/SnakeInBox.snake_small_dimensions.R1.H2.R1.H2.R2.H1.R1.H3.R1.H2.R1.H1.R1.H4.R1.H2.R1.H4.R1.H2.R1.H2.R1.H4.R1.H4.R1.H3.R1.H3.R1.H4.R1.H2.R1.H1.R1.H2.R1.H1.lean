import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7986667575) (lf 8191210135125922136086) (lf 286725)) (node (lf 12013838499) (lf 1080966172666970117) (lf 12013838499) (lf 12013838499)) (node (lf 4362477601) (lf 12482723894) (lf 4362477601) (lf 4362477601)) (node (lf 9224371956933029675162) (lf 1022413883442593828) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7379454317793767374980) (lf 3227925) (lf 8191147090228696973344) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1135032459483644004) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 8855392024062220468288) (lf 7047094345) (lf 7047094345)) (node (lf 6241853473) (lf 1130525567025397852) (lf 6241853473) (lf 6241853473))) (node (node (lf 1543675923) (lf 3547567) (lf 8117423173124600873008) (lf 1543675923)) (node (lf 132504104607889) (lf 981901273039798302) (lf 132504104607889) (lf 132504104607889)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 892971) (lf 8117261024846317568014) (lf 892971) (lf 892971))) (node (node (lf 10404224882845061103626) (lf 3408241) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12550824091) (lf 102266258800686) (lf 12550824091) (lf 12550824091)) (node (lf 121510330785941) (lf 1022425976594284558) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204359) (lf 16980549853) (lf 6493974574551758274586) (lf 1204359)) (node (lf 8412526037914533249156) (lf 12885426183) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 1135023662652096566) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766869) (lf 1022435873809694758) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 7453250302387237781643) (lf 3178785) (lf 7674728328156437577760) (lf 7453250302387237781643)) (node (lf 15906250925) (lf 17046741118) (lf 15906250925) (lf 15906250925)) (node (lf 6107553867) (lf 139650862661696) (lf 6107553867) (lf 6107553867)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3440975) (lf 8560145035292481929272) (lf 46732801155093)) (node (lf 12148170899) (lf 16912449566) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 9371972930014716657754) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958091) (lf 7969732108252646506510) (lf 1958091) (lf 1958091))) (node (node (lf 1810587) (lf 3506557) (lf 1810587) (lf 1810587)) (node (lf 1581229) (lf 119858445107246) (lf 1581229) (lf 1581229)) (node (lf 52232775721031) (lf 1022431474555158548) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587504) (lf 8560280123490093989908) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1220741) (lf 1040449) (lf 7969822186842263846938) (lf 1220741)) (node (lf 1035923583015338118) (lf 13825515598) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 8855355991966666555450) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 1022435875017654328) (lf 8523604055) (lf 8523604055))) (node (node (lf 81604190059559036492267526) (lf 3457325) (lf 7674638258362913259556) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 1135002771930857502) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 8855464088253328293964) (lf 44535388872717) (lf 44535388872717)) (node (lf 65427989127207) (lf 7674674273965792755724) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 8191345265104976052286) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 7527136367765052981292) (lf 34638441930775) (lf 34638441930775)) (node (lf 941365585509941392) (lf 139653412798566) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315497005) (lf 7969822180245194080270) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636831121431) (lf 139646903238686) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823350956079) (lf 102266661453876) (lf 69823350956079) (lf 69823350956079)) (node (lf 8191327264458147414166) (lf 1022435872735952918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007251) (lf 6493974572352735019030) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598057) (lf 3260681) (lf 7674584212968361459744) (lf 598057)) (node (lf 11879653541) (lf 1035945571099918422) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 9371972912422530613306) (lf 118211393151171) (lf 118211393151171)) (node (lf 1144036915530088654) (lf 1022431477910601798) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3288473613) (lf 3473719) (lf 8560081975002093977638) (lf 3288473613)) (node (lf 1450033) (lf 963875879145439262) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9371927887421373104206) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 7231799294908138962958) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268893333) (lf 3457381) (lf 10268893333) (lf 10268893333)) (node (lf 864792845361676440) (lf 9298140892434703007788) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 8560226076996030562318) (lf 8523735143) (lf 8523735143))) (node (node (lf 86441664369572614550798350) (lf 1144013270325116980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140200551866543) (lf 116560312827956) (lf 140200551866543) (lf 140200551866543)) (node (lf 119311374549144) (lf 1044959918455324698) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852564565) (lf 8191102048734865047574) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 7969885235038023893014) (lf 155659)) (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575585) (lf 1135012667535654966) (lf 12953575585) (lf 12953575585)) (node (lf 1810525) (lf 1022425978070679588) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3162391) (lf 7969822190140798730272) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 15436128358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 8855419045659984740416) (lf 14564270279) (lf 14564270279)) (node (lf 729169) (lf 6493893502061884063756) (lf 729169) (lf 729169))) (node (node (lf 10134659219) (lf 3162439) (lf 8560172052492199690288) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 981902372551442462) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609573945543) (lf 139652204838996) (lf 122609573945543) (lf 122609573945543)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355))) (node (node (lf 12550627467) (lf 3424627) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9298023799943902789678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134704738771141) (lf 1022439170734014478) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161841) (lf 7969732111551181389844) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1335435) (lf 8523604031) (lf 7305631313796454940698) (lf 1335435)) (node (lf 56628003266595) (lf 1144019867529101376) (lf 56628003266595) (lf 56628003266595)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 1022418282294476848) (lf 16980353243) (lf 16980353243))) (node (node (lf 9887797105876965343236) (lf 3424547) (lf 7969885240535582031904) (lf 9887797105876965343236)) (node (lf 1433647) (lf 927836086473162782) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 113263388508236) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280612) (lf 7231844329804901122060) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981059645284720644) (lf 3342673) (lf 7969930289725995352120) (lf 10182981059645284720644)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 138553095848026) (lf 5436465225) (lf 5436465225)) (node (lf 1663147) (lf 7674593210272011567118) (lf 1663147) (lf 1663147))) (node (node (lf 1319053) (lf 3441023) (lf 1319053) (lf 1319053)) (node (lf 16980025517) (lf 131953073193006) (lf 16980025517) (lf 16980025517)) (node (lf 103367511432038939215151174) (lf 1022401787874983958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085497268139327664) (lf 6493947550754970746902) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 122887) (lf 925761) (lf 8191210137324945391642) (lf 122887)) (node (lf 3825541159) (lf 1144027563506122759) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 113262180548666) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523603999) (lf 1022424880303865918) (lf 8523603999) (lf 8523603999))) (node (node (lf 113811198713999) (lf 3457327) (lf 8560145024297365651492) (lf 113811198713999)) (node (lf 131403519221903) (lf 12080021534) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563297027211302) (lf 5534689832924518449166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 117657878806662) (lf 3440987) (lf 8117540278809540624454) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 9371810775139363586092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823225868432) (lf 139654889193596) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177901) (lf 7674701296663068655630) (lf 16175177901) (lf 16175177901))) (node (node (lf 52231030448159) (lf 1144008872278605868) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216705591) (lf 8043645206227906461748) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798001593970114710) (lf 1022405086678351898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 7305631311597431685142) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1384583) (lf 3195149) (lf 6494001599448057430048) (lf 1384583)) (node (lf 15637815465) (lf 1135024762902249558) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 9372026955618059157562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139652943757518) (lf 1044959921408114758) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 5436219409) (lf 3227961) (lf 7305766428382346068006) (lf 5436219409)) (node (lf 62126769446957) (lf 12885426206) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 9298239990318203011150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 8117243010447808053262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805780629) (lf 3424615) (lf 10805780629) (lf 10805780629)) (node (lf 105565532782744) (lf 126455380754476) (lf 105565532782744) (lf 105565532782744)) (node (lf 8043744303020015894674) (lf 1022439170599796748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735087) (lf 5682272796012252938260) (lf 8523735087) (lf 8523735087))) (node (node (lf 35736342749201) (lf 113258757996598) (lf 35736342749201) (lf 35736342749201)) (node (lf 1144019871287689390) (lf 9371927873127721943092) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 104576584825608357357961290) (lf 1022418281220735008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549845) (lf 8191147084731138834454) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 548883) (lf 2072827) (lf 8191291199919214952470) (lf 548883)) (node (lf 55528894341157) (lf 1144016568994218042) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526449) (lf 1135019264605519926) (lf 12953526449) (lf 12953526449)) (node (lf 51133398294605) (lf 1022439172210409508) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10403029131) (lf 3293463) (lf 7231979448788838760480) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 16107217008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638012101) (lf 8855464081656258527296) (lf 15638012101) (lf 15638012101)) (node (lf 12986931216839938277408) (lf 6051198665889813790732) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 10403111059) (lf 3293511) (lf 8191291214212866113584) (lf 10403111059)) (node (lf 3691421747) (lf 1135026961187029022) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 126458199326806) (lf 122609439694991) (lf 122609439694991)) (node (lf 109412288176133264657432618) (lf 7305631307199385174030) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805797013) (lf 3449251) (lf 10805797013) (lf 10805797013)) (node (lf 12550840493) (lf 9298077843139431333934) (lf 12550840493) (lf 12550840493)) (node (lf 121510330671253) (lf 1022405086275698708) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 8560081965106489327636) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597603) (lf 1148555360443678942) (lf 8191075029336124031002) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1035940073541779532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 16912449590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 1022431476434206768) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835723) (lf 3309861) (lf 8191291205416773091360) (lf 112711552835723)) (node (lf 34637770711055) (lf 11543085086) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198019) (lf 116561923440716) (lf 13893198019) (lf 13893198019)) (node (lf 128108474179749) (lf 8560009903114404757516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295670933) (lf 3473749) (lf 8191345261806441168952) (lf 14295670933)) (node (lf 12416622771) (lf 9297969755648862617644) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 9298194966416557129828) (lf 7583965261) (lf 7583965261)) (node (lf 8389533805) (lf 7010555459613533536270) (lf 8389533805) (lf 8389533805))) (node (node (lf 1810581) (lf 102263507337246) (lf 1810581) (lf 1810581)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 122610110882003) (lf 1022413882503069718) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 7305604289999667413014) (lf 974899) (lf 974899)))) (node (node (node (lf 1171591) (lf 3416479) (lf 8191291202118238208026) (lf 1171591)) (node (lf 7046766629) (lf 981901276059746388) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 9298113878533520130106) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825364451359) (lf 1022439173955239998) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 927837190414786694) (lf 3260721) (lf 8191327236412815376420) (lf 927837190414786694)) (node (lf 131403384938639) (lf 125351036895262) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394310) (lf 7674512145478718750734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3825410071) (lf 3318163) (lf 8191327260602071187536) (lf 3825410071)) (node (lf 35737953558581) (lf 9371864818334892130348) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107619411) (lf 1022401787203895308) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 8560145012202737745934) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636696870927) (lf 927837189810274350) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638307647519) (lf 9371810779537410097204) (lf 34638307647519) (lf 34638307647519)) (node (lf 5973401625) (lf 1022418280818081818) (lf 5973401625) (lf 5973401625)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1384581) (lf 3326221) (lf 7969741125347505913888) (lf 1384581)) (node (lf 3959791659) (lf 14630838362) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 7600977398250670227520) (lf 4899528773) (lf 4899528773)) (node (lf 6376071249) (lf 1022439175163199568) (lf 6376071249) (lf 6376071249))) (node (node (lf 14026940559) (lf 3391803) (lf 8560145025396877279270) (lf 14026940559)) (node (lf 91882494649641645356941328) (lf 981896874993221662) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1695823) (lf 8043744303011894837332) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461608) (lf 6125012664882062114830) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14563942553) (lf 3309929) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909034) (lf 138550008840236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133264076821) (lf 1022401787338113038) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194319) (lf 7969669061156398088212) (lf 16175194319) (lf 16175194319))) (node (node (lf 10625612834976808763408) (lf 1089590) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356228145) (lf 9371981916323250487348) (lf 35738356228145) (lf 35738356228145)) (node (lf 104576584825607806998102042) (lf 1022431475360464928) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443416757) (lf 7969822184643240591382) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 8560262110191096102934) (lf 1204357)) (node (lf 125906229436579) (lf 981890280943468608) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194036617376) (lf 1135020364117164086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8389369941) (lf 1022421580158320678) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3440927) (lf 8117423164328507850784) (lf 11476787339)) (node (lf 11611234445) (lf 16912449541) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 9371981922920320254016) (lf 1663051) (lf 1663051)) (node (lf 1876195) (lf 6493929530858903093260) (lf 1876195) (lf 1876195))) (node (node (lf 14161240211) (lf 3457357) (lf 8560289146082511536176) (lf 14161240211)) (node (lf 3691405347) (lf 1144039658134208542) (lf 3691405347) (lf 3691405347)) (node (lf 8191291231262545068174) (lf 138552827412566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941707) (lf 8191075022739054264334) (lf 1941707) (lf 1941707))) (node (node (lf 1269909) (lf 3391869) (lf 1269909) (lf 1269909)) (node (lf 2072763) (lf 113261375242286) (lf 2072763) (lf 2072763)) (node (lf 9002984002601856041108) (lf 1022418280415428628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 8560172037099036901396) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 172037) (lf 9408965512754617893054) (lf 7010555466210603302938) (lf 172037)) (node (lf 783718705347707014) (lf 1135019265344110668) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 117111747289283) (lf 9298023806540972556346) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087631) (lf 1044959919931719728) (lf 6376087631) (lf 6376087631))) (node (node (lf 1171471) (lf 3260711) (lf 8191345248612301635616) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 963865983540641822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 117661435084876) (lf 14698504331) (lf 14698504331)) (node (lf 8707908163813707907236) (lf 7674638245168773726220) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 47830836371475) (lf 3424599) (lf 8117504245614475083838) (lf 47830836371475)) (node (lf 101716973625493) (lf 1135001672419295276) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 139653278580836) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693645) (lf 8191147080333092323342) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454287) (lf 131950455947294) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823350956091) (lf 1135006070465806388) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311441649815) (lf 1022424877619511318) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 8191048005539336503318) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 204817) (lf 3383707) (lf 8560289133987883630618) (lf 204817)) (node (lf 11342766245) (lf 1135023663256404052) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 119859250413626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 1022435875822960708) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2214731791) (lf 3473717) (lf 8560289139485441769508) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1080966172666970142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 8043744299713359953998) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 6124994650483552600078) (lf 1908841) (lf 1908841))) (node (node (lf 5972893717) (lf 3490145) (lf 8191345279398627213400) (lf 5972893717)) (node (lf 94298575369917379513745432) (lf 9371900847131911159852) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698586323) (lf 1022413881831981068) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 8560172033800502018062) (lf 1957999) (lf 1957999))) (node (node (lf 52228882882575) (lf 1135002772669693998) (lf 52228882882575) (lf 52228882882575)) (node (lf 96114251527134608588390430) (lf 8486430114392524308532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 119311374647496) (lf 1022431474957811738) (lf 119311374647496) (lf 119311374647496)) (node (lf 2007157) (lf 7010510428015306260502) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1646737) (lf 3260687) (lf 6789194540624220913696) (lf 1646737)) (node (lf 11611234467) (lf 1035953267681312868) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 9298077853035035983936) (lf 5436416069) (lf 5436416069)) (node (lf 6376005665) (lf 1022438076188426328) (lf 6376005665) (lf 6376005665))) (node (node (lf 11879587985) (lf 3522875) (lf 7674674293757002055728) (lf 11879587985)) (node (lf 132504104607919) (lf 981897974504865822) (lf 132504104607919) (lf 132504104607919)) (node (lf 43435743043599) (lf 9298140914424935563348) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992018976014504) (lf 7231817309306648477710) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 32437673615371) (lf 3457387) (lf 32437673615371) (lf 32437673615371)) (node (lf 94905178124557991190806554) (lf 9297969756748374245422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 102762974726248130400632900) (lf 1022413881966198798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023))) (node (node (lf 2617548835) (lf 139647037456438) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 139650057355316) (lf 4362592305) (lf 4362592305)) (node (lf 122610245066955) (lf 1022439171941974048) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800663) (lf 7305766419586253045782) (lf 8523800663) (lf 8523800663)))))) (node (node (node (node (node (lf 90119) (lf 17114783975) (lf 8560145016600784257046) (lf 90119)) (node (lf 11476983971) (lf 1080966172666970119) (lf 11476983971) (lf 11476983971)) (node (lf 11806208975238511067168) (lf 1135009369000722486) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9224371956933029609626) (lf 1022418281489170468) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1138699) (lf 3277077) (lf 8560081971703559094304) (lf 1138699)) (node (lf 11745452171) (lf 1144039658604183652) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 116561118134336) (lf 7047159881) (lf 7047159881)) (node (lf 761937) (lf 1044959922884509788) (lf 761937) (lf 761937))) (node (node (lf 1812111379) (lf 3195205) (lf 7305793455477668479024) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 1026937269984591902) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100949364644899552838074382) (lf 9298239993616737894484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909411) (lf 8191048001141289992206) (lf 909411) (lf 909411))) (node (node (lf 10404369013426299748362) (lf 3482023) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12550758555) (lf 9297996778346138517550) (lf 12550758555) (lf 12550758555)) (node (lf 121510599237829) (lf 1022431474152505358) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913457) (lf 8117288049742616723476) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335431) (lf 16980484317) (lf 6789122479731647971354) (lf 1335431)) (node (lf 8412526040113556504708) (lf 12886007872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 14362001462) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 1022438072832983078) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3211553) (lf 8117450185926272122912) (lf 1155085)) (node (lf 11611185293) (lf 17046757502) (lf 11611185293) (lf 11611185293)) (node (lf 5302214667) (lf 9372081002112122585152) (lf 5302214667) (lf 5302214667)) (node (lf 59930430971941) (lf 7969687071156861091852) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182836929063844724740) (lf 3457359) (lf 7674728341350577111096) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 17046683678) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 126458467762266) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 6789149494732342476814) (lf 1958059) (lf 1958059))) (node (node (lf 10805747853) (lf 3539325) (lf 10805747853) (lf 10805747853)) (node (lf 16980123821) (lf 9298140893534214635566) (lf 16980123821) (lf 16980123821)) (node (lf 52232775720983) (lf 1022435872601735188) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1351813) (lf 1024113) (lf 8117396139432208695322) (lf 1351813)) (node (lf 1384489) (lf 13825531982) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 112162668904506) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 1022438074040942648) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370651179753903570950) (lf 3359023) (lf 8117360116132747804708) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 1144009971319816222) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 125358016593996) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273252903) (lf 8117396131735627300876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83573018345606) (lf 3277145) (lf 8117540277710028996676) (lf 83573018345606)) (node (lf 65425170178103) (lf 7822284272944942678060) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855378520966094717072) (lf 138554572243056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177957) (lf 8117396132835138928654) (lf 16175177957) (lf 16175177957))) (node (node (lf 52229017165847) (lf 810742494416699399) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823350956063) (lf 9371783757939645825076) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076798002144061571222) (lf 1022438071759241238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 6789122477532624715798) (lf 2007219) (lf 2007219)))) (node (node (node (lf 79791760605869320014184452) (lf 3293449) (lf 7969732118148251156512) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 8855473085556978401338) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610177982670) (lf 1022435875957178438) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 5435957261) (lf 3506487) (lf 7674674288259443916838) (lf 5435957261)) (node (lf 35737416622125) (lf 981890277923356702) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 125358150811726) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960348811304) (lf 7305586271203111387150) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10805780631) (lf 3506533) (lf 10805780631) (lf 10805780631)) (node (lf 105565532881064) (lf 9371927868729675431980) (lf 105565532881064) (lf 105565532881064)) (node (lf 14430134419) (lf 1022431474018287628) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 8117540248023215046670) (lf 7449927759) (lf 7449927759))) (node (node (lf 86441664369572614550765582) (lf 1144013270459334708) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 105565935583406) (lf 9371900851529957670964) (lf 105565935583406) (lf 105565935583406)) (node (lf 119311240331416) (lf 1022407286104293408) (lf 119311240331416) (lf 119311240331416)) (node (lf 7852564533) (lf 7010555464011580047382) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 286731) (lf 1040507) (lf 8117459187627968741398) (lf 286731)) (node (lf 1351717) (lf 1135009369739460666) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 1144019866924613686) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 1022431475628900388) (lf 6241869909) (lf 6241869909))) (node (node (lf 5033271307) (lf 3211543) (lf 8117396142730743578656) (lf 5033271307)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 119859653066816) (lf 15638012103) (lf 15638012103)) (node (lf 5973352481) (lf 7674485122781442850828) (lf 5973352481) (lf 5973352481))) (node (node (lf 10403094675) (lf 3211591) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 14362001438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 114912858267791) (lf 119861129461846) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 6789122473134578204686) (lf 811083) (lf 811083))) (node (node (lf 14698111115) (lf 3506547) (lf 14698111115) (lf 14698111115)) (node (lf 12953542837) (lf 9371810776238875213870) (lf 12953542837) (lf 12953542837)) (node (lf 119311307415701) (lf 1044959917650018318) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 7674638249566820237332) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 7674566195271317061658) (lf 1597579)) (node (lf 56628540203047) (lf 954875280248963148) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021443) (lf 15301640246) (lf 55531042021443) (lf 55531042021443)) (node (lf 139103053717709) (lf 1022421580829409328) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 9887797121270128132100) (lf 3178789) (lf 8560181050895361425440) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 963864884028997662) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980291) (lf 7896161338824648720460) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076771388835266596) (lf 7674566187574735667212) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295408787) (lf 3375445) (lf 8117504242315940200504) (lf 14295408787)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965263) (lf 139652607492186) (lf 7583965263) (lf 7583965263)) (node (lf 9224444023323630321834) (lf 7969741115451901263886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1810593) (lf 3506559) (lf 1810593) (lf 1810593)) (node (lf 2072757) (lf 9372026949020989390894) (lf 2072757) (lf 2072757)) (node (lf 103367511432038939215151126) (lf 1022405086409916438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 6789095455934860443670) (lf 958547) (lf 958547)))) (node (node (node (lf 188423) (lf 3162371) (lf 8560145018799807512602) (lf 188423)) (node (lf 7046766631) (lf 963886877416013908) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 9371873833230728282170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 52232909938767) (lf 1022425979815510078) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 783705509597364358) (lf 3522863) (lf 8117450188125295378468) (lf 783705509597364358)) (node (lf 105015105904807) (lf 1144013269854748702) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777063) (lf 5682263785514463297550) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1253401) (lf 3473755) (lf 8560262136579375169606) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 8043699245025388494892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1022395190134030348) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 7969849201842958352398) (lf 16980484325) (lf 16980484325))) (node (node (lf 17044242358287) (lf 1144008872412823596) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 8412580087702768582708) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 7674566193072293806102) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1646727) (lf 3244301) (lf 6789149504627947126816) (lf 1646727)) (node (lf 15637881001) (lf 1080983766396960858) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 138550948364346) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6376104025) (lf 1022435876628267088) (lf 6376104025) (lf 6376104025))) (node (node (lf 9731956877) (lf 3277113) (lf 7674701309857208188966) (lf 9731956877)) (node (lf 91880723694654925561987088) (lf 1135012667535654942) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898132620) (lf 138552290541646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388489) (lf 8191029986742780477454) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416393365) (lf 3457383) (lf 12416393365) (lf 12416393365)) (node (lf 864792845361676440) (lf 9371981911925203976236) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1744981) (lf 1044959917515800588) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 5903633724897170210836) (lf 7449731119) (lf 7449731119))) (node (node (lf 4362346527) (lf 116557158711350) (lf 4362346527) (lf 4362346527)) (node (lf 139650863194286) (lf 125356405981236) (lf 139650863194286) (lf 139650863194286)) (node (lf 104576584825608357357961242) (lf 1022421579755667488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 8560081966206000955414) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548899) (lf 2089211) (lf 8560226081394077073430) (lf 548899)) (node (lf 88253503491431971867082756) (lf 918839886160166976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526433) (lf 1144026463994478646) (lf 12953526433) (lf 12953526433)) (node (lf 68725718605909) (lf 1044959919126413348) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11476770955) (lf 3326231) (lf 7305766425083811184672) (lf 11476770955)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (node (lf 14564335817) (lf 125357211287616) (lf 14564335817) (lf 14564335817)) (node (lf 827491) (lf 6493920523659648335884) (lf 827491) (lf 827491))) (node (node (lf 12013723795) (lf 3342663) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 3959857203) (lf 1144034160575987742) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 131955757547606) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125))) (node (node (lf 10805797005) (lf 3187075) (lf 10805797005) (lf 10805797005)) (node (lf 1532085) (lf 8412643134799017001006) (lf 1532085) (lf 1532085)) (node (lf 9003002018649834406084) (lf 1022407285298987028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 7969822183543728963604) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678910) (lf 8560009910810986151962) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 1080976069815566412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 17046683702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135028616763703500) (lf 1022435874480783408) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 13758505101) (lf 3162407) (lf 8560226086891635212320) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 1135001672419213342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698537163) (lf 9298113888429124780108) (lf 14698537163) (lf 14698537163)) (node (lf 130307497435301) (lf 7969732107153134878732) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230218758660702340) (lf 3490133) (lf 7674737351848366751806) (lf 7822230218758660702340)) (node (lf 12148170917) (lf 9371756731943835041836) (lf 12148170917) (lf 12148170917)) (node (lf 101553901283135817486237712) (lf 9371981942711529554020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637))) (node (node (lf 1810573) (lf 105562176487454) (lf 1810573) (lf 1810573)) (node (lf 35738356244535) (lf 954862082686631988) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610110881991) (lf 1022418280549646358) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 7674539171474529533974) (lf 811091) (lf 811091)))) (node (node (node (lf 1237127) (lf 3482023) (lf 8560226083593100328986) (lf 1237127)) (node (lf 3825606697) (lf 1026937272333533268) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 9371900854828492554298) (lf 56630687899719) (lf 56630687899719)) (node (lf 52232641437727) (lf 1044959920871243838) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 927837190347636870) (lf 3309873) (lf 8560262117887677497380) (lf 927837190347636870)) (node (lf 131404458745999) (lf 442398) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849485) (lf 8855392031758801862734) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394278) (lf 5682272792713718054926) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972893719) (lf 3375457) (lf 8191345275000580702288) (lf 5972893719)) (node (lf 31339772813353) (lf 113261241024556) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839151123) (lf 1022405085738827788) (lf 5839151123) (lf 5839151123)) (node (lf 16980484269) (lf 7305793436785970806798) (lf 16980484269) (lf 16980484269))) (node (node (lf 52228882915343) (lf 1080959577141149742) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216672815) (lf 112162266251316) (lf 69823216672815) (lf 69823216672815)) (node (lf 12691760790363645214744) (lf 1022421579353014298) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1859763) (lf 8560009908611962896406) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1646725) (lf 3162383) (lf 8117315077937450762272) (lf 1646725)) (node (lf 3959808043) (lf 1135026961925505114) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 8043699256020504772672) (lf 5436416071) (lf 5436416071)) (node (lf 778329) (lf 1130525566220091472) (lf 778329) (lf 778329))) (node (node (lf 10805715085) (lf 3440955) (lf 7969885243834116915238) (lf 10805715085)) (node (lf 97318524526761) (lf 13690830878) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784583) (lf 8855401042256591503444) (lf 52232238784583) (lf 52232238784583)) (node (lf 8855486620552901755048) (lf 6493947546356924235790) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14564139161) (lf 3359083) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 139649520484396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972254741) (lf 1022405085873045518) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 5903651739295679725588) (lf 16175194287) (lf 16175194287))) (node (node (lf 12953329817) (lf 1105974) (lf 12953329817) (lf 12953329817)) (node (lf 35738356228129) (lf 131953475846196) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610379350227) (lf 1130517866417356832) (lf 122610379350227) (lf 122610379350227)) (node (lf 1135041811574325428) (lf 8117396137233185439766) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1335429) (lf 8389566557) (lf 8191345243114743496726) (lf 1335429)) (node (lf 125906229502117) (lf 1026926277217255488) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1026937269984591926) (lf 4765294659) (lf 4765294659)) (node (lf 8389369933) (lf 1022424878693253158) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3473695) (lf 8191210140623480274976) (lf 13624270987)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (node (lf 5302231115) (lf 131954281152576) (lf 5302231115) (lf 5302231115)) (node (lf 1892579) (lf 7231799293808627335180) (lf 1892579) (lf 1892579))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 7305766438277950718008) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 15435874334) (lf 3691405331) (lf 3691405331)) (node (lf 8781587041621250719886) (lf 139652339056726) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675))) (node (node (lf 14832328853) (lf 3416479) (lf 14832328853) (lf 14832328853)) (node (lf 12953493677) (lf 8855392014166615818286) (lf 12953493677) (lf 12953493677)) (node (lf 9003002017000365523092) (lf 1022421578950361108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 8560181044298291658772) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 303109) (lf 1040509) (lf 7674638252865355120666) (lf 303109)) (node (lf 8486285992611741450374) (lf 1144026464464650316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 9371810782835944980538) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523604059) (lf 1022421581366280248) (lf 8523604059) (lf 8523604059))) (node (node (lf 25840603766799) (lf 3309863) (lf 8560280130087163756576) (lf 25840603766799)) (node (lf 97318524510375) (lf 981880382318559262) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 119860458373196) (lf 1679437) (lf 1679437)) (node (lf 9003056068993060733092) (lf 8117360102938608271372) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 47832447049751) (lf 3473751) (lf 8560226103384309628990) (lf 47832447049751)) (node (lf 12148056213) (lf 102266124582956) (lf 12148056213) (lf 12148056213)) (node (lf 132505178579145) (lf 9372081021903331885156) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693613) (lf 8560081961807954444302) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636831121435) (lf 1089566) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738356211759) (lf 1144013269854765108) (lf 35738356211759) (lf 35738356211759)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 8559982887014198624278) (lf 2023669) (lf 2023669)))) (node (node (node (lf 335889) (lf 3178761) (lf 6493992592248802672672) (lf 335889)) (node (lf 11879653543) (lf 1135023663390621780) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 9298140900131284402234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 1022438074846249028) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288473615) (lf 3522869) (lf 6789194543922755797030) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 12482723870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 117661569302606) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454243941) (lf 6493929531958414721038) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825475609) (lf 3514795) (lf 8560280160873489334360) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 117659287601196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14295916739) (lf 1022418279878557708) (lf 14295916739) (lf 14295916739)) (node (lf 7584211047) (lf 8117459183229922230286) (lf 7584211047) (lf 7584211047))) (node (node (lf 52231030431767) (lf 1144009971924451374) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115691405487) (lf 113261777895476) (lf 106115691405487) (lf 106115691405487)) (node (lf 977398781112287384) (lf 1022435873004388378) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8389566565) (lf 7305658333195195957270) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384601) (lf 3293455) (lf 7674638256163890004000) (lf 1384601)) (node (lf 12550774955) (lf 15301910628) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 8855365002464456196160) (lf 5973286981) (lf 5973286981)) (node (lf 778273) (lf 1022439175700070488) (lf 778273) (lf 778273))) (node (node (lf 14027071633) (lf 3309887) (lf 8117396151526836600880) (lf 14027071633)) (node (lf 132504104607917) (lf 1035941170838618142) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232104501263) (lf 125358553464916) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 7305604285601620901902) (lf 909421) (lf 909421))) (node (node (lf 50029859659787) (lf 3506539) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325107) (lf 11677384750) (lf 12819325107) (lf 12819325107)) (node (lf 102762974726246480931749908) (lf 1022418280012775438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718415) (lf 7010483405318030360596) (lf 17114718415) (lf 17114718415))) (node (node (lf 87650737709102135901454371) (lf 927843786745823290) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35737953509409) (lf 9372080995515052818484) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610245066907) (lf 1130525562998865952) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 155655) (lf 17114783959) (lf 7674728322658879438870) (lf 155655)) (node (lf 12013854883) (lf 1080966174210916410) (lf 12013854883) (lf 12013854883)) (node (lf 12953575609) (lf 1144016568389681206) (lf 12953575609) (lf 12953575609)) (node (lf 9224362949183415074970) (lf 1022421580024102948) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1006739467) (lf 3293461) (lf 7010591498306157215776) (lf 1006739467)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 8855401031261475225664) (lf 13490512069) (lf 13490512069)) (node (lf 6241787937) (lf 1044959923018727518) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812127763) (lf 3227973) (lf 7674728336952530599984) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 14227767326) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609573945547) (lf 9372026969911710318676) (lf 122609573945547) (lf 122609573945547)) (node (lf 1007727) (lf 6051252710184853962766) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 3359091) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 9371783754641110941742) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705007239381) (lf 1022435872199081998) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194665) (lf 8191075026037589147668) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1597575) (lf 1139548161054703836) (lf 7010483408616565243930) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1135012668274344000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 14630469686) (lf 14161600707) (lf 14161600707)) (node (lf 139103053766861) (lf 1022439172344627238) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 42334217707533) (lf 3244321) (lf 8560172043696106668064) (lf 42334217707533)) (node (lf 15906218149) (lf 1144052852273938439) (lf 15906218149) (lf 15906218149)) (node (lf 6107521091) (lf 8412643151291691417676) (lf 6107521091) (lf 6107521091)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981044251920580612) (lf 3490127) (lf 8117450199120411656248) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 1144052852273938462) (lf 12550824083) (lf 12550824083)) (node (lf 5436465229) (lf 131956025983066) (lf 5436465229) (lf 5436465229)) (node (lf 1859787) (lf 7010510423617259749390) (lf 1859787) (lf 1859787))) (node (node (lf 1319061) (lf 3383707) (lf 1319061) (lf 1319061)) (node (lf 2072769) (lf 9298185929530488422446) (lf 2072769) (lf 2072769)) (node (lf 48934106488855) (lf 1022438071625023508) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 6051225692985136201750) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1613957) (lf 8389533761) (lf 7674701303260138422298) (lf 1613957)) (node (lf 2751782949) (lf 1135020364855738446) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 9371864826031473524794) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604047) (lf 1022439173552586808) (lf 8523604047) (lf 8523604047))) (node (node (lf 81605370723237347941498886) (lf 3408175) (lf 7231952429390097743908) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 837768490630152222) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 8855473095452583051340) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798918) (lf 8560117989505461846028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 963853893275631750) (lf 3359067) (lf 8191345268403510935620) (lf 963853893275631750)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080978823360118928) (lf 139654083887216) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980517101) (lf 8191183109130111352846) (lf 16980517101) (lf 16980517101))) (node (node (lf 34636831121423) (lf 11543814188) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148527) (lf 7527136372163099492404) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076770979996205891734) (lf 1022439171270885398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187975) (lf 3326217) (lf 8117306070738196004896) (lf 1187975)) (node (lf 15637749925) (lf 14362386518) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 126456320278586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139652943790294) (lf 1022438074980466758) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 3288604689) (lf 3522871) (lf 8117396146029278461990) (lf 3288604689)) (node (lf 62125695688749) (lf 1026926274868150302) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 126457662455886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960214593576) (lf 7674521152677973508110) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12416393367) (lf 3359079) (lf 12416393367) (lf 12416393367)) (node (lf 105565532881048) (lf 125355869110316) (lf 105565532881048) (lf 105565532881048)) (node (lf 14698569923) (lf 1022435872064864268) (lf 14698569923) (lf 14698569923)) (node (lf 7449927727) (lf 8191345238716696985614) (lf 7449927727) (lf 7449927727))) (node (node (lf 86441664369572064459407374) (lf 102263641554998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689390) (lf 117659824472116) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1794139) (lf 1022408385615937568) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 7674638250666331865110) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 7969930271034297679894) (lf 548875)) (node (lf 29140078338083) (lf 1144016568389681157) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 1035940071326974006) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869901) (lf 1022435873675477028) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812062219) (lf 3227927) (lf 8191183119025716002848) (lf 1812062219)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 9298140903429819285568) (lf 14027399365) (lf 14027399365)) (node (lf 729121) (lf 7969633027961332547596) (lf 729121) (lf 729121))) (node (node (lf 12013707411) (lf 3227975) (lf 8560181059691454447664) (lf 12013707411)) (node (lf 8855301943827363070096) (lf 1026940568519524382) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609573945487) (lf 8486529212276024311894) (lf 122609573945487) (lf 122609573945487)) (node (lf 811051) (lf 7010483402019495477262) (lf 811051) (lf 811051))) (node (node (lf 14698373275) (lf 3539315) (lf 14698373275) (lf 14698373275)) (node (lf 1581243) (lf 7600977388355065577518) (lf 1581243) (lf 1581243)) (node (lf 134704738771093) (lf 1022399588717477908) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 7969786154746709934100) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1335443) (lf 140204310257855) (lf 7969714100451206758426) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 963882479503720524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 15435874358) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1022424879364341808) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121270329483268) (lf 3195173) (lf 7969930276531855818784) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 981879282806915102) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698520779) (lf 8043735291414593568844) (lf 14698520779) (lf 14698520779)) (node (lf 130307766132933) (lf 7969714092754625363980) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117110136283283) (lf 3391829) (lf 8191291218610912624696) (lf 117110136283283)) (node (lf 11363716797751741530148) (lf 8855247897879028072492) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5436465169) (lf 9372081016405773746266) (lf 5436465169) (lf 5436465169)) (node (lf 1941613) (lf 8117315068041846112270) (lf 1941613) (lf 1941613))) (node (node (lf 1220749) (lf 3539327) (lf 1220749) (lf 1220749)) (node (lf 2072749) (lf 138550143057966) (lf 2072749) (lf 2072749)) (node (lf 103367511432038939215052822) (lf 1022407285433204758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958515) (lf 7010456384819777716246) (lf 958515) (lf 958515)))) (node (node (node (lf 319495) (lf 3227907) (lf 7969876230037792391194) (lf 319495)) (node (lf 3288670245) (lf 963886877550231636) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 8855392020763685584954) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 52232909938719) (lf 1022431477373730878) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 927820697673220230) (lf 3211569) (lf 8117504231320823922724) (lf 927820697673220230)) (node (lf 105015105904783) (lf 102258474139678) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805324288167) (lf 5903624714399380570126) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1677910037) (lf 3490139) (lf 8191345269503022563398) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 112161729380396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 1022398488668962828) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 8117423154432903200782) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696870935) (lf 837765197262700590) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705583) (lf 8855301945472603127860) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973401685) (lf 1022408385213284378) (lf 5973401685) (lf 5973401685)) (node (lf 2056403) (lf 7969714098252183502870) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1187973) (lf 3260685) (lf 7010510433512864399392) (lf 1187973)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 139650460008506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778333) (lf 1022438075651555408) (lf 778333) (lf 778333))) (node (node (lf 10805715087) (lf 3309881) (lf 7969849215037097885734) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1144019866924613662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854107422429315212) (lf 139651802185806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388457) (lf 8559964868217642598414) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14563877013) (lf 3506535) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 131952938975276) (lf 1531963) (lf 1531963)) (node (lf 51132995625029) (lf 1022398488803180558) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343))) (node (node (lf 4362346521) (lf 126452897726518) (lf 4362346521) (lf 4362346521)) (node (lf 139650796044462) (lf 9371972909123995729972) (lf 139650796044462) (lf 139650796044462)) (node (lf 104576584825608357357895706) (lf 1022424878290599968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547861) (lf 7010591492808599076886) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056411) (lf 8117540252421261557782) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 954868683044978752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953460897) (lf 963883575726948406) (lf 12953460897) (lf 12953460897)) (node (lf 68725718605901) (lf 1022413883576811558) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624254603) (lf 3162395) (lf 7674701306558673305632) (lf 13624254603)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (node (lf 15638077641) (lf 9371972915721065496640) (lf 15638077641) (lf 15638077641)) (node (lf 843875) (lf 7231790286609372577804) (lf 843875) (lf 843875))) (node (node (lf 14161207443) (lf 3375437) (lf 8191345257408394657840) (lf 14161207443)) (node (lf 3557187619) (lf 1035953265466703902) (lf 3557187619) (lf 3557187619)) (node (lf 131406606491791) (lf 9298239994716249522262) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731))) (node (node (lf 1319067) (lf 3219847) (lf 1319067) (lf 1319067)) (node (lf 16980074677) (lf 8486430111093989425198) (lf 16980074677) (lf 16980074677)) (node (lf 8117540287063797563540) (lf 1022408384810631188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 8117396136133673811988) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1089541) (lf 1148555360443547838) (lf 6789140494130157486106) (lf 1089541)) (node (lf 127005338443943) (lf 13691297868) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 1144052852273938486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 1022438073504071728) (lf 1826911) (lf 1826911))) (node (node (lf 13758734477) (lf 3211559) (lf 8117540257918819696672) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 1144008871808172062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197963) (lf 9371900864724097204300) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041039229124) (lf 7010555458514021908492) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1237015) (lf 3359063) (lf 7969885257028256448574) (lf 1237015)) (node (lf 12416622757) (lf 837764092583657516) (lf 12416622757) (lf 12416622757)) (node (lf 132505178595533) (lf 131956697071716) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194605) (lf 7969786151448175050766) (lf 7584194605) (lf 7584194605))) (node (node (lf 990879889287708812) (lf 116557158711326) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738356244527) (lf 1035926877187260468) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804653084887) (lf 855766399216762902) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 7969687076654419230742) (lf 811059) (lf 811059)))) (node (node (node (lf 1368199) (lf 3514795) (lf 8191327230915257237530) (lf 1368199)) (node (lf 7046832169) (lf 14228168788) (lf 7046832169) (lf 7046832169)) (node (lf 56630151012419) (lf 8855401027962940342330) (lf 56630151012419) (lf 56630151012419)) (node (lf 69825364418591) (lf 1022425980218163268) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1187857) (lf 3375413) (lf 8191345250811324891172) (lf 1187857)) (node (lf 7010555477762724118670) (lf 139646432886814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 116562057658446) (lf 121510062301381) (lf 121510062301381)) (node (lf 8781695141208057757862) (lf 5903633721598635327502) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214797333) (lf 3440993) (lf 8560280156475442823248) (lf 2214797333)) (node (lf 31339772813337) (lf 9371873825534146887724) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107586579) (lf 1022407284762116108) (lf 6107586579) (lf 6107586579)) (node (lf 15906480301) (lf 7674728318260832927758) (lf 15906480301) (lf 15906480301))) (node (node (lf 52231030431771) (lf 11678031918) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216672799) (lf 9298077846437966217268) (lf 69823216672799) (lf 69823216672799)) (node (lf 119311441764553) (lf 1022424877887946778) (lf 119311441764553) (lf 119311441764553)) (node (lf 1728691) (lf 7674584207470803320854) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253521) (lf 3211535) (lf 8191102054232423186464) (lf 1253521)) (node (lf 3154468875) (lf 1144034161180262490) (lf 3154468875) (lf 3154468875)) (node (lf 5973286983) (lf 8855355995265201438784) (lf 5973286983) (lf 5973286983)) (node (lf 6376071201) (lf 1044959922079203408) (lf 6376071201) (lf 6376071201))) (node (node (lf 11879456909) (lf 3473723) (lf 8117540261217354580006) (lf 11879456909)) (node (lf 106114751783085) (lf 1135019264605519902) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 117661971955796) (lf 44535523106831) (lf 44535523106831)) (node (lf 1049465172316979368) (lf 6789095451536813932558) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 9372080991117006307372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51132995510293) (lf 1022407284896333838) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718439) (lf 7674539170375017906196) (lf 17114718439) (lf 17114718439))) (node (node (lf 12953329809) (lf 138546787041285) (lf 12953329809) (lf 12953329809)) (node (lf 4362592313) (lf 9372026952319524274228) (lf 4362592313) (lf 4362592313)) (node (lf 122610379350219) (lf 1022435873407041568) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023543) (lf 8191183113528157863958) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 8389501021) (lf 8560289131788860375062) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1080969472745799744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 1035944469373550646) (lf 13356277955) (lf 13356277955)) (node (lf 68725718556749) (lf 1022425978204897318) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11476885643) (lf 3490079) (lf 8560145022098342395936) (lf 11476885643)) (node (lf 97318390243469) (lf 16912449543) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 9298239982621621616704) (lf 6107537483) (lf 6107537483)) (node (lf 1859779) (lf 7674521151578461880332) (lf 1859779) (lf 1859779))) (node (node (lf 1220629) (lf 3359055) (lf 7674701319752812838968) (lf 1220629)) (node (lf 12550840499) (lf 16107044894) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297806) (lf 9372081014206750490710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958115) (lf 6789140487533087719438) (lf 1958115) (lf 1958115))) (node (node (lf 1269901) (lf 3441021) (lf 1269901) (lf 1269901)) (node (lf 1581237) (lf 116559910174766) (lf 1581237) (lf 1581237)) (node (lf 9003002018649834291348) (lf 1022424877485293588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132506789224625) (lf 8117504222524730900500) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 565253) (lf 1040497) (lf 8191147086930162090010) (lf 565253)) (node (lf 1035920284480454790) (lf 1144026464598868044) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377182403) (lf 7600977394952135344186) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087583) (lf 1022424879901212728) (lf 6376087583) (lf 6376087583))) (node (node (lf 43432789811215) (lf 3375405) (lf 8560289137286418513952) (lf 43432789811215)) (node (lf 105015240155307) (lf 1035923578652311582) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 9298140910026889052236) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074083391570215076) (lf 8560081960708442816524) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 84022336846697872777953286) (lf 3490135) (lf 8117540274411494113342) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 9297996777246626889772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579089) (lf 131956831289446) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389501005) (lf 7010591488410552565774) (lf 8389501005) (lf 8389501005))) (node (node (lf 52229017165851) (lf 1105950) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738356211743) (lf 7084387492795500675124) (lf 35738356211743) (lf 35738356211743)) (node (lf 122609976533143) (lf 1022431474689376278) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 6051252714582900473878) (lf 2056437) (lf 2056437)))) (node (node (node (lf 598033) (lf 3211529) (lf 6789140497428692369440) (lf 598033)) (node (lf 12416524455) (lf 1144030862645379156) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 125356808634426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202699612367) (lf 1022439174357893188) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5435957263) (lf 3408183) (lf 7674638259462424887334) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1144016568389681182) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 9371909873022863589454) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498697) (lf 6789077437138304417806) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5972959257) (lf 3375461) (lf 8560289170271767347292) (lf 5972959257)) (node (lf 11511056563710617518104) (lf 9298122878036193493036) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14295916691) (lf 1022421578413490188) (lf 14295916691) (lf 14295916691)) (node (lf 7584211023) (lf 8560181040999756775438) (lf 7584211023) (lf 7584211023))) (node (node (lf 52231030431759) (lf 954862082686615559) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200686117051) (lf 9371873829932193398836) (lf 140200686117051) (lf 140200686117051)) (node (lf 119311374647448) (lf 1022438072027676698) (lf 119311374647448) (lf 119311374647448)) (node (lf 8389566549) (lf 7674593214670058078230) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1646745) (lf 3178773) (lf 7969786161343779700768) (lf 1646745)) (node (lf 11611234443) (lf 15301640199) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 113262583201856) (lf 7047028805) (lf 7047028805)) (node (lf 6241853521) (lf 1044959922616074328) (lf 6241853521) (lf 6241853521))) (node (node (lf 14027202705) (lf 3350935) (lf 8560118009296671146032) (lf 14027202705)) (node (lf 132503030833297) (lf 13825064990) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465414) (lf 9298185950421209350228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893027) (lf 7674539167076483022862) (lf 893027) (lf 893027))) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325099) (lf 1144009971319881774) (lf 12819325099) (lf 12819325099)) (node (lf 121510599237843) (lf 1022421578547707918) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114718383) (lf 7305631310497920057364) (lf 17114718383) (lf 17114718383))) (node (node (lf 11208532131) (lf 927843786880041018) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 864793387331960886) (lf 4362543153) (lf 4362543153)) (node (lf 122610245001371) (lf 1044959918857977888) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 7969849206241004863510) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 548871) (lf 16577781975) (lf 7969876227838769135638) (lf 548871)) (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (node (lf 12953575601) (lf 12885426230) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956382669815962) (lf 1022424878559035428) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812045835) (lf 3326229) (lf 7674674284960909033504) (lf 1812045835)) (node (lf 12550758539) (lf 1080990363466727526) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 117660629778496) (lf 14027399367) (lf 14027399367)) (node (lf 761889) (lf 5903597691702104670220) (lf 761889) (lf 761889))) (node (node (lf 3422773267) (lf 3342661) (lf 8117450194722365145136) (lf 3422773267)) (node (lf 8855234388183685070992) (lf 1135023662652096542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300559) (lf 138552693194836) (lf 114912858300559) (lf 114912858300559)) (node (lf 909387) (lf 6125039686479826386958) (lf 909387) (lf 909387))) (node (node (lf 14698111123) (lf 3391859) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 105564793733166) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510599237781) (lf 1022438071222370318) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161873) (lf 8560009907512451268628) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1204363) (lf 2089087) (lf 7231844337501482516506) (lf 1204363)) (node (lf 1368103) (lf 1144019867394883648) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1144034160575987766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853197) (lf 1044959919260631078) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887652990688889487364) (lf 3277089) (lf 7674737335355692335136) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 864785690750451742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 8855365009061525962828) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076773038304280644) (lf 6789122472035066576908) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980840614172431630340) (lf 3178833) (lf 7674737348549831868472) (lf 83418980840614172431630340)) (node (lf 837768498751226002) (lf 95669054717996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62127843434573) (lf 9298239996915272777818) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859755) (lf 7305658328797149446158) (lf 1859755) (lf 1859755))) (node (node (lf 14832378005) (lf 3408255) (lf 14832378005) (lf 14832378005)) (node (lf 1482925) (lf 8855473078959908634670) (lf 1482925) (lf 1482925)) (node (lf 52232641372183) (lf 1044959918052671508) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367650955440) (lf 6125012669280108625942) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1105927) (lf 1024065) (lf 7969849208440028119066) (lf 1105927)) (node (lf 3288670247) (lf 1144027563506122757) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 8855364999165921312826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6375989279) (lf 1044959920468590648) (lf 6375989279) (lf 6375989279))) (node (node (lf 81605370723245044522893318) (lf 3440943) (lf 8117396144929766834212) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 864790088797028382) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 126457528238156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563847118798886) (lf 8560226075896518934540) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117657945956486) (lf 3391835) (lf 8117504250012521594950) (lf 117657945956486)) (node (lf 34638307581975) (lf 9298023798844391161900) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360086160) (lf 9372081028500401651824) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177933) (lf 8560117990604973473806) (lf 16175177933) (lf 16175177933))) (node (node (lf 52229017165839) (lf 11543830572) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638576148511) (lf 7822284277342989189172) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076798002144061472918) (lf 1044959918186889238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 7231844335302459260950) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253511) (lf 3178765) (lf 8191093047033168429088) (lf 1253511)) (node (lf 12416589993) (lf 14362402902) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139652943790286) (lf 1022439174492110918) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 5436088337) (lf 3178809) (lf 8560118003799113007142) (lf 5436088337)) (node (lf 62126769446959) (lf 1035933474257109022) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117504253868195217548) (lf 131955220676686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404901) (lf 7969669057857863204878) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14563877015) (lf 3408231) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 9371972904725949218860) (lf 101716906541208) (lf 101716906541208)) (node (lf 14698569875) (lf 1022438071088152588) (lf 14698569875) (lf 14698569875)) (node (lf 8523735119) (lf 8560289127390813863950) (lf 8523735119) (lf 8523735119))) (node (node (lf 1318945) (lf 105562176487478) (lf 1318945) (lf 1318945)) (node (lf 139650863194298) (lf 119858847760436) (lf 139650863194298) (lf 139650863194298)) (node (lf 52233044189211) (lf 1022413883174158368) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549861) (lf 8117360108436166410262) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 8117504223624242528278) (lf 286739)) (node (lf 55528894308389) (lf 1144016568389681159) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 13690830902) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389369947) (lf 1022438072698765348) (lf 8389369947) (lf 8389369947))) (node (node (lf 9597722763) (lf 3277079) (lf 8560118000500578123808) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 16107044869) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564270277) (lf 8486529200181396406336) (lf 14564270277) (lf 14564270277)) (node (lf 663585) (lf 5903624713299868942348) (lf 663585) (lf 663585))) (node (node (lf 14161191059) (lf 3260743) (lf 8117504237917893689392) (lf 14161191059)) (node (lf 1466419) (lf 14630469662) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 125358687682646) (lf 131405666967695) (lf 131405666967695)) (node (lf 614443) (lf 7231844330904412749838) (lf 614443) (lf 614443))) (node (node (lf 981886983751221386) (lf 3252619) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980123835) (lf 8043699246124900122670) (lf 16980123835) (lf 16980123835)) (node (lf 134705007206597) (lf 1022401787740766228) (lf 134705007206597) (lf 134705007206597)) (node (lf 111225344864161882050265136) (lf 8117360107336654782484) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1597587) (lf 140203773386943) (lf 8117288053041151606810) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 981896878013235276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 16107044918) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353237) (lf 1022425978875985968) (lf 16980353237) (lf 16980353237))) (node (node (lf 13758472331) (lf 3260709) (lf 8117504229121800667168) (lf 13758472331)) (node (lf 34637904994319) (lf 1035922479140667422) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 8855392030659290234956) (lf 13758980235) (lf 13758980235)) (node (lf 134705812644037) (lf 8117288045344570212364) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14295441557) (lf 3424597) (lf 8191327247407931654200) (lf 14295441557)) (node (lf 11363716796102272647188) (lf 98967589650476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5436448841) (lf 126459138850916) (lf 5436448841) (lf 5436448841)) (node (lf 7584194661) (lf 8560036925811680657422) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832279693) (lf 1089543) (lf 14832279693) (lf 14832279693)) (node (lf 1135012671697354924) (lf 139649654702126) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 103367511432038389123694614) (lf 1022408384944848918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974931) (lf 7231817313704694988822) (lf 974931) (lf 974931)))) (node (node (node (lf 581639) (lf 3293443) (lf 7969930273233320935450) (lf 581639)) (node (lf 3825541157) (lf 981901275925528660) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 116560715481146) (lf 1630279) (lf 1630279)) (node (lf 52232909873183) (lf 1022435875420307518) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 7600842263877932630150) (lf 3244337) (lf 8117540260117842952228) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 105557411676190) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301387) (lf 139651667968076) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608413863) (lf 6789068429939049660430) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214797335) (lf 3539291) (lf 8117540284307098763344) (lf 2214797335)) (node (lf 1515577) (lf 9298077842039919706156) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 1022399588180606988) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 8191210130727875624974) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882915351) (lf 864786795026972718) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705567) (lf 105565196386356) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973401673) (lf 1022413882771505178) (lf 5973401673) (lf 5973401673)) (node (lf 2056371) (lf 8117288050842128351254) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1253509) (lf 3293453) (lf 7674593220167616217120) (lf 1253509)) (node (lf 3154485291) (lf 14630469639) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 6376103969) (lf 1130524466708447312) (lf 6376103969) (lf 6376103969))) (node (node (lf 11879456911) (lf 3359035) (lf 8117423167627042734118) (lf 11879456911)) (node (lf 91882494649641645491159056) (lf 927853678659469342) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8707854109071898083468) (lf 9372081009808703979598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 5903651735997144842254) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12416458905) (lf 3539303) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 9372026947921477763116) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133264076869) (lf 1022399588314824718) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 7674521155976508391444) (lf 17114734831) (lf 17114734831))) (node (node (lf 4362346513) (lf 131950455947318) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 126455917625396) (lf 1581121) (lf 1581121)) (node (lf 104576584816600607743361050) (lf 1022425977802244128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138821) (lf 2056379) (lf 8191327228716233981974) (lf 1138821)) (node (lf 125905692565667) (lf 954868683179196480) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 13825065014) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 1022418281623388198) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3408159) (lf 7969849211738563002400) (lf 10403045515)) (node (lf 95119232770189) (lf 1135039056553410672) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 126456722931776) (lf 15638143177) (lf 15638143177)) (node (lf 811043) (lf 5903633720499123699724) (lf 811043) (lf 811043))) (node (node (lf 12013756563) (lf 3391821) (lf 8560280138883256778800) (lf 12013756563)) (node (lf 3959873587) (lf 15301640222) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 9372026971011221946454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 8117288046444081840142) (lf 2056429) (lf 2056429))) (node (node (lf 14832378011) (lf 3375485) (lf 14832378011) (lf 14832378011)) (node (lf 1532077) (lf 8855364992568851546158) (lf 1532077) (lf 1532077)) (node (lf 9003002018649834406036) (lf 1022413882368851988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 8560145015501272629268) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 106501) (lf 1148555359906676926) (lf 7969732114849716273178) (lf 106501)) (node (lf 127005338427555) (lf 13691314252) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111478853827) (lf 105565599039546) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087639) (lf 1022439173015715888) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046280383705464964) (lf 3227943) (lf 8191327234213792120864) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 927837185984806942) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698504387) (lf 8855401037858544992332) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229092) (lf 7231916387398939181068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 47830836387863) (lf 3408215) (lf 8560181067388035842110) (lf 47830836387863)) (node (lf 12416622741) (lf 11543167020) (lf 12416622741) (lf 12416622741)) (node (lf 114912858316945) (lf 138553766936676) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389501029) (lf 8117360104038119899150) (lf 8389501029) (lf 8389501029))) (node (node (lf 18144022454295) (lf 126452897726494) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738356244511) (lf 12080037940) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610110881943) (lf 1022421579084578838) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 8117261029244364079126) (lf 679987) (lf 679987)))) (node (node (node (lf 1630343) (lf 3547567) (lf 8191345245313766752282) (lf 1630343)) (node (lf 7046897705) (lf 14228185172) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 117660227125306) (lf 56630687948871) (lf 56630687948871)) (node (lf 69825364353055) (lf 1022431477776384068) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1140973581) (lf 3424565) (lf 8560280132286187012132) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 864793387331960862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 9298113889528636407886) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 6051207674188580175886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825410069) (lf 3473761) (lf 8560289163674697580624) (lf 3825410069)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430150867) (lf 1022408384273760268) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 7969876223440722624526) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636696838159) (lf 11678048302) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 9371864822732938641460) (lf 69823216607263) (lf 69823216607263)) (node (lf 119311441764505) (lf 1022425977399590938) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056518695862450) (lf 6789149499130388987926) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1384593) (lf 3244303) (lf 8560036935707285307424) (lf 1384593)) (node (lf 11745468587) (lf 1035953267547095140) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 112163071557696) (lf 7047028807) (lf 7047028807)) (node (lf 778321) (lf 990910671921840216) (lf 778321) (lf 778321))) (node (node (lf 14026940557) (lf 3506491) (lf 8191327237512327004198) (lf 14026940557)) (node (lf 132503030849709) (lf 1144026463994478622) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232238784527) (lf 119860995244116) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080992019110232232) (lf 7010456380421731205134) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 50029859659795) (lf 3441003) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104749883086422042) (lf 98967723868206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 64327135043605) (lf 1022408384407977998) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911055) (lf 6493974571253223391252) (lf 16040911055) (lf 16040911055))) (node (node (lf 105563922038928) (lf 138547525812278) (lf 105563922038928) (lf 105563922038928)) (node (lf 35738356162593) (lf 138550545711156) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350171) (lf 1022438072430329888) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 8560117995003019984918) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 6125039693076896153626) (lf 1138823)) (node (lf 8412490009117514285188) (lf 12885991488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 14227767350) (lf 13624713411) (lf 13624713411)) (node (lf 121510733455565) (lf 1022431475763118118) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 13624369291) (lf 3522847) (lf 7305793446681575456800) (lf 13624369291)) (node (lf 11879686285) (lf 16912539772) (lf 11879686285) (lf 11879686285)) (node (lf 5302214723) (lf 138551351017536) (lf 5302214723) (lf 5302214723)) (node (lf 1859747) (lf 5903651734897633214476) (lf 1859747) (lf 1859747))) (node (node (lf 46732801122323) (lf 3408207) (lf 8117423177522647384120) (lf 46732801122323)) (node (lf 12148170915) (lf 1144046255204073502) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125265038) (lf 125358956118106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056431) (lf 7305649321597894688782) (lf 2056431) (lf 2056431))) (node (node (lf 14832328845) (lf 3473789) (lf 14832328845) (lf 14832328845)) (node (lf 16980123829) (lf 117659421818926) (lf 16980123829) (lf 16980123829)) (node (lf 1761367) (lf 1022425976996937748) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 8560226080294565445652) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1155205) (lf 8523751489) (lf 8560081968405024210970) (lf 1155205)) (node (lf 1035923583082487942) (lf 1080977169327194190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111747322053) (lf 7822338323837052616762) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1022431476971077688) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863667727) (lf 3440941) (lf 8560036937906308562980) (lf 43433863667727)) (node (lf 97318524510351) (lf 11677319198) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 9371927886321861476428) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455))) (node (node (lf 84023517438318590189256710) (lf 3539287) (lf 8191327250706466537534) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 9371783753541599313964) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 138553901154406) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389500973) (lf 7674674275065304383502) (lf 8389500973) (lf 8389500973))) (node (node (lf 18144022421519) (lf 138547525812254) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823350956087) (lf 8855274923874838855732) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061571270) (lf 972859989528608790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 6125039690877872898070) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598041) (lf 3227913) (lf 7010501426313609642016) (lf 598041)) (node (lf 15637749927) (lf 1026938371845161046) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 9298185936127558189114) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202699579599) (lf 1044959921273897028) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 2214731789) (lf 3424567) (lf 8117360117232259432486) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 927847081589604382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 119860592590926) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227529) (lf 7010438366023221690382) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5973155865) (lf 3424613) (lf 5973155865) (lf 5973155865)) (node (lf 11511056563710483300376) (lf 119858310889516) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14698602707) (lf 1022424876948422668) (lf 14698602707) (lf 14698602707)) (node (lf 7584210991) (lf 8117504219226196017166) (lf 7584210991) (lf 7584210991))) (node (node (lf 86441664369572614550798358) (lf 12080685108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140200686117039) (lf 8412670159695316156468) (lf 140200686117039) (lf 140200686117039)) (node (lf 977398781112287384) (lf 1022439171539320858) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8389566517) (lf 8117315072439892623382) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1646761) (lf 3195157) (lf 8117360113933724549152) (lf 1646761)) (node (lf 11745452195) (lf 15301927012) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 9371873836529263165504) (lf 5973352521) (lf 5973352521)) (node (lf 761945) (lf 1022439175968505948) (lf 761945) (lf 761945))) (node (node (lf 1204243) (lf 3506497) (lf 7305766433879904206896) (lf 1204243)) (node (lf 132504104607913) (lf 1144027563506122782) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929465358) (lf 126458065109076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893003) (lf 7969687072256372719630) (lf 893003) (lf 893003))) (node (node (lf 50031738707979) (lf 3375473) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325083) (lf 8855274920576303972398) (lf 12819325083) (lf 12819325083)) (node (lf 119311307530437) (lf 1022424877082640398) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040714415) (lf 7674566191972782178324) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476967587) (lf 981886982274367546) (lf 11476967587) (lf 11476967587)) (node (lf 4362543137) (lf 963872580610506806) (lf 4362543137) (lf 4362543137)) (node (lf 9224371956933029675210) (lf 1022408385884373028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 8117423158830949711894) (lf 7986798647) (lf 7986798647)))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff42d491f30d8921a64ca8868a4c708ac601526181f2020292fc0fb0101497643489951115496e8ba88dca4b303c4040525782e6020292ac2f90831494e18082ff0101494617b877305b5493e1ba88f90be116762af842508c916562ca87c10b3948e640a86030c021c8491c524d884a10742c9524b81f607dc03e8546a4930c9419184aaa40b204c3be9204a48b203418b817d22fe17ac47cc8f91202253a49cd2450a021a2434785ad03c624e44c88898a48b24844918991130624e444d85ad0d1a078a91fc81310061dd4419522b900248aa8f2c81523c947a640887e90c5e20928eec0f903ed458e2d7897b932224e238bc717178225ec5fb8847071a2f3a4bdc71717821d145f98849071e2f3a4bcc55922c524963ae85270e2225d427e475392b6249238bd1e917ee1d4c59782710e962fac349875117a61d145f9880f0e5a1c5c389897b23ba2fe441b88310762200c5f78bb70eb60c5c91f8be7093a1c444bc898311ea45fc564523fa3d22fdc8ee8bf90e2e1c4c4bd88310f8e1c6431485fea3df03f404051dda3d247745fb497ba3d22fdc3a28bf323de49145f3863523d22fdc3a98b2f04e21d2c5f586930ea22f4c3a28bf3101e1cb438b923f0cb619745648be517b62124292849b179e1c444bd895b124a458427f8bef017e200c8ca8b76a48b47a45fb875117a618349225247920223e2922d1e917ee1d145f991ef23d22fdc3a88bd3093a18d43a98b2f04e21d2c5f586930e8a2fcc407872d247e1c444bc8983129617b40be8ac8a47f1c5c3ad875f17de2ddc401919510922f3a8f4d23f165e1d248f4524385ea0b5a920c2f505b525ae4c1896aa47f203c91f89a5132e47a439687470e862f4c5f587db0c36207a91fc8ef159209c45db923d901e0c5c1e38370a47715144cb52398f8e20e28f6c80f076647b291bc5510c6e17a291ac80f02fa18f42f6523380fe0c32918c3b722d524764d2891ca3eb1a548fa522f81de0332916c7250fa21812915c13b069948a622b86c4a44f10e401951dd8e8a4772912d15f04ce0daa911c5350a35488625484e4a43f1244040521d895a156430f8604912b264c44a521b914e21864308062a2cf205c3948285050e459a474c98f11d1486613286f692eb25d44cd891e91db254447652178aa216aa42cc859117948563a3879ea4271dcc3d2521192f21c428fcc76f1061266640b87d506460c948fc860690a321444cc520f85021caa906c44309c925164d28944a417211c5e749598ede20da42ac85512b1482608881488bbb17342d545d98bb201f42ee45c78ab61574019430984d20c0a182c30900ee0c122e0c5c70f8e1702364c6950d91118e34d877708c6201c36b48f1895223c2903c805106148161f08832a407097c12c86b6a4031a6c34f823aa3ff21045e7497390b225cc38851fd8e220acc4ba899b1189253642a894ca3f7266c4a351f9896e00ca255c4af095600ca8ddc69d0d3e00ca48cc983123123c63aa91ba9197153c30885e890a71a643f3874b0d6d13e634a88f111ea214442988c512ce25e415c86c909f21c4242bc857119547de13982b2a3eb115c36451f392d6260c49d51f18e22252c4c18978a3df20f45fc51ed862e0dc28f5c273062e0de28f4c84317e5479e2a685a8a3cb1fa43108824a3c725144d28914a3c3123c2f151df8f1a1e1c88c51dd907a2fca8edc945134a265a464c983119147661ae806311d621864be8860a3af107423344d1808a025426880b6a3ab010c12c81fd0441474e43f8995114547462af8600a39f037c0f8410d821e04343eb51cd8f921f542df51cb8b6216d43eb51c9a39241e412b9082a393094c12a908e8ad304642bf85fb0ad1471e0fe821ea38b015c21184a908c9470e2828540a3831a6434e8446a37b46ec3958815031d42968de90a508f242ca84fd09f08e611c4850509fa14e11e484f51bfa37e42ac23890a4a37f11dc23e909e870f0b2c1c38203051146f6240847d214146ee40b827b0e5546e6254872aa36f015412e8080a36b0f8c3be83e6a367419c2fb9064a36317f439551af84ee1d548d6c4ad0e5546ae24385090a8d46a602b848b0101469e3c4878d2165469634d881310061f5a456c9951159468602a91a0a347096402a81fd0479468611e801b0101467e02a825b047d24264c98908a33b0de40f2919b91e2266c44b51999012465c2f68373128a1eb442c8997103d465e40488ef11ee216442a8997129a17ac2f687ab0dfe207a8cac77d07be20ca8c9c3cb017e07828c8c80b0ff60f54415518f892a02028c6d18d103e265c42c88ef130a0dc438687b8a31b1bf438087b906e2462e4c4899111e5462603a85daa30f246c388885512f515164d288ee8a7f14fc03c8544a30b149424d84c8a2cb459430351718d261f8c39d9170925725142a7842f10b224ac2bc46b58d321ad28c1c2e1051d460640a84ad0c0945fe0be8378a2fb04ec0ef4659902a157c32c84b30bfd45ee40a855f0cb212cc30351798d32110c35e5177934e45d64cd88f0a2e70c4c1b8517184221aaa8b7c4910ded0d960be82730bd61edc1bc436386ca01ec1b1516d901a153c30985e8a2d720340be8374a2d3185c2bc51678c0a45962b285670065458e31085fea2c318fc24d845709f9457e03a807b06191bc61398271164d1bbe377807f0de1) (ReplayFast.packedGroup 6 0x207a8f9c27306f147ae13486f6a33b1dec4184921924225ec2d4518d81de03428bfc26f128d14663908518a2e710742344139931225242f54137826e04e4425884e9197127446549398c8e24e227cc76b09f1459601b927ea2c3203c92749258936249266cc80f23390d961e58364934b20248c6499b84e24b124cac0512581264e34c92aa896b007c25a49918d2a47ca4c7c3c72489263640a916493171ff49144985901e45fa4c1c76322c125f640b928092ef203c8b94971809633624b2c05524d9257e133926092b7203491b4951878a47aa465c80d119515a62d8856886eb203c1ba46a78d261a9a091c03902451b1634a86c4842b00ec10a42138076084a219c03d086510c601e8430886b00f421a40ab806e02aa053c037014d02a601b80a8815b00dc05641418096050209fc04b027d04f6025813c824f00e409340c180920302062c0490189030e02480c2818f0124063422f809a08ba118c04d046108b6026822c825300e40944233809a08ca092c0390249116e027845a88bb013c22e4459809e116222fc04f08bd245e4cd8916925b266c4964863934a218a49ac9a512c9243e4d28934917325f445c48af92fa22ba436c97d10d923464be88d090f325f443c490d92fa243a426c98f109924164c78904916f263c45b488d931e2232440c98f110124064c7890c91cb240447248db9202236a44fc901113d24f64ad893c9267256c499491b92b6246a44ec95b1139251e4c1921083f726440fd48d79322235a497c991125d241e4c8895e91fb23f4483492991fa24a2489c8fd1225240e4a8897091f7254447d48d392a2234a45dc951117522c64a888b091672654481484b9326212a454c99311651ee64c687b890cb262c3dc4863930a1ee2388c9770e2107ee45481fa80c72194031485d90c6018a42dc85d00c5213e42d8062802b213c00a484d909a0052405c651079e05f41b987b710160dd438787b10e1220ac4d3899b128e17c21b8c80f06e10de6407837886e7203c1b94377901e0dda40fc809103d20ae405882a8bdb20342f645f1901a17c22f4c80d0bd117ae40685ea8bdf20342f746a98d261aa2355c6930d554ad602892b4a5531a74954526b80a649aa93ec81324f948be028922ea4f31a6c93c50938a6a424a953c747254d167602b859ca4a309dc9284959902625628fcc81323f1481e4099206a4071a6490151d780ae475a904c0532411474640a91d0a38f09648e34387813a0e1a8cac813232908e602a82388477015411d423d80aa08f2120c055048111a602b846888db015c236446780ae119a232c05708c911ae02b846a906b204c41a4833902620ca41bc813106d20c640988309073204c41c423f80aa08fa10fc043043d180e40a86028c0320543004389902e0e22303c8150c0d17fe40a85fe8c0b20543024979902a25e2104c69f0411109e34e8426819f014406740d380a2034a36bc69b0dad051602981448293014c0a4414780a6051a068c05101a1032e02880ca819b014406640b7807e02da099c0410265050e02981428d6f1a6435b46bb8d321aea36ac69b0da91b4e34d86d28da31a6c368421d80860872112c0430449088602182208447010c1114447808a111a222c0450889112e022844a88930114224444d808a113235cc6990d711af634c86bc904b204441252b780a24ada958c8092561487640a921ca04f010c813528f8e924a3a916c8152459480602a9200a38301148e0497592ea1c42962c17d232e45aa425c84b00294b0e94382b8a583032c04c92bf81361caa95ec4690d3a10943eb52bb8fae046c95c45618ac2158c01952b98e4e1c9405091baa56f03c428392b581360332959c05100aa0b62958c80d101e316a957c73b04220a3a956c6490c762c42955c69f0e4e08841534d318d261a5469852698936149427f44b5805612d493452a98912123c21350938ee212a428e4f85a0ce3e14195908c9efb3dfc76684f51ef9409e034802304413f1e8498f0d09ea4252787cf0f1f8e072c813502fa05e3f3c0e58f16a54f1dc429a87a48a731dc429c87a4a3b33c241fe8f0a8d8f1a543b287ff04561b1a477c15723b1216642c88eea54b1f6c39b86931012257446a89970d560cbc2ba881ea5470b843d048d991b223064c188c0a54312848b6529f80de01b40fb4181912a06028b9c27322e50a4e149872aa53b1db43d049239306248a949c21125254a6e189832ca5330c9c3eb5297901e09cc1e28370a52b15642cd52938e761a4c3f1831106a21aa4948c32d12c325844c188d8a3db09c48f6528f807e010c17b8277054d4a36147928b92be264445f52898e461e92943c8c911e94a16785832b1d99462e8c587b8918726944615283848a389a66eccdd00c54a0615f82c5071149fe0318cdd015949f63b78832a4f700fc02187a10e460a9a93cc76d0da549de3b982f90f4125a64b48991124149d64c18960a4e7204c40b82c507d149c61ea8bfc90bf263c42f8062a4df257c4c8899ca4db0b0411d488993262222930c16f24c1261e4cd89870f7121fe4ca887e99f3018c0538cdd90d2217266cc101027d32f631b86390c763372320c6410c8a3362659ccbd0c1618346594cbd997a185c67c526b82ce050a934c4690a41237e4c888dea4cf1f8c4c4c99113121ee2439c99310e549964b588f4a3e7)) (q (ReplayFast.packedGroup 6 0x4be24a9cc8126fa321200ac60919a64ecc3178631195e4ecc00a817d18cd00564a7924719a64ecc00a895318820eb41d5880b16dd31064208c6892a700549dd8952977f1ce49554b2d90da220a4a9c94512a6253c9238cd30c6218bc9d980150c1206841d683ab035606cc5df934525fe2cb25dfcc4d18822efc0f5854f0fca3a7c623865f18aa173492784c10d21311e29f8c4720554eee1de8c2ea77301d418553b785020e229d7c13b10024eba9dac5cd1a014ece1cc8cd2a76304440a2490f921e254a9d7c35106220d2a623cc470a4a3102669c5e519a6350a00ac01519354eb634484c6a7171fc43eb4015874a0052657d38b189a2dfc657538b8a9e232c9c585ea96df31a45fa8b6f062609c49d153ab892e1be29d4c2110fc61aa29d3c70f06f100562f2801486e7253c9238372a74b0f2c1398984a74705f41bb538b82fa31029bfc21106594de62a785eaa6431df41f08838a55710bc3554cd3908e334a428c851103d485e0f1932119e712843b5850299a7005464d4ca78eea1b5a15bc281240a1f2415b4c639002077c346921697370e043eb4b7f893a48d200acd43002a3492501c22b24551ee647287b8802b005458e4a018fde1ad200ac015271d170638585e888ab1f7c97c431b8db21b1a00ac139185e0c6c1f7933725c64e8c22a8805002a0ec441a44558c1233ca00ad3370c12481c9688759002a18243168ca718ce05f49c59198863704e41ee8835106e1f2439182b783420e2213ac08f006500569d18809243600542a78cd317363134250817d26fd00564049379140628046318c4d16fe311c11584a124da02fc4a5894925562324491896b27260ae415b85030d8e0c6418d827504de03a422a82550b8200529d1c7ff1a7933ce67993a510124e8c4a7924718ce05f44a88ba8a74b154468953a38c1217a42f5849d02fa18b46204cf39012486c679937918cd4e8640386d6a73f0c443ef9392a73b2004689539b8e7a476a9ccc161028504e609c8d428437086c35b539784560aca09cc139271d4e5640386d2a7271a543ff8988a7230f1c634538f907635128bfc76b22fd4e3697593030b55329e250849d194d4e2e37f8701078e0c5c0be837911f248d29c4c27124794dee05f876b05694de60be831726f14dde0db81bb1ff9486e3ee8d00827304e458e4cb7a43607c209cc1391a492e9e18b922a85eb01fc03d85e282734dec3048c2f027218b49c38ba71a8630bc18b83c70c12266c5d4877d232a20146648d1316da4b1c13b82f512920b5c46f822724552e9e4068cb682734dec91f8609185e18cc9c38d4326ee05f418b83c7101a204c4cd81390efa46543fa87c5100a198c67984a9131e17ac136870d12921cac4c487550fba2d5a09cc80d17362e9c3ee854f0d2a1ffc09c5377901a4dda9c3c38d18cd4dee9bd8d24a70b02fc3b59268a707113c2d65381a64a16aa9bec13b100217762a685dca6f70f74958860926f618b49be537f92a223e42f6537d87be30bc9be8ba9196f05f41398951131e23dc2a8894d246a128424e8ca70cbe32da9bec3dd18cd4dee1ee92b107be18246178c6726ee2ea29bcc98f0bd61c3498b537782fa09cc9bb898f0cbe33ca9bbc27312a2263c47b854f129a4da46694cf38aa2153c6795375827620042e69216a6e704ec4009216a6e3128405f876b09fd4dbe18b8372a6db465c1b9536b82ce051a9b4c4a124694d9e139898e91b7236c3dc53658952198a9b1c25d047d4d8603c8446a6bf05c42f1935d80f207da9adc7f10262165a9acc5970b2a4d5e3f68446a6ab155c2cb535380ea1522152c2a50e554d460b18142a69f21fc42d534d8e9e1af29a5c0750bc54d260c6933ca68f09c41898376a68b09c41ba53438efe1caa9a0c59b267f05c424785e0a67b12b43138604863b0c743eb533b832a421299cc09901a525e64bc871923c94cde401877510614cd63aa80b509d54cce3f28988a66300a4193532f82fa09cc1ba532d84020872995c41d08c94ca630f855925ee4b5c22184970bc205b42cd522782620c7c913859aa64f1ce42e687e10a9a185c498c42f0af2131c48c8930a64b24f443253238eea200c36b86d104be1be2990c44f026a171298fc25f04714c76218931b91fa018a98cc74b0fce2092220c74d08821ad298bc94d10c94bc63a592f0a62b10bc9275313812e032a988c16502854c3e0b985e0a61b05cc2f1530b84d61bca984c26b0ded4c1e16d82dd04fe08f2982c5a9260725ec4a45301a3b617b297fc31306e54bf604b80d2a5af1d3496b52fb90ba234c17752298e7248a2927c611249e232a8edd1db103d4be639f881ea5ef156430f84430b2545a621785cd0a9a1f848b452f582824bce444884ea5e31f9c35a520d8e9a4832977c09701994bb63a591e8a5d7183424e895aa5d3187c973c5590bfd4b963be9206a5c70f7c970c77d106d4b7e1898378a5bb1a9c96dc5791266258a96cc74d0fda4b5e22186b4930714944c152d581e20342955c4a1255645b2969c92312954b463bd9206a59f1d443158824a59b16cc2f052cb84d20202964c7510c622092963c5510c2a4b0624e85e8a557252c49184fea5030984112527f84d21bca936c54f24c312842f4524f8af224bc4a452458222050a91bc85d0b83234c17845638b8216fc2b18142a45310bc35352118e6e) (ReplayFast.packedGroup 6 0x4fde34c869b1a264fdc6874bc7978e2fbaa73c34517655396128824b1bfd538e01e803b1c0d5386240847d1cad536ea6d885aa9bf037c0738d62a9bb217c42d886b27bf21fc9ef54db90fe04a2a6cc039007a3672185c2c506150ce619c9486819f023c06742ed8f160bb2a6bd4d71c72091c71354d784aa092c70a549f8912527a73dce7b1bea37e43388df09cf739ec73586751ce139ee34586791cf55356447813ea9a71e7498554d19b3e16946c654cf8f024c2aa66c2ad1b15532e03e807f06d553266cd85731c91531e67d86db19fd2f2e36d8c96978f1b6c5f94bc5978e2f2c2178bc4a98b11cc42d54878d321a7ca4354c38a8a23526c7cdd11b960cac6c754c18a16119aa5fc6a51bd952f60a7813ea977013c0258dbaa9731a346fe54b78f8a1f4434d869d0b8a170c2848466a96b125c37a54b3a9661a2c3428e78a96739b43408e6a9207527448154b18e1e17baa57c6990d3e099411052dd8e7210bc96e54ada94a37b2a55cded0ae637d2a54c50d2795529e6c8868d1b450bf617e87a4a3831a6434e8449259e4702a52c68f1cad528e3478e74a9431a6434e85830891264e036807701ee03f44c949039be21a246fa485d92062172a4fc69b0d3a16cc23442ed855a0bb2a4ec68d0d1e39aaa4dc4d5293312342234c479092311aa4bc3451b5551e60209478a92b384c6d3832b1c8d524e24680f709b21522a48ce030d4a38f2a47cdf71c860fec71a548d847a0b5aa04c0f72811522e73a878d1c71522607b8540a90f098c110548582aa092ca0f54839bd2378c1958d90a90352046f483fd1bcd52061ff84011c5151fe7338e7b0b4a3712a3ec2f70f4151ee12d823aa8f3042c04891baa8ef1efc412547581fa151aa39c18b030e00ca10dc7ef043551c6389871b05b5250e23a841b0ae611742e9890d128551be1028326a8db1d3c35a4a7d8d4a29f2a35c41d089151a612e823ca8cf07f410e52cf8fd24b3a98fc6d7263e1b42a32c6bd04ca1ad25c6c5310a562e32a31c0f501fa13a2a30c0ed2625517e3cd87950e5526663ea8998931b1ca41428287131951062179440a8bb12b42ff538b8aae4e2a9cdd2c70c2a4e6a3d4c21111b51e9e3d487130f4d262e34a898aa8b71f542f985fb22ce0e22a2cc8051069515e0168238a8ab196c41c545382763f42a28c165028d266630384b91331513e2af85bea2f31fb48bc544d81c20bac05388691199512e174828ea893201c36854478dce1db43cf54458ede481a46dd3c50622236aa21d2751295510635384c7287f246c4b1543d84ca0892a1dc491089950e62488446a86f09c41b85435895a12dc223543388861d3435e833b0b354b5e316844325ae16542cd84970aae1782a18c0fb03ed50be2ac862326b550b60c6921ca857110c2cd421b8e9e086a472c6c7045625bc472834ca85314fc2a480f10a4113be0e593cc89cf0cac1094115822a044c3eb44e389de1c6427344d389c6134c395542782460d64a12c8ed11094fee238841b024a4fec21854238d8608baa10c003015146e622484450e9a46e29d0c5d90bc601ec9d086f6a83f037c01b804b020250769eb885aa8371c6c39484eaa43f05bc076921e8f231e5c3c8872aa8331d0c37a54179226224a28fc11d065615cc2cc833d17bd146628c851ea82b1dd441c42ed90ba234c17653e7a7ce22aa438c43111fa21c2a09c6f7282301ec2f0540f80fe01f41b4540d81fa1522a05c0750bc1502626e8548a80f03dc2a353b980f64ee2a02c13d001e08b2974c4ad25d1500e3dd87c70b2d5006389872109d54ffe5ab85cd16b54ff63168596a7f723f444353f982e217829fbc6db1a214fd603f80770a8d4fce23b885ea7e301fc18553ef849e00ec025815110c14fb613593aaa7d7056408085a502814fa62bf85890fad0a660498299016d4f9e454822ea78303ac9e053e5822e1f5a9f1c10102494f861008220916316e42f0406184b208e202fc05f00ba018410988b1110a21bc9efc1230012029a9eec10302494f6e28485bd08c94f6644593d790fe04929eac009015108c611888a911554f3604293cca7a731dc30d8c9ea7a301d42a053cf810a03129e6c0c310ea21a405453cb811e03ac06653c984c208829e3c263043d4f16188835106594f0e07c9272a43f011490f53c1811e02da9dfc5cd19f54ef63f087e317c14eee3f885c70b314ece06d80d920f50cde0b5833706d54ebe04680c2a557039c06e8f08a4e705bc0fb51739cc638843618e7c9a4f03bc162927313291b9642e89030dc9340e0b2836899d32fe43f28d0899a712148b94ccb83f2084a14ec29d043d32be16280ef06053276022803f09d104e61e582732326466c1ba4015802a18a41c68139108220ec64e4139802a18a409c938f1a8d0c5622785ae841b0c54106832e9913058c0a34c8581da034262ac12310fe222a00ac0151a4931363b4882a9883072c7864139873204e2487c3bd275d04e662086270c4604e432d865d0c1230bc4238ce91a2a340c66581eb027620042e685250bba243c348485186224e4a09ccc410c4e188c304838d027232746408c75126e1f7439e885098830054693884718810ade1f082b6988300546204c47908235124a9c3e1050248143e4838882730054617813918820e3431189528273196c09c8c8898830e346444b6f8fba))) (q (q (ReplayFast.packedGroup 6 0x193c465560f838e3b6ab06c07700ea0da2b05cbf706a230c2b04c7c70c0d4ede1f093b6ac0f153c24e85eeac0b099c1b455f7abea57dc222441f883e1112b01cbf906a230cab00cf3b09f64432affc54f0bdd0e063ea83810c0957f6a3386bcabf70b5c91782de8d9b519c36686b6abf3519437b86b4abef57d403f8491043a1ada901d20322df1adc8b786bc93330da419e498d931a26641c455f58d7a519410e55f392d61b22af8c2fb2bdf1d243d2434986920accaf6c8c911c157ae18b817d0aa2462c9b746a98e6e1f6c35455e9895a180aaf3d5e528e618043018567097200caaf2c565096e17faaf1c4ad016a57863aa84ecabbf1f6c683544b8e5e512c42c9436abbb0b8caedc26f255d512e10882712895576613b87490e55575e2458464a603127430a9300abab1eec4195437862650da09bc04b026d54f60a7953ca743125c9d045d382b2174aa9bc4712a6d509e0ab9426a5af1fb496b52bd80ae4af2492c73312490d964078364ab77120cadd494382b2250a277c0d709dd507e0a7941ea8671fbca195413892e504a472c7ff11c94ca63f69328a49f153c92753158fc24c52ae9c3172ba957163ba95d2ab7f054cae255b582ae56d292fc05324bd548e0ab9522aa5b0374a96445b88fa116a365c25f0d9554ce2429532aa4b054ca92542382aa04929e6c0d72799487e135921ea71f092ca1144e7849e139a00ac63500294e1632393848d2f210c9c741fb8d2e07ea358c2650d61552e28692d4a777122cadf412d825a4eeaa23c1612a95332e1228cca93271c544c9498b8ec6262a9edc743288d4f3e24393daa767035c9e7429d84c20a7297bc0dd27654aae07492aa92e31fb497b4965829a25c24a8c25b12c91dfe40789508ad310842b440eb81d61dfaa35c48528d5033e07580cea943123ca50541590065052995c4852655475e24291d6a38f010c8e355d584e20f241b855d390064c7a7a2c1bf03863d12ad1c3212b45574647b894d0bdd4dc6327937088831bac22055cf895a189c30155cd8c624c62ae5c8f906ed495e1339256ab93098410e55c788fe03a442746b189221ac2ae2c5a5020a05023bfc08f27961dfc06555c38096054c42f4a01843a280410f55c180fe01e4181877306194afe27a80dd10d6219c480887308b2003406242d185060b4495f55bf8d9e119aadec0f10a1a4bbaaddc2572b73057c42f44318e921e8a003c03d120a217c0038430ab6f03bc98955b5865604a2ad9c40103e156c620082f0ab5f0ff417755ada6461bbaa88c1b92a21463e134918eab57027c04e872aab531fb4ac455a781fa09a43ce8306ab4b03ec2a455a3863e00caad0c2690df107f607e854080c307f4030559f8a1a03c42a0559d8ee212a4acdc7470e55566639e849d0c2a131a92fc16324bd565e18b834d24b60dc218ec80524f9062640b831c830b06240c291baab2b1d1c25490932b270afcac8c0ef1329563e24d84c6a817121c23342dd80f2502a16ac2dd0e460b5215ac75f0569112634e86990891563607692eeab17157c32d85fea7b304049ec53e3829a4f8aac4c7430d6d4f962b58124823304649f25587898656060429580ab0b1bbc8bcc74d22f1560e03d807703ed560606b80a8aaff04ac2f1557d8b3e1782abdc489010154b6046952caaf3143407880ccaaef15ac2f148b182ce22c29ddc0270042006401693baaaeb505c22e46cb8d9608ec3b986f68d631ac437a5573892e178aab8c17306cd55be243850908c955b62488448aad7125c2f053d7a71e350a4a0c21d28da08822e9c5d327ae2502ab4c45d0b3e051aab3c41d090a1112ab2c77d247e51a416b556381c613040545561810e02a2aafc8050cbe549aaaec26b0101556e31195598ab21812a80c0d107be19a2448c8ed11214f660a693d92a01555e0b89544aaab059c0a2555382ce1782aa8c17306d1553e2448464aa9b09948d4554b82120512aa4c5590c01551e3bd8836aa8b124c2f053f3809e4fcaaa1c01900420202aa0c017003e02029efc86927bd5096a1281288023004400484c510e202a2a9fc4c5015154f602581b7196d54ee24980fb0a8154e620f8446aa6f013c20d931caa6b09ac37a5533883a334c23287770da554c60aa93dc812b024c04a872aa76316dc9d8552f8926059c2db85daa8cf0964a33552d89ea030a9d7c1cb275d507601c941c88b7106c361845aaa57101c150830485fb1d2417e53b182ce4ec2a94c5570b91141e283850f0e5522ce238841b08b210c4459890aaa4f1dec41c52d18a3212a428b94010efe53ca659c3b512ed32b632f92d085930b2465986190c3632b2164c60f19650afe15f82c90e5554962d2813eaa47040c1958122aa4301d403e85470e8e1502a8fc511256949ae088926aa31301e48c4535d82e24d749fc551d848a07e410a551b84d6098c35b55198a264bbaa8bc5470a8254563a384ecaa271214289932aa31f03f48c75511811a0302a87c5a51b8d543604b91baaa1707ac61d5509878e2bb2a83c0d91b0554166c881591be9540e0a69501820204f2a7fc4930bc553f636d8cc6a9f71a645f554f9823646eaa72d4e11cbe11e473a5283a9ca4a0c70954f782ba05546d154f581d653ce04780caa9e32184475835ea9df037ca76c087014d4f2634c869f279153ae0b685870bc553a607480db1b05) (ReplayFast.packedGroup 6 0x2efe3f08bbead031d1cb4052298fc248a2aefc7e12bbd4ea639d93a8a43f014490f574b892e4c2228fc34f0a3d489e3e19226a5231cec9d4821125215d263a387a0ae8f1b9c96c57459276248c9c2573fae7e4b8aba1c7392e715d064019194ae7f1dbc8ca83df05f249dc90988032dd61254acf47538ea623da8b6c4930a811bf62a786130b82207c37e86ff131225248b646d190061b42b9ec3c7078a2b0ab9dc5350a2d5bee39f96faace71d2cb395739885e563ab9bc6e70d715cd642c8370a69701e49a551878936461aac7c5252b1d5cce9c29731893625d2b97d097037e3d2a42bc8570571473640988050fae17248e6972d82ce5cae08a8142a9630f1ca585297862e4a5ab94c27306e110c617b8430ae4f107422353a7a2ea47ec9d3546d8fda51b2b92c88127c551f63a4877328f95c8e3b8851a8e671ccc5a751af902a1a6c3bc91ae9697183c30d8b4aabc7110caf157218c4655225d2c2e517495c7e3a3853b087e1e8c24b8594a74f4e9c2f856598e7a5962a8dd51b06cd5c76223859aae3705d490e5719adee23cab8bc80f04e21cd44a357158a4a44e2652c52b0a623292b89c48f0b351b563b686d4ae2310a42cd44d185ba1342b87c2770ee60bdc16b53e78ee60b629a7d34f024d08560fc93e704295c363a291e8979b0eac5e652158ee24852b85c7190e421e82b84c07700ea0d9ab83c7672c295c1605784af09d533ce05f8cf2ad535aa4b42570384f60c0ab80c7c710615bfe139923aa8931de4a245635862e0de2a58c317101a05f4b1796352961582632e84b32c125a32089c11302915bf63a487a0a47748ec1b856fba71248ee91d881ead9f1db4b67518b8c9a462ab7cc72105b159a60a492092cd15bde46b832ca4831df492056f580ea0c1a366c7bb0d991b563a186e70da95bce2f185c4ade320148ca55678f7649f236ad5670da917064ce8997131225142e052158a6a4852b77c115029157ceaf9893aab8f212cae356ed8efe499436356eb85aa097c98356cf8e865b3ab74d6e506f15b9e24a8540adcb05d499e564d8cb65932a58d4b106f15856407827109365852b71c25f047d462e1e38317101e153c0be962f0be21c2e387870b23162612b17c3c7062e05f4b1756e185f24a9ab6fc2fb254d5b763049318adb74a2c95756d985c20d3c20c56d7862609c4108837729860cbab6ac3cf286d450e2179142a4270be490956d3931225242f456d18a8a2572b67c6e70f415a1e40a86271cf25a1c7b156cd8ee620543a39646acaf252c2509656ad9720cc41a877b0cc55b2617c82d4ad8f189ca2e56c58e861ad2b61c749054d58ee34a963aad8312b4ac556bfa31650dab5ec6272bc55aee2a293a2ad7303b406656b784b60c1a8f8d1f12c254cbe1e5932ead6b1f9c35b56a98e425aa2b59c65b28895ac640287d6a36b5a448da9684ad5f1d1441256ada72623ca199c3330fad5aae2ff81a10c0d4e5e13782e3272d5aa62af865b0c0d5a9eac587212d095a963948604ad470a2439556a18efa5152b4fc65d2a4d5a762a29436a8ab2014a2a51fd8d2a1d9411591fcac970edcb25569ba8761134246879e8d9308ac3645699a3f61702b4bc53d236d5a563b9920eabb31dccaec5595ab2a4a9ab49c8130efa483ab48c8050cb620d29f8c07927e15a3e409877d235d5a3632e919cad1718d48ce5689876249f28a4c45722915a1e99c91acad0b196c9035647895a189c99e922d0aca159cb23872aac4b1d1c29a9624ad0723e49bc50999e9a3ffc0df9098ad0314d425484e8acff12840be83b70c9e4582b3ec53509524cd2b3dc48d08993156080814d18a959e60b881f6ac6f55cc24b9636acdb182cb3646d18eea1b42b3bc48f0899461e8c3958eaceb1f9c3a586bcaba309c41db95d0ace7011402186bcace320142df566f81da2652b36c63924d94c562a79314a61b532c986566b810a4afe23c92bf2ac558fe24d963eacd3159c99e5667895a13aab32c6950ec612844a35663851a431aab3d5670d6932fe30e8613197d598639287d687030c5c3ee8380acbf568c3eb56558a9a58ca3dac70d0f6a0dc2301c4b30c050e062a6965486470a041c48323064a0e0439084b9096e57ec02a8032acbb00fc02081b4abff184caff565b8902217aa64c7c10c09393ea648e4eacb3126c4a356578ed6251ab2ac8011349594e02a80570dad22e611688b9111d5946309964f8c9e49b2b26c805289d315662a813cac2705f4b0956338d2a58cab25c17d2c0e592647c92fea53300bc0189298ac8f0a0c13f8032ac8b149cac75643901e0c5c8f688012315590639d86a6ac7f1a543b18946ac7b157c3eb563b8ec625cab1cc031087657d2760c70f06e93afe76084bf1d7d58de03d86f8ab97572cb03563591e617bc3858988ac671ff44c456318eea200c369562f901e25244a78989248e1c341bc56078c22581ab16c17d22c158ae85e8f1b03b23f4ab14d4150ddd589e05980af019557462a7817d0c221274ae8916aac4b12a42755623805e063ab10c119031d587e89584c11d8546b63a391acac3b41fc79b81bf1fcd586e03d80750605586607a80b6ac2f420481081cf1f8158563a08946a06b099c1814ff59e2e3f3c0ec90b89e8b3d148468fc303b23c2a7a2cf451fea071c76e4f1da06a06e478e56138a9e193c25085f0ac23)) (q (ReplayFast.packedGroup 6 0x10bc39c8617230d12960f581388633041cbc585270fd659446a4876f0fe2341cbbf86930fb21eec49391f92d0a30c4635863527023462083d78b0fd64d9c5d696511a921fc468387bb1a52041c635817d0632327c48b8c3119d61dfc47c961286331fac694978b020e31ac9b38bad04e61fc4683854f063259fc67543198fd6041c6358d292f165a843f88d070a4e5dfc3ec83191a3219340be854f0c1617342f593151292253c666892f248e59149a284292f062dc218cc7eb2ca232b46a441078fd634a4bc59367175a5a8429396511a921dbc3f88d072efe1fbc3dd81070c7a129498a8ccd0e8e249c64f831919d6197cb13431983d61fc4b36894b12464dc429183190f4a1e7c1cb961b2ae5249e1ee927c894b5e2c3f58d290a4e59446a4863d26ce2eb4b5087f11a0e5dfc3f787c10b961294675966d0632252c345861d92464dc2252cd071a52182c32f96272ce23334319946b0c390c6631e87c10f7602fcb36894b129e248c44f9216820f5e2c3f59367175a5a8429396511a921fc46838a9d15321e04bbf87d90f76346493e83dd193e30c409d88010c9a153c40686930c1617340f59375262a24dc49f897b23f624b44c3889f12aa593c9bc895b2c8a041c18c81e30d2205ec252842d109602ec4938532af171fac59053678fd62c84b5087eb0fe2341cbc58c6b26ce5e6c694518b9002462abcdcc312f2f153c305817d0c7a17acbc7c94f248e4dba9b3c5270fd659446a487bb23f21facbc58c6b2ca235243f88d072efe1a4c3ec86350cb64d9abc6c07900fa07dabc5c7eb2ca235243dd9204ad43149c3f596511a921eecb4456278a6a12a43b890930a2e589ca359680ad3f10a4b22568b8dea1e9ab28c7eb10820e7464f56458a9a59122bdc54f085e18442bd56458b9a15e28c3c525230d57ce1c98c6aabab57cc2d753278db62c6a963c5cd1a31187621791448a4f149c41d85270fd620f46a145278c3a211c293861d258e210c67352c78c3a4b1c4218c9aa58f18743f8978b258e5e5cbbf86930fb24c9cb228d130a9a190c2e695d507ba319c9a48c2eabab5e5c3bd95d4ac8b32b4bcb53758c7a4dd2b08cd0b270315342e69348a58f4b1c30e45278c3a149c963c8431639149e293932718ce1874423838b1935149ebbf861d0e6e1f6496385270c26476cb2851f19752465464d4527a58e47c430e85272f2e1f643df9327185e2ea4692968f16da1864b7d532790861872963d1f10c3a5e5c3f88d01173a1fc43dd968aa3e318744218273079602fc30e85272f2e1fc43e08d01185e0c5c8f88d25095a189cb63933d2b1618d40ba924f1a2547c62a786130c9e263a30ec5272f2e5dfc34987eb0fe21f643dd8d071a862c8430e8c9f23e234a4993969f19d6191c96392052d4231ac9b3cd190a9a17346189349901e0c5c09d880127014b1e3f587c116422eb4963934918d54b1e3f587bb2d3e33ac3e083cb258e30c2993c7eb0f8247c46948b210f760ec41ee83df18d62eb461892c72d1a33aa963c31704e6191c05f96c7267a196c0ba8d19249f04ec66c51f1aefe1cbc3f58b210fe2341c34987bb101a493c675875d094246545d692c707ba31ac13991f0a58f1cbc349875d0a565e32927c7eb0fe2341c59087bb122f1dec2a79195233a20cc5d6863507ba182c6359367186118763f5978e8a4f5e5cbbf87eb0fe21eec30e8d071a862c84666872f085e245c5d6877d249e33ac293849b258e34a4308961123c65912963c8310cb64c9c68c524fa49e1274b468d28a49f350c65692c6922f1fac3f8861d1a0e5dfc666842f16425e5c3ec87bb122e33ac8ce8cad2d1a18d468c8d290b9a493a48bcd431a0e3334217872f270a247c48b86172c894b1e68c8531264d187630e92c6ad1746544228c82a58f1fc4bc5491d8c9a4b1a30ec8432d165e5c58e8cc91a4a1874bbf87370f765a3467388472e72326c48a9195123a5e669c28ba8ad175dfc39b97970fb21eec3098843163a33248ed965111965a2c67357978fd65e5634b8d48af271874914926f103d5e464238c9aaf1f21246a1578d901a1284b3686391296248c4a384ff04da02e41c58c6b04e609c45d6924116e15e2e4218d00aeff1fbcbbf8847073a324abc2c65d2f095e263b991acaf0f0f7c93e57858966181abc1c0b52d011e663cc872a8303060443e57818b6e1762bbfc7ef0fd634dabbed61b23b95dee07680ca95832b041728ab2aef31b6c69b53ad8a4a126c993485d9196252c48c849d085e1ce49d693148dc7217437157779196510c5df57758ef6145abb9c48908d15dc6259865d0bfd5dbe31181992a915af621c96bcaedb164c0d38598ac4356acb10576b81f20c32bb4cb2d27c55d9e04b818eaabb1254aae50678422419abb2c7430952110c29a862d09c95d8e10383268577096c10182bb047150164918502916f223445b9404aec30214060575f891e011402880ef24ad44fe346913ea69f0564081934e824f220c093575d81ea0c32badc3bd02763fb2bacc4a90a6a13924b8d2e90d324ca48e58970993308ac64c5317901a4bac2a89316adef115410896f713394d0e140934289931c3c26457578aa2192c9305755885204742cd575382025072ba8c49d128d5d3e42994670da55d365a4821117a108561228214ad2b205cb4a56398e9a58e28d6c8152359) (q (ReplayFast.packedGroup 6 0x4dc5d4877d2d0a344c3218c2f02764e7418b83c719b205d411487631a7a200c36b86d32d4247c4227848b03d616740f186051132188c4bd849e84532c741b28d25026e2ea43be96851a2630bc09d8317078e190c66c817519ce4e7491e83651a4a23d4479892312f649a42ee8cc9243a340209bcb1d06ca349413983cb094623d446481370cb65a1465693370eb2339c69e80bf057208ac6174137894623cc4bd88df11ea248c4648b1d079609cc1b28d2515262a3c689852d2d1a339c3b580bf26f64e1415c8cc9044e08a469e87750dae1b4c22786d9026e4e746174137848e344c32188f312f623d4491927506ca34945498a8f026e127c0fc92cf2652350c3548d348453091c05f876b0ffa115c11481368a5b200c6178d3d04562e9a251d297185d127e68093b523cd04de32385010a0614a429684a3093e04dc2d785ad0aa61744ae34365996644c41d28364a263311c64d4cb386ca32cc1cc8c6699670d9489883ad16da0e9464d862f07564c645f98d350fc6084461791ed29864f1242cccb310b25772898cc2f1a02182cbd383652f5618c41d58bf30fca5eb4bd783a517e6326c1b1835122615ebe1b283ab17e6153c30597a70cbe2c74673817d078e592493057ad9a02344c8c58b1caf573404bd383651992232c4a79247074a326c8f683ad16d95e9e31c86372f550d961b2863b0c7218dcbd357ab99ce32b4689436586ca2db41d09199af22350a1b2d19917e6350cbc883ef0c1e11544cb8545128a26743ef86972f560d9458e57ab901a47c44028803185e344c69e83110aa258ca1b2c365270d46668cc839318cd46666a183a716da4664307899b16395ea64238d42a33330bc1e38b1c9d833b048cc57a79a26339c6568d44af4b1a7c1208e24ad131d94b4447b3928a1ecc9304ba7878e2e9abd1cfc107fa3f0abd0c1b91e9d5e7e2ac86232ee15e766448418af371dec290578b985e0f5458e57838e8a4792b5ac6e72d695dfe2438468a4ab0f7c92a47f986261f7c91d46558ff2195441555978276565a8fac7fd23e9597e08388150e4a12e4b2f5661902a598430347f78fee20aab9dc7c70bf620c2268c4d103694cce2a793328bdb193c2f6528784e64dec943916aae731fa44125733815e13b2b98c69b0d321bd2b8cc99f2dcb49d49d456df8f5a0ddab50c6d70da6108caeb5689878a4a5c1159287056559c618989770fbe5c62921c2772485595e1358366aca3099410f51fd84de0b8c8fe5645887a166a8fac76323e9490e3be9242ac7b02440195613902a58f232bc3cf0cae20aab08c1070086010419e4999820e01c4021804100de2662af9c66310614dd678a81d71f99332e254973a846307e41188ccaa6cf05f49d187b70bd517c62a8817d0be147de8fb93a4a42f1a4c39c973124d147de3db85f0a38b05f42509193112e47ec8ba85f10f6e47ca13dc69304f5461e27281b309d107f63cf81fd0f41338646491f697fb01e48e2946292b71b6490a49558c8e338249fc3cd07a62ff249dc7710a2d245e14880e1051d09ee39d917e820f041c41d810704f60e744238ca0913f18f442e47f196f60f245c0427b92aa09ec574827b180e09ec08387f11906186444f87d92df6149e1d38b4484f7149c3dd91f90c6a49f41d8919504f61dbcb428917113e5dfc083873710121a4c3f887c112762c145ce8cf5183e1dac13980bf062e04ec66c8175267a5ccc658493b8a4e1eec93e83b104f61dbcb42889f020e186449d8b0b07022b4a49dc1070c321fc413d85270ede5a142ec87bb232a245c278977f12762dec61180bf0b9a5a1c9d68c0e9277041c30c85270f7647e431a827b0ede5a1444f977f0d261f649c096fb07362d6a13dc89f04f6041c3f887d919ee322c30c8c25161e5bec1d08b5e922f227c13d85272efe1a4c3f887d90f76245c67b8cdf23f232b46128b0f0c6a584248bc89f0a4e1dbcbbf86930fe21f643dd91f92d0a5a3460b863519b633549c08afc913f0e4c4aa827b0a4e1dbcbbf81070e6e1fc43e087bb18b2313c61b861924fa47e4b4291952d1a30041d88adb0c6a315c5c08c490b9a153409d8801017e16ac49d893f1232227cb9c81e52dca310a13dc9550f761fc4bbf86930a4e041c40487370c1e09ec48b827b020e5dfc39b85270fb21eec8fc86350631245e2508c83124e46546278b05173a09ccb2b923484f71fc413d8b0512aa245c13d81070c1e149c3dd927d195a2ba41d88b0b124e2b4c1c08ada922f09ec57e47ef908e31f2252c84715d109ee3f881070c1e5dfc3ec827b094a245c3f7817d0c7a4de248bc73723b51fbe6568cd4894b09ec2528cad1891129613d81070a4e1eec4938847195a31f213dc5270f761fbc48b84a504f5245e2a7863d020e183cbbf87370fb2245a13dc7ef0c7a149cbbf87bb12aa256c13d8c4918ae30dc2e696df0f7b4c54621427b8a4e5dfc3df87bd0f76249c13d8c7d190e56742e6931518ed256e59d89271689255642381068fdf18f43f881070c1e149cbbf87d90f7633d42a887ef0e6e245e0be91db0bd51296b44863d020e183c4cd84a48fdf313c49387eb908e320a252c1070726211c1ce8c3686334a8430991da820f1facaf987eb26ce2eb4139880f0632327c083978b0a4e59446a487f11a0e5dfc34987c10f765a348fc8ceb0c6a1dac25296e5199a) (ReplayFast.packedGroup 6 0x528c1f58cd91c5651841568d7ca9470aa439387d307d60e225d8c69b0d3e0aa41208e1517621a6c34f82a904822a0c1fe8e16976332845d5c38d18da1a6c5d582a92f892eae154836d0d361a7c12083ed1c312df63d0979495075ebc541978b233252e45d894692f5e5f0c202841308222a0cbc58e271c7237f472982ab16fa2eac1a3948b1b8e54bc33d8e84976351a4bd797c3080a1044541978b29465eec7138e391ca60aac5d5884317615eeebd78a832f164662a51d7af073e4b3cbd7841315065e2ca5c817323325c241b38dfd00fe1524a5154b9af5e2a0cbdd9199082652e2be2cd41186608ac5d757c38e3a1c9c208840505ad5f06541978aaf7f1a3472c57bb95065e2cbd754b9a97239f2730d7bb1cc15edebdb8deea333466419157bd88ee11d473e549b8d321a74a4d57bb9cea1b0c70f57b98d321a74311862708955ede6f286c31bf95ed623e84831cb15476703951d1c3551a634d869f28d1382672a86a51c115ece3528d939c1a15cc6c957b19abe35942b98d4caf5f0d8c1d58a8ea95752ac6c85743a73237f2b68cb8b1933326460554d38d321a6c24a94d295872df45c583bd15855846ba18de6993b38843468de495071a6c34c86ef04d6319c37a807d06d2125c38e87150f4a105c4814a3ba7525b44a1b49c98e4a1f4c34c8715007e584454189c913c23274108979914755eb624b97a6af571c7438a87a10f4a5204bd4c26b18cd5e9e1349730af371c5438e879ea2a71a6434f9152af33382c6aa84c11c0d5e4e6af84c31cad5e460d58902af171c7438a84110f415de639b9792ae871a3471957359aa6379c1468de2ae6736a46b881bf1b91373e6e58dcf051a3542b8ac4972e615a9612d9200ad431f4c3df83af034a0cf2af6c07900ee5cc2ae3c16303ed55ee71a8e0f051a359aaa6ce291c060a346ad550d849e094c70054bf8d361a7ca5f54cd88521662a5fc2ff05f208eaa2ece051c760cac6cd45ed894217b2178c25301ca0bc2a2dc4d9088d508e73286851cc14f5e34d869d0b7211a29dacdff0d4a386a0c2c18507114e762c591f0a73352fc6f153878346064495c52698ffa4c5a92cc21116e9493e39287152e65486e34f869d24350e6e1cd821ea497097c90052238d321a6c03c80770de5466634d9198a43751cc91651f1891e11228d7c199025606b495c5199a3321b6c6a051998d3234e214dc6990d3e0a6c8a9c261043d0fce138831307f60fccb9a92aea2630c4c3f1827104224abc46c832ca24f383c3528e5a9a8b1c943e886990e2a1a743df848d091e13ac2cb844a9a7b0024a114d358d361a643774d2589e20342689c1112a19339e24b86f299b338ec71583fb1bd53326a668e2699674d2c638c4930a8d319e24a9730952b2a54347868d229d311e1918bf390862ea6bbc8d3e96db21241914a95a16a1a248574a938e361c8c3d04a9182aa07c200ad795107a0052547ca8f1082211c6a44a8f993e285641d8ca0931b12742508c7092db124c92c4967890e0202471c9691315226e8a98f6509ea453244cc55f28b9154e402855f0aa51d66259979a8e1b1dc402b80510952488a354d2cf0bc51a5e3ba88032ca517763b887190a0a1e7a2e8c4890926145a2d4c55112ce25b48fd893d2eae19fc2d445af808655322a9c05300ae1722296c2bf1329140e50a8a170101127e084939886f3015cabd4365907a2124650432386f2319c1918c9b07325ea2191c379270d005654883651a4a2a541bc8c67002a33248c0945b071e0f749eb401586f2319c24f837918ce0d946928a951522140c29684a316da0de463383651a4a2a441cc818d2f160e4c6a18d4517e6186c32e8455163a339c4cf801512460c8cbcc452d89760de463383651a4a14b41cc8d430c361a5c32e8b1d19ce14fc00a97148a5b0de463383651a4a2a545488503831a2632251c379072e319a24fc39906f2319c6a1919907ba1a5a1d4c6172e8504de09b93d686f304dc1bc8d43188e0e9464d4379826e1a5a114d22b2bda0ae20f1c317249d04de1b28d25026e2ea40f1865d2c124b840ba83a883c72c741b28d25026e2ea43be96851a26190c617813b273a0c5c1e38ce703c6089c91588e111ba238c4b59175127a47d42ee8d3d1a02200c91f91f1075247b40ba822916d9078e67383651a4a04dc5d4877d2d0a344c58e8c2f0276078c05c837902ea06e424f86270c46332429f85d9276a14948568c892019127e67383651a4a1df4b428d13163a30bc09d8a951522127c1ef8c9b09464cf43008605199214fc41684b70a4a5a84b2f8d3d08da2fcc1b1845706a2449a251c5670ab205242ec93b51f9a405492586832019127e3be883305be1f1cb524379963a0d94692813717521df4b428d130c8630bc09d939d062e0f1c1d4923f05be34f4136845706f223cc47b897b113a16b434681de87532c741b28d25026e2ea43be96851a26190c617813b078e0f7c64d81eb03be225c8ba936e83c7339c58e83651a4a04dc5d4877d2d0a344c3218c2f02760f1c0f187090e1e09c45b683a903ca226c49192690a06332422b91af1a790ea61388b6d0e1a2c741b28d25026e2ea43be96851a26190c61783c702ea08a4680938124361f946a183a917e508a667383651a4a48741d68623199214fc6a185250c3644e41ef979083c7339c58e83651a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x33662398e54845f0a6c64c833f1c9208bc6f68d3319b23674703832b02ae5364124804d29e134ce06c80df1afe357c162808f01aa032a66cc22f07fe37b2455c46f2f6a11dc1abd3d71ca908be14d8c99068a36e46ce8e07065607e40ab94d90492089c0268cd90032008407f8163024621f44418885115222bc476822f2a3a0d7c455835710c2463c36e8e5e993336740ab82491c0e07e4195822d1152239c1ad4be984924f2470381f9045a22a447394e3009a32646f68c611a6636740ab835911562fa44274d33a792381c64c8ded18c209240fc822d1152239c24f8db902a20d6a64cc15b1c0e07e4124822d1152239c1ff835c98c30ca49e48d331c0d0d5e07c88ab06ae2d425f4c46f2f4e53924f6c69b00d6015c4f697a71caa1b0c72f4b519cae0924026835b11ce23ac454822d000207e44308e0729ca11cc0218261235239521abc0f9049201341a2835719b236e400c802101fe04246ce94d90246220c430846f25965392455c3ef18c2381c0fc83fd1c5a0ffc4558ded11522d4464c8db891570ffc6f688ab1afe035c5f44cd9868a4d446dc48ab87fe37b44558c611c0e07e466c828b09ce348266cc3ff1bda239c6308e0700b20fbc1248cd91c920cfc1ad8d33865634860d28d9c99b30b14bbe4c9982c64772630c29b1c5a03940708bf19bda2fa60d48d5e970b2e141a2824906b92e161a28249009a1f143e987cb0d361efc47388eb111222a45a882330002003c0a0813d0b3e070c0df81b71cba35fc6ea95bd1cae039c430846f08a62dae95e8e5496a309241a2822c963320a41ca4add8d361a7c15482b10482386a561c0d901ca35e2541c041270d278638e8715297e278492587a0944f210464949e18e2a49dc90989c984be319a4e0c6db064525f63c4832287b733640db81b91add0e5634c83db186627044f0839512fa0ec45418a2715962b74b9e8b6b1586272455a4ac387420e52513c39507420f6c1d8897d138230cc1e883c7170a2dac5e1869913c20e545418b3f139308448cc89c893c331841e38b1893830e341cac39513c20f6c1d88b5115862fa461987270fa627045138aed078e061461d49c187b60ec438e872716a22b0c16f8be912fa30cc54187d3077a0fd44e08acb07120d446898db3068e385a5f4c71d0e4e2df6028805505bd2dae38e87270d36468c9e482d696a330cc5a883da92fb30cc1ed839d12fa2d461e883bb15d925f61ce897d15860f6a4bec39d072a0f6c1d8871d0e4e1a6c4be91a305ae454c17b979492fb0e544be89e19b5215b45be497d95061f4c3df833d18660f6c1d8871d0e4e0b5c16f8051021625f41fa950918750fd61de83b315b90e561d283db18660e541fa83b319410e561d68c3307b61a6434f839504462d441de89e115952d461c78ca087eb0eb461983db15061a6434d869f18c22cfc5a8833f07ea30ec1cf8223178608444e48dff233209025a8c3ad18660f6c5a8839f18760ef456e4b63868e36ca5a8cb3f0d323184541869f044632645e149e187b630cc54183bd13c235f455a49e18d322c624e4ce031c260cfc6d48dfe87cb210c61a43db98661a6434d83e507b627246508407175e0be48cc94b893930fbc6e88a8e8adb1a6c34f825b04790fae1f58de887b7525c1ed856d16a20f9c4e483db13c20e4c5e849e1908e2daa2b6cdd10db22df21edc7270e3a525c34d869f07b60b6c16c8409233208f46d48d8b00f637f459181b9037e37849228dc687b7525c1ed919916a10f6ea4b89c916d62024393871d25662a0c3e886990d361efc1ed919907420e745e18b3317e22fb44f08acb062e1cfc13887db271248ec47a88f30c1249d49c9921b0d4e15b45f4842917c605f42cd849f16c52dae4e48dd117f60e745b54cd99b56072c6b94bab8b0e176a5b5cdd113922fec393871d292e1a6c1c98b6b1ba227245fd8393074e328c54196a107ce33624e4cdd113922df638e871516f927264e48bab06522a0ca578d21072e3284b018b73290206a4aa64d2193922eac61d83512a5d2eae1c68c6c96c7042c6e982cf1755042e020869f0d3a025c085803296a31c7439382d71b52394a4e4d6d1292e4664b6883a106da525c69986992da20e846e88d3b0d3e0ca411183110e4e1c74a4b92b3150636a416b84091a422d9c5b18b5100e2011463389c896a3486c0d9869f0d3a51cc90d81b116a12d9e0be863d0c1e4db25a8c6991ba234ec3ef869f0652088c5418d8f036a05f43048b632df6189c3118b6716a25de45ac56d186da0ca439394971ba22a0c38a83af2da20a9c0d683e728b95b4638e87270d362dae8d18b6aaa5f2a0c1f38e3a9a432ad451d8b1896c72d8c51d8d209a7734ec51d8b74a3331c5436c9277233152e63778e52a94709c491d549787ca2eba6e8c3ab150637441d28e3b07320f9a6e8d603074a32826d4c69b0d3e097c11e4d338d321c5493b8c6d1a722dcc8cc8a3a992b21cc45081f0976336bc6e386c31b752eae6e68da9068a37425b5c3e705ad0faea4b8de487cb1a6c34f82a904822eac1f583e52f8a38621f5c3eb05362ec464a822b0d361a646998a8307260e5c5f88b6b1afb0d4464cc2111c0532565d8869b0d3e0aa41208a831c2e0e4cb014bb197560aa41f5829b0d361a7c1208699192a32646ff8393072e5d321f5cbab05522a0c34d8bb12da2) (ReplayFast.packedGroup 6 0x114e0098e3d02ae23a41af440b802638f40ab88a5114e23a4468840b1c0e0a6c716825308a20ca41af4451802638f414d8e2d04a6055c01c86990d361a7c34e94af044647541108e5f0516386c03f93f305d6395415684670a1635fa205c8a511d2055c127832b06bd0e460e481c51cba56f46bf4013872237b400981a107f31a1c72d4391832a004a0b2c19d1abd03260378142802705946f6801310d237540648d5f07220d3c716439181c20e44a7641659baa03246af8103002621fc434815529de048c1c8832908a103266ea810308160324009887f035237b40aa81230652521c703816507f209341288e2d29a6397a0b2c0c90d361a74237805d2f52397c45584771b72059472a888f08ce21e4278850b275e35fa205c04d08150fe66ea8103002621fc6f6815502460ca41fc84519c5a10441b143f99bda05546ea803901ca217c43b83f91afe5444156840ba8d2386a1fcc0391bda05540728dd5019252a472e81bd080232da064c0c929590e4634c869f05160a349e38e06845f1c9438a829f036613949e04161af26068472d40c98352357c00980bb10d206540d58dd51cb65e4cab040bb97e2395a009d469111600e470d804d019236e40a686dd02ca216c00983911cad004e0098e1b019236e40a686dd00720134445816510b6035408080bb045e357c07080df02c102ee15480d51116242c2498487092a396472a8e5f2a4a169436180bb08be34946bf40139c3603246dc814d0dba00e4026888b02ca216c06a83910026395a1c8c0e901ce05862d78e2c802705846af888b019205946dc8e1b116a242c1178493090e125472c8e551cbe16949c786c300261172117c03f1c3603246dc814d0dba00e4026888b02ca216c080811d0f8a1f443e987cb0d361efc1178e59296e4af472a93eb2a4a0d1c72489671c5a039406d8ded1afe0144047819329f108be70d80c91b72053436e8039009a222c0b2885b02e655f40b98101029a25940a083471c92259c6308e2c82cb36e434d869d08de0594bd48e5f08ee395423384690a12142c2cf8e5d1afe07644b241619c3603246dc814d0dba013401c87c50fa61f2c34d87bf045e058403e817302de39646f680df10b6059423a94b716d508be43a807901aa216c0b280f101f635fc6f681bf2ec1059634c869b1199058670d80c91b72053436e8101009a222c01c871d0e4e058471681651afe08bc72482d7068e540c0e693131ba908be0b28d7f01c2216c237888b0f8a1f4c3e5869b0f7e08bc09f859f13da4af472e8e5508e6114c2288e570a1a2bea117cbe91cba073c0e18dd5045b06546f6416581c221d4bb081d703b239245f48e5c82c303246dc887502c235fc06b976103ae259c724416182c2059472441619c3603246dc814d0dba013445a888b00720d1c116950303f207340ed8e071baa3974021822f2b7a058442d416584ce102c1628caf072e0f8a064c3911c9203241fc8e2c81930e4472481651c36013401c871d0e4e1a6c34e82e1048e24fc16c8cd915ba01e406480ed01e2119c6f68e571caa0554a624add82ca0e447248cd91c36091c02680390d321a6c5a88ded02aa2b725a8c16507222d447244cd981aa31860728b511bd924fe49f80d501c2036c6af94f31afd24fe70d82470722392470d804d00721a6434d893f15bb216c23788ab2a6a397a49fc1551bda10341f1839306c52336a9a94e487f3102c630439182ca386c1d883f915ba0aac6bf8e2d01de233466c83950822099c154903506c20e4449f4cd98f8a1c7441948cd87de58121fcce1b119a336471682471a76395c07483f90f1a0bba69dce1b19b238b4123871d0e4e0ec416b8165119a1f1434c869b10660fe41ca88291cba552c69d8d7f1cbe036c24a94cf05dd34ee45588b512161a749e78e550d864e3c00995689a6720cc1ca4cd9882231861338d028dbb091c1258e2d1cbe534c36e4be997d22d446bf81bf1bd92fa65a88ded01ca06dc42d8dd52b7a395ca8c8cd896a310340fb49ed8b3e1a6c34e85a30b4e3964bb98e5492cf102c4b38d7f01de0b149898dd5036e49cc6f64967837e4f0c6f648e7809a092c42d46dda94a16be6f6834f82de0bf620b9604845f1a7c34c8263043e1c7434d846f045e397ca69930b05fa395c2d78cd8845f5ed4a70847701fa0de472a40f981f208bc1a2833f1b723924130c16306b508be14d822f04c227b41a7435b881e07da1a7ce5f0e3a1a6438a869b0d3a27c46168c2b0d86270472a879f090e494c2348467180e32b4420839484c3381c1a787d30f7e05a46ce833d06562eda117d7a7092a125c72b86891cb105860718e568003092402686990d3e08bc02086dd17d234cc4b38ded01f205a4630816116a20d6c6dc88e711d62224454822d000207e44308e0704c20a746af80d71afe0144085896d0102375472c84872b7e39524b3cbe91a661b74124804d0d321a7c1ff835d11ce23ac454822d000207e44308e0701be0a746af4161845e05840298be91a66010412480f918c22d441ad918f11ce397c454822d046607e43618e071caa09844b34d338296056c6f68c99882a47725f4c22f068a127c6dc4b519cae2fa41948b5117e3039c0718bf08dbb1a6434d8d331b720d1464c8e5f18561b746164c9988de5e9a117c29b19320d146dc822f1a6711bc45597a71cbd)) (q (ReplayFast.packedGroup 6 0xe6c43ac1951aa11e2e05c878b11561a6434e8491088e12ec024869b018a21ec43a88d310d202a445a80fb07363564474890103ee01ec37a49018f020fbc17789e1048e355a474c8810d3a1a64ab6856b09221a6c379930b048609946ad8d55007656d44538d4d119b4e746b248b58352358a3c5c491114a1e2c0d4846e91571a6434e8491088e0aa492588ab1c3e0ab41588e311c9a09a4207878b0e4a1c5427580f3266a0c0a455c2a9249612441cd88a5115600dc6ab82ad1ab1229634c869b114922ae45580fb0552492c440869d0d3255b42b580491c2a0abc70c88b51c2e094c4538e21273a05c46ca81f72b6a0e74a578dfe916b03ec45648ab81f6012415682b11a6a1e7471588ab1c5222b620692729157220434e86992ada15ac34f8249114e38cc9ce81711b2e07dcada83a12ca23802453c4752b71117e34c869b0d3a37c4246949b073611242238d53097600dc04280d7015221ac4338873018a0aa422f924b1bca0ab46f388a58f3a49fa22fc881120215ac0248dfd08ee22946fa939d1b224f8c6d5845f1bd2055c12b885e88bf51a46fe8477089e5edc22f859f28a1229623b80490fa21efc2e595bb0b2e37a419c8de304a2570c24f8daa8b43000429186830b4237dca5089028f171a6434e84912ada18b422345a18b42000236ece790b4a370a2d0c0b90a4606a42d04641847a4a0a2d7c0b90b4306ac237447f8fa21a6434e87bf0896111c247859688df1c9434c87150d3a13ac225844700d63514229c12b150511462db866288171e9437742ed8fa21f142e28e6505da39e21fcc71d0d321c5434d86ef2f4e1e921cdc6990d3a1234a2d4391872a1f143e8869b23ae172465e864086af51fc1ab85a10b4636ea1abce630b4e37020b0c05302220582176ce831b8616949fb427589124f5a109c7c50fa2042e02980570b8900060008ded02160fe2000c0011a41059634c869b188d048e0288274821700040d88d9c81f305b4aa240c998ca315c22b8c48817704248dd40138e2a51da007c0510215001634d869d2efd000600080131c7a094c1278e2d0536381a000c001002638f40ab80051b7204040648d5f01f2048c05d800e81f3004c71e86990d3e0ca41958e070546088a064c0051b72040402580011cae004c71e815700721a6434f80e3001e048c194832b1c0e0a6ca5782231c5a397ca72828b0f160ff491b400f8202012c72b80131c7a055c01c869b0d3a21f4441888910c211bca7284731caa11a42cf8141068a36a470d40058002395c0098e3d02ae00e4029816506ae220c07c80051afe012442d8869001e381c19595230246375407f80c902c31a7c34e803f2c79003e0008e5701f200e40b280131c7a055c0028d7f0092216c43483571106014c34f869d0086003c194812301fe040c0198dd5012203266af81612b01003e009829b1c5a012471e815700721a6434f91d5295e088c70d8e5f05160bb2002c0011cae03e41ab888302ca014c0098e3d02ae00e434c869f019238b40028e070086344c6ea810302460ca48ea94af0446386c72f828b0546239c6af8869045900161ab8883019238b40008e5701f2059402980131c7a055c01c832b2a46048c6ea8005001e344c42d803f115a357c14682128193014c0098e3d02ae0a6c703832b2a46048c6ea80ff0192344a07cc0131c7a035407480dd01c6039c7168d7f1abe37b407c808f1c360b0c0654357800202ec1ab425b84b60b0c90043578002395c0b280131c7a055c01c871d0e2a2184027804d0092395470d8d7f06ae01fc24592011cbe0b0c71687a30f160c8a1abc0390002395c0b280131c7a055c43080491afe013c72a869b0d3a119c9eb85131cb219c472e416588de11fc23983571cb10006009811d0fa61efc0b2833d053638b471e83fd0002375408180131c7a0594194839102ae048c44288ed06bd05961cd8ded002638f41ff8013000237540818e3d02ae0594091888511da0e441af439b802638f41cd80f90ada386a1cdc39b1c0e00046ea8103002638f40ab81650246220c4368e2d0352357c146822c873700046ea8103002638f40ab81650246220c43686990d3e0a6c1118e2d051608b41518d5e845b021c07080a682cb00046ea80131c7a0e440ab811d00721f143e887d30f961a6434d869f0d3a1efc1958e0700860a6c11094af204e088c8ea82a31c5a01fc72f828b1c36357c070804d29da21ac42f93f311563954a6092ba800308b400080df02c900060098e3d07fe004c71e839102ae1a6434f800106520cac70380430442409c11191d5054601dc1458e1b1abe0e6c0538083010a46ec6bf8111262636e41548b84873721ac43788d308a10e4634c869b0486095c1298e5f1c5a1e7424a86f28003004c71e8157081607c41c88e490d361a7c229886b119e0e6c2d789511c36000415495b71afe071c0df8e5d1b724ec4bdf45af802604743e987bf067a381c71e81571c5a16bc0b2805f80720a3405393df1386002c02f885a8b5f1c9c38a819d054d0e6e34c869f053638b41cd822323aa0a2c4c98e1b05d60aa415693131afd0e6e009829b1c7a055c01c86990d3e0e6c1ac942711d60014004810110c206746dc88ab1abe397c053828b2ca10e6e1bf80430e3a1c9c34c869b0d3e468c70d83451b72014c0888d1302860b6403d839b07c5) (q (ReplayFast.packedGroup 6 0x34404182a92f0e0e5433386451ad2384471b828d289911be062848d089215ac34c839b01f613c4022871d0e4e1a7c9ce81710a8e11bc45297a903ee0e844f0839d2ca21384040824300be15c6068840905ad017e6b68d4b1af635e46ba81572b6a0cac0708b2d00bd1386034973088df05c407d871d0e2a1e84131c41503ed031e92981f6818b13c43928715018a4e7424794a108fe470427580c727961c5438e879f047705946c540c7891e0fe2062c23b07f21a6434e823b088e112406380ed0fa21efc062816927f908ee03c807d0922031c062c7150e3a1e7c11d84f10f8a07dc97780d1232a0e5413186670c8a03147384263af7248b211dce750d1239f2084c1a309d5031e6c587150e3a1e7c6c180c58f0e0c8a042c001010a031400080c70892123434d84f123ae1a7434c956d04c601f403c871d0e2a1e7c0fb83a502c9031e00080b9018e08ec3e887bf0212117e0d5859688a31f1438e840f1065042634c869d091e5284084844684c739d427a8e6882131c9438a81a909d5031e00081a50fa2526c3df8597018e123407d81710d321a74223839b0212098c0fb43d7874e087a1adc833151d098e03480fb09e2151c38e84152e625d22084c7d10f7e02e402287c50fa61f2c0ca92ba818f123407d84f10a8e05c41cd949b008a497c121924500a61e040b886990d3a111c25d869b09e2475c02287c50e3a1c943e8860508a2031c06b958110de234c0fb83ef24a6102441c83950c8a38dc17780b90e3a1c9c34d82db1c6e0ab4bd240c79ac213ec6b440c58d3613c48eb8def09ea13ec6f88df90d321a74246844709760e6c6a9958110d62204224856b29361f443df80c51b22165c0da93e3276236aa062c39b1aa6035c01b848d0892011434c869f273a04c46fa8475018a36acae182430442378cb9882511bf90316095812f0172014c92292b8810b000434c869b0d3a031c0428def23ae121422384bb018a526c1cd85091bee354c6fc93cd03b236ac9eb866b1be9031634c869d090a111ca35869b19a6475c05c871d0e4a37c428e949f0b7a37d46d580c509c219f46fb40c5897615ac39287151aa613acac0859110d65c946c8408580021a6434e8109091a0e6c224844709760d6c6b080d7010a56044338873018a4f342b580fb07ae36ec0b1826303ee102472543d7ab0221ac44084ef27c6375c0c88d9e86b71234224839b293602e4022819500ae1f143e887d30f961efc95c812b0b2e4f5c95d4109800206a42d740c7817200042d0845f0f16031c084823b8346069c23741098f16031c73a84770e4a113c38e80b90a361c9c34d81091c9a08ec2b68e611c3e0b7c1588b948477393473a80b90e3a1c9c34c87150d361e8c71882db055e2e4c5ca86db172d04266d087250e3a02e428d87d30d361a7c3df84090212254473093c31c7e0a6c705833d06562f62084c409007239d402480b90e3a1c543d18e3129d20954084823b1cd6056442f886b06b621eca0e8dbd01fe4c421adc6990d3a15ac2b8844b1cda12ec27095811ac508ee0b787250d321c5434e848f2942111c27580f303ed042673a84091c7e1e241fe8c7a818f1c743e886990d3a1efc246949b01f61124223856b0976031cac093cd10d6219c4408873276608ec084859702e207dc1d2826306b60f5c2078e392e9205921ebce2b1b3638ec14d95b51c09098e3e2871d04c5042606386990d3a123422384bb2b02219c43993b3279a1f1438e810904c70ec41eb8d32821305a411d848d08920e6c07d80b9008a0424131835b032204ac09892b900d20daa1adc417081a38aa131c1691c520d6c71d4109a73a5ef406386990d3a123422384bb2b02219c43993b3055221a443580d7006e112402480450d3e042492f920102620884941885b114e05446e04109809202e4034824310b6229c0a88dc102122a0a11dc0c70d321a74246844709765604433887327660aa4435888110d2035c01b84490ad6012405c869b0d3e0abc1568263199208ec12e82590486391c70988a72b6a39f49ce8da684c703ec23b825510b6052c131815703ee10242098e3a84c70e6c022869b0d3e22341318053257204241208d9484c71234224839b008a098c9ce812b2572015471081531b5d22360a592450322098e34d869f1b2a363411d825d02a23662063c39b009235ac23b80c71ab2036c12a8263111a058c922488d891a11242b5839b1a9e06446a6887b829a5d4a131c0db091a11242b5839b008a35441318d4f03964ebc43b8881111a22aa131cd51011a095406d847701f6012405c805324be058c95c80ff02123534a0e81571ab646dc1318d571aaa0ab40fc80c5271e22ec43d40c7873635ac24684490ad602e402281951aa2023413080c700b2030c43b8881111a22ac6a780532572257c0848d5b02ae3532063c39b01f6011406382a92d4a355c36182b11aba103cae3840f1aa2098405c87c50fa21f4c3e5869b0f7e26dc8ee81692575031e24684490ad60e6c05c80451aa2098404680c710ee220444688ab1a9e014c95c80ff021204946a6426181f607440e58d5d04c2353a3c5c4910f16035c06d88b5073622946ac478b8d321a74248844709761e2c43588772b0222d41cd88a51ab22334062808d10e9233615482ad2496355a455d3e3020a3534a9288cc8f171e2c042808d116a) (ReplayFast.packedGroup 6 0x4f8c2b1839b0ae205846de86851b8515c600080ad2942017c6ec86851bb9158e00080ad2942017c6b38d511a9e19bc9d88d6889cf21a443f8d3d015111d61218001015a123c12997311c8d0bc6097805f01ce039471840f3815a000434d847501e60bc46eb44759b02527c6c442f18d3603ccade8e66825f04bc00080ad29424e7423f84bb23e215ac02f81ef08a6359c06f84e71cca11d41788ddc89cf000405694a1025e359c38a939d08fe1c9427584bb091e1a6c8eb80f3293e4f5c2788d871cfe370c0ec93cc88eb017c00080ad294204bc2298d6701be123c38a939d08fe1c9427588a51d0607bc0aa8039097611dc23a8d872b0221ac43493f311ce095c71194691c8511d600080ad2942123c38a939d08fe1c9409784eb114a114c7418d6703de47c42b5805f008a014412d8d131c4652146e144538d0e017a1fdc0df05e354c4596956083df000405694a1273a017c3438da4825f000405694a1273a017c1cd82f1033a00041cd80ad23e215aca50805f03de0fec34286791b0e377473f9531293e21f4a118873025d07be02f8155033a03d4000839b015a47c42b594a1091e4e7402287d10fa60144047825b237603fc08d816727ae02041c89423048609a40f7941d08e611dc73a41ef80be055400080ad23e215ac0288045011e46ec07f8125110a23b4baf869f0d320a741cd80e703de382c1958e3e87f7017c00080ad073652843438e6c83df03d4000839b00be016c073810903de38fc047825b06b2387c19f8e4d066b0b1406542f19b4a1a146d042ed8d321a7ca6b829d25050bae7008335290d02b600080ad2936527402f423b8206507205dc053017504be0dc952c815b017c00080ad073652ca056c23b0d3a000434c8491088e017c392871509d622940568e330d0238d2056c23b00021a6434e87d12ada1efc2cb812b025e050c00080450476124434c869d088e1f443df956d0b2e04bc9ad94af0e2a1c94275847505da017c452859109761a6ca5b846f19a6114c6e08e0d051a02b4437886911a6228c2738e4107f60bc48e782eb0f0206fc0db82a9244636149898dda89cf1a6434d930b0f0256c223ac8a50d321a6c121950d049a091c3798e032d2e37fa229c453051a1a047074453a976459423a845285db158c02f423b80021f443df82ed091a11242cb812f0256050c11d44538d02399211dc00105da123422487d10f7e165c9ad8699008a114c05c823b204e46ba11dc05f0d36000424694b719a6139c23794bb0736158c000839b0476017c06c86990d3a123422384bb0d361a7cac0886b10be090c320445380020bb424684490fa21efc2cb812b025e017c000839b091a1a6ca5b8cd309ce158c229805f01be00dc34d8001091a52dc66994bb0d321a7422384bb0736011434f805101e200cc0408083048615c22c8c0e501be35622b8c46f10b621a405485639aca1a046b344e7af7a398c2418e6888df05740a78dc088a736143408d868723013c0268e1c86af1b7473242eda966017a11dc03b006e3552084c0e72a0d031e73e950f1cd102ae70b8b631c7502163e887d3033a046a02fc0850002017c6b980c7021202ac6fe871d0e2a0a6c6f387a112f902ae06381091bfa1a6434e848d088e03c41cd949b0fa61efc6f1823b273a02acb9a975f29060cf423781b50a6a4bba055d39d1b221a6434e8447097611242b58d53008a0bb4441886d115e02b405580e10016379c273975f1bd10bb66c8805127c636ac68981b48477031ca4d8193832637da084d49b1bee04240c9c67f1be904261cd848d114a04246a98de701c21a6434e8447097611242b5939d2f5236446f48157015a21ac4408129065252bca4141098d321a7c14596512e69031e6f8890329421a0c6fb40c58f0e522a02fc001018a031c07d805f091e47049ce81710d321a7caab81f70212151c656839d0742104c111839502ca20eca4a8bf682131c7438a84150f4103ce28591d6818f017c24791c129424e7423f80450e4a1c5427580f30e2a1c743cf87250fa21f4c34f869d27f208ec028808f006603340c9811b27ae16dc28b405f891e0fe4bd494a1273a11fc24788a5073603ec8f8856b02e21c9c3e986990e2a1a6c3df86ef0dea1ac44e4853504860cf4153805f0e3a1c9c2b881f6818b000406280c70212526c176921f0b5d0bb634e86992ada124422387d10f7e526c2cb8191243a05a407d869b0dde1bd44e4853500d2114c0fb869b23ae05a43e280d12f0e199c24f856306ae0e446e28c151c8a0d14712410989220422063c0c705d911be34d8bc729f50bb60d587150f7e209438e879f02ca39d43418e8282131c943e886990e2a1a743df8449088e4ff43168108818f000424691c101f61f143e880c70a8e08ec286850b0b7e1a6c0008cd3091a11243e887bf2936165c8e086990d3a111c974944705da0d5c685860f1a31031e24684490fa21efca4d859702d2011438e87150f4216bc028925323b90316022871d0fa21c543df84f1018a1234a4d80fb089211bc2cb81690b2216bc0288547018e1e822c8c0c5293611bc2c885af9b0a19fc6c34591891a03ec22487d129361efc2cb81690b2207da2d0c831151d164607d848d008a11243e8949b0f7e165c0b480510102090c34d84f10d321a7422385470d62003c90e88a507360fbc27887c5019a)))) (q (q (ReplayFast.packedGroup 6 0x1a6c6f48345185902b6262856f1955017e24394b6801f016c6a981a5001e358434d869d00be35a40568005021211b2056c0010852003c6b0805f1ad2527cbd88d4d015a353a084c5131ac603746a540ad8b3e040402d8d5300b24f8c43e8889027e21d406a81cd039635746a581f90a26358c06880e9058a356202fc00f1ac2353c02d8d5300b201743e287d10d361a7431a805f0b3e170c0b8848908ce46741ca95771a9a04049f1887d1112192409f405f9a9a040400084290f8a1f4c3e5869b0f7e4af424497b11aca168c2e9400f9a9e00043e287d1089e106c0078d4d0202017c31a85a70b9204240a08d4b03b213ec05641418b4e000420d805b1aa6016402e80d528c24bbc27880ad08b2076c4898d5d11260b3c0a08d57068a22b46ad41098b4e18d4000841b0f8a1f443e987bf1aa259840e780ad0c722c2202fc00f00b6354c02f8d4b0212358c0748d5904b6355c1178d4d1a9e000421487d10fa61efc0b781710536356cbd885991aaa0cf419594e6845f016c6a980d504c504266b4805b1aa6017c6a58051001e016402e80d50f8a1c743e587152b7a143406680d1002e042425d822f02e2124c0fb85472f0e591c333422f9a9e3534080800108525ec49fd41098a1a353c6a68101000210a4a9d97b11aca16942e9405f801e3534000841b1a9e017406e80db1ac635640f38d6b00be359c08486a5053635520f4c41703ed04260008575086a23f444393e280bf016c0d58d52801f353c02f859f0b4e16946b48d65001e352c06e80f91ac5003e2cf805b1aa605a406a87250fa2003c1178d63034e07dc07486051ab21144332405f80be358c02d8d53034e1a0c6b3405f80b6354c000841b1a9e016402e805f1a96036c6ac81e71ad606446a8810504c204fc447890d08ba1b0c2b68d5680bf016c6a980010836113c6a780d50f8a1f443e987bf001e3544082805f015a13c40848d690b9259840d3800108521c943e887150f7e13b46b3953b0bce35942c9856f19e104260288041000210a43e287250fa2069ca8b921b09261714331405f801e35440288169008207340e78d5d1ad214340fb81a701a20f7c90d866680b7017406a800101be036402f805b29be352c0f3825b1ad6355c0fc8d6108361b0c0848d4f05d6354408281b703d208bc22e9417297908be0fc8d61000210a4392859f0b4e16946b48d650a1a124c0b68bab2a2d07a602d80df0212353c02e94df01b2352c02f825b1aae079c6b581f91ac21b0c1758d51036e07a4000841b00a203543e9869b0f7e353411785a51aca124c92b829b1ab60cf46aa832b068a2ed2175c00103f2358420d800f2b7a35346b481c30b4e08beaba89648213037c02d805f29be079c6b580d91a96096c6ab81f91ac21b0c0f480511a2604220f4c0010d321a6c0218a770d4a3552084c05b01be017c06c8d4b04b6355ca6f81e71ad607e46b086c300021a6434d829b1aaa1a940848407162a07a464741099aa21a6434d8d5d03762c5202dc05f000210a402d822f0211016e02f856d01b2016c1758d810002017c0f38d8b0d3e1a6414e8d750d4a1a6c6bb86c31a5d02b602c805d01590bae000805f03ce036402d8d8b0d3e1a6414e8d750d4a035402b8005090e04f428482eb01b2016c243813d0a1236249eb86751b090bae6c4803f0f8a1f4434c8d6f0b86070c92b8d7b0ada35dc1a28ad083f3142c09e405b833a016a0f7c0010852382436193b480b7023c02f805b245d04f634d869d2815016e047805f03ce1a7c34c829d01aa1f1438e850d0a1604f402d833510722c64729405b8d3e017c34c829d03ce023c278850d0a1604f406a81ef037a016a0f7c25b00021f1438e87270fa61a6c6e68dcb1bae116c0fc83350d86244441c83891ba6319445d8395079a4e3a02dc69f00be1a6414e81e7011e13c4286850b027a1f4c3df87c50fa2598412d805b01aa0004214871d0e4e1a6c19a883907120e5406582a903de4ed43528e0908b63814361891118ca22ec1e4823283df1a6431d8b0c827b017c12d80d500021a6434d8e251c22377c7338e85027a1a943618b1483cf1254452413d8376032c1628e50815b02b409f412f88361162079c8b9027902b6447890d08b1017e07285911586039c71894a90cf638da000c00100be04bc056859107360bc2056c05f03de05540978001015a528427384531c6a56cc2298001015a528402f91f10ad64e7423f84bb03de158c6b383fb1bba01140798dc300a64ec46898e7f038e361a079c001015a528422981e71d060bac2b18d6703de47c42b5805f283e070c23b80f283cf114c00080ad2942017c8f8856b273a11fc25d81ef0ac6359c1fd8ddd0e2a1c9427584e702aa04bc0f397a9291e473c33d8e7f2b7a4ec46c381bf1b850bae00080ad294204bc2298e350e2a4e7423f87250ac613ac0b084752f523a0a0b0c25504ae09441758e2881e7158c0f78001015a52849ce847f097647c42b5805f01e60fec6b4949f1ac103ce02f8001015a4e74a50856302c2222c38a847f0e4a13ac0f784bb23e215ac34d80f30ae204049f181bf110652f4436859f2b02334c6b04571800202b424785711cce4f5c6e24571a93e36ec9d88dd68ac700041cd805f015a5284229868f1cd9139e4518161800202b48f8856b03de017c43f953129424e7423f84bb09ce) (ReplayFast.packedGroup 6 0x11d61d589de88a71d4401f8045095a1894276406f95360e940374369815a29ea037ca9b015a29ec00b8a1f00de2714947883f094501be50f8453085e01c40378369008601141d5847513be0844862445380822952207c42f0422432a1f5c04b25e9010600b81450fd201020a2c83b1535005e0a28017154101060378041008a01cc1f585570bc218bc2ca43eb80820114317859a856f1d0c35e429d853a13b201ac69324cd00662a8932526e5005e4dd803507d646540208045006a1654037806d007e006400b807303ee06d415b818f236a178215bc40f006b00d430486230c5e18b415b8a1f0742114a273d2350e1e4d9a229ca07153627145368a3502fa09c439f863d232e5b7c980403580de01b41f781f7006904de39e9300806b0fbc09b810708a615ac020804513321f542cc862d034207ac03780730bc21f2403883ef06d200640a1877d055200d4418448583a6072c7e8447f9e32073c76a40358b3e01b401f8035002e010c02280730cbe16cc06685411e1e11fc2428f051d0e3c2c76a8f111e26093c0a884c101c654da242c1cb011a3a5c7e592bf1f9111fe8148eef205659ac74f4417a3b25e8c0e5902307fa408209bc41708a6281c4ef89f10c5e182454d87df2df627149478845026d11d64ef835113e1114e3be83eb10620104022859507de4a7c20b806f00e6178400c80170cb6063cb2e4417856e103e90283eb808201141cdc7bb0f8e166a1c4d02518823f121b9c64328a50cd60f583b71f8d0bf60be82f186e617aa14ec4a90a8d05160a28aa084c3056c7c9414584c205143be806f0032005c0398a55140e27c40a189bb031e5a142ef8a650276010402286430b9a36fc7b890070aee4e020a2c26114aa01bc03985e3140e27c40a28a1f05e232b4532829d108e2a6a178c145143e1df4037806d0082006400b804505e22994b42814303ee03344dd8a6d03d605f4787902d0ae63dca178ca4113e20bc48f689c5251e2db2178c63f0b9a27c4400854d11e625ec2d5813b137505164f8806f00da006400e807100e60f7c9719195247e20148d08a8908d2051453292430a9a17344e2827105e2290422b90f320120d1c89a42f18c6a582453689bb05d7182c4c7429d815a29ec3f086930a9a590c131c3ad13890986550826112a601cc1c6806f00e201b428189eb07c200649028805073206840c681451496296452789b50276183c1de8ffe84c30e6454d8aa112a60f843be828100de01b400b807100e606840ca923f106e48148d088052bf60b7c2ef850d0c322a5212dc2df247e08f2117c65d019907be39f94a283d31a4c4b988bd255d04f63f092dc82475b6c9d44109885e45c2056c7e72ce502ae02a80510e521c8416f408581de5ada02fc4852e4d017632d92e8801f1ce4a20400580b6003c00281a91b550166284813c800b003c0d6800f033a0014007805b000210a43e887d30d321a7c08d805d015635cc6e480dd01b60f6c6f88de709260a740f3974303660354007803f0ada016c6c8800108521f4434c87bf1bee166c2ba8a5327b2495c1f54005801e02140ce81a900b601640008df51b2235cc6e48573020203741ed81251be221f402f8005111254946f74085801e021402e40ab8352003a02ec03f0d3e1a74091400f80b6000421487d10f7e003c070805d03d2017c00280ab1c5e379c6d88e330b4a5db40d5800108521c9438a84ed015a38d2055c1e900ba017c002805b000210a434c869b03ce02ac2b6834f1b5637d46fe97b71bde1694686829b273102ae0f4805d00b602ac2b681e700be001414d86990d3630ac6168c2303de031a055c56d03ce017c00283eb021202ac14d86990d3608bc6e38bb1028234ba117c25b045d02ae2b680ab081e477212dc00108521a641a28e1d1c4e4ed42d28d0e80bf1f143e8805f0b8904262b681e700fa05a4a5b829b000a042412d800108521f443e986990f7e37046e38d8d1b5a36cc0a0851e84b71f4400084290f7e1664117825b04c2389c1a28e4684c31a6467a814102762c0a12dc0010d32364c2b98da729a21a94687422f9c820d1471041098fa2000421487bf0b321a6434d825b1b2608bc8b981091cf9096e3e987bf067a1a6434d8c1b183a2ecc0f79494845f00042b994d1184507a602e800f01c2035c071805b01aa000421487d10fa61efc6f88dbd1b0638c4735825b1c3e07a471f8345082a07dc0b485991b420a6c19e85731c160cac5d941e982de07a202ec00f01c2038c02d805d1be238c40b882fd04c2122400780e300ba038471880d71b06096c70f8dbd0e3a1a6438a8e3f068a5e9c73a822f0f3e27046154261801e038c02e805b1be205c40708e3123ba105cbd6800f01c2038c71880d71b06096c73a8e61045f003c07180e11c62035c6c1825b1c3e36f400084290e4a1c5427486990d3638fc1a28c29181a1a9414d979882131a94614405d81aa000421487250926042402e953b2a2e05c431685e280bb0004117800f01c2035c6bc81f91c5e106c6d8810902e2124c02e87c50fa213c428685c91c6e176c2d3856b08b222cc48584c510fe38d49f185871b2d08be084841501aa59e40844141800210a435293b529220d146d641098926003c07080d700b6035400084290d321a6c6b98de700a207e40f3825b1bca5edc084925700865d0c53b41099b56)) (q (ReplayFast.packedGroup 6 0x10bc96d8bbe916f01f49a9488b84ca09ac19e4045878a011201ac313006921de37396c490e35c4c2cb4133a77a2fac3f28cfa821f5564302810f02651c1e3a2876f0f3d1c0e22284470fda165a079c69508ae2492060c7070e065b4a005d563098221c2004c247116e21dc0608009001603ca41fc83f2f2920ae3e487b5902a222a384c3cd18990e2e41e83230e1220ec618863b13561c2441d88f7104e1fec415838b151d1c2638488f7074a21043a28825020e0e641d689bb186d1c2638487b5108226bc3178c82935f0e94384c63b135623dc413883b151e30c43fd882b07171c2459089af062e0c44635838b17ed26be4c2838d18d51ed63da89988fef0e945e647b590821ed441d856b11ee179441389af0fee26d44db83a5075a0eac4ddcbcf286e2d124dbc6330e8e14d49098a8e936b1dc42f289b50c6614d44dd95f1073a26da4ddc827151d26d61d583a513691ed641d88f7135e1ed41d2839d074231ac4dbcb71286e574c5dc47b5908226bc61b863b1082153c47b8827151e1ed43048631075a26342f4894b18fa31dcb838b44936b2e1c4bb8bce936331745e093a9167526be41d884107320e3464f47f7907631ac42083a5186d1d863b087f6933320f41914915812a02da1fbc54512290fce3f1821107e644c494d83f72d3a23524c9c4a928c603bc669851a92fb1d0c3d24973901a5d42340d00b0d02402241fc83f064525c601d803d0fc61aaa4b6d43f22e1259e19788d90521257e1a28c54927f1ff422b87630c9612842a8892109f9004600891ae8177004405d4913802225b2488c01124352436008965e86f300441bc490b80225b32480c0112c8d23f600895e691e30044ad148ed802251ca2b0c0110ac123a6008922691cf004495d48d38022459a466c01124a512ae00884aa8b8f00442e348bb802246ea019c01100650206008808084630a341184475917611d488784c1220d11d6262847491773aec75c84bf1d6d1fc63f883d3079a300245cc7d12e22000245ac7db242122be40996b08f9b1f443e387cd0f825bba456c011092647ba0f1c3c703c522ae32193808dfb202437e48a7901a4cca452c3d11405187612b861c808b0c4c022489faf660002449c3cb250d223e1e591c4911b182c44f488b8fda25c242ec7df2ded1d9e305885c86331f7418c4657902e4d0a091c27102450fd63ef929a818b148c06243bf877e0fd2122c7670cad08c612282308af71f842bd48878c9a4dca097c471025d021616180848eb319743ac401b87be006a0c4c10703111fce08387f28aa7196c2a94885901e57aa2e0c80d0b81112622491b890f72024b2c48798fc64a422d3c7e32dad157631395e2803709dc92040038982001c43580a90006003400d445983b2053408085a708b25352058c011088615742e384ab016213b20c2c0110e4e061243ac1b91dd121ce033805700a601ac3dd87c10fd25bca433c7130e32146a422c84110762a7c1d28a22907307140eb8fca8ff33abc85784c121451e2e74d84c320091b76343868321611b1646594432451145e97592d3130509a690a92a704d214d43b884a90a2e565424597308d73485495382690a6a1d1c3b884a92c4a139407a8429000223c4b4a83028c831454288872a867b041c19e461d87fe0d7a2f3d18d0a2a56422efc6e92539174e95b80d1019a151c2a080990ee6566a2dfc6450c722c4a2d7c0112ab916ae0db813e88b321e448680c3001a116221ac41b08e210d22d2c07900ee1bda2d1c6c512d213f22c8c0df2ac115c601c80371d1d12d604b84b4855f0abc15690ee85573cdc79682ab1e99158e39a826f05ca0a3a229c271062608443f1873b133e26744cb92751182235c2a29171051e245c94d832f06ee11f412981570475051600887cf2492483a056c5cd18ad01ce1a0950280e31f7430991db2bfd01b601b80df2a79006e01e84c108f24c72008c011073a006a022c7df2dfd010e39484e8802f0b94aed40118022005c01fc84306450076195905a8023004400dca1f108e005e0568a9a80230e3400889f1002e27545038a7b252e4994229401193e2005c4ea89df06221f8c35080ad028a2a844d78a9b140e1cdc00d8273252e0f143fc89c511ea23cc2a28563042249d446088d7254a1aac19796710522245c23e815706a60044a0e401b8e6e1dbc3f186a1002e01b401f801b003a010c022807100e61d24af882fb0a4649ec15386f504da1ca4401923f263e4cdc1d8850908ca5a14a8b8609103e1fe44cf89b113f618744ff451f8c1a0bc2056c399074a147c0568017003601c403982390ae2200cb1886f907c649f22b8c39900e2147c05680730dea15c43a2876f0f420b842d18a070b2227c22d1c01713a91646544857784e65a222b8c3a516da287a200d08f080243f22b6c7e326fd158e53d8a071476271228fc1451541142e1d491e32cd9140e11591f489471d143b787a0828b21040a241e98e7607a20a2c145074a287a23ac4c32209114e02180450e861ae422986d90d8e2a22229c043008a5cda1b4c3110069098e30987dd0e7a476c465406f88aa49bc8b84041809621ea00bc041002e20640a240418082098c54d4041953601bc1d2836908ea010400b8a55146a114c1cc8a0688a7114c5368a1f007e0114138831307720dc4a2588f706462534b40966d1481) (q (ReplayFast.packedGroup 6 0x3bbc0eb8fa29ba30cfc7df400d801a35926e6cfa9037a3fa26e5c1b70382070c8244d6f82aa35ba6e2cfcb27b23dfa690c24d04a64172006c0e91a41001e0038dc5007a217c43584c52a7e003498e4dc590d650826c4cd89221211c48864d8988fa11dc8814d3388e642aa66ec69f0fad280e127832b1a652246027804d1fb515c6501905e81cf11e424084731f3254cc7cd40dd81ba3e0c2b88ecd1ed63a3c7bc8cdd1f0d037606e80e71d9921b62918d7d11224f8c441886d1b8a36248458ea72b0e3c2a6e2d0bb1e36561c75848918a4635f44488ed49b833cf40e08edc9b7b1f1ca934dbba0f640ec0db8fe494db19ec5364d9590862eb2692cd951a4936e601c94da8907095c241426196d609826d8cfb50382411a6d7ccad17b136b60e58fea88b742cc85090a708b641ba6d4c843164136860148bed805a063a2f3d195106a20cc38985e6829b055c0aa814d1f852fa65f68be89b3f18bc6a54d8d9b1a3e2a6cecda70f0e3682568c05115a1365e75587871d6136566ca81b9036e3b226cacf6b03963b325e3cbbb178e07140e08ed29b27124c2a44d8da1f23f944af90dc9b171e1c7f54d898902095c0204d8583963f926c1cf330f0e3cea6c0cebd0f0e3ae26bfcd7f01be039c75c4d7f9d4a038c83d4d559aaa3c2406b8ea49afb35f46c08d7e95df14c42958aee9af335e47894d8181c603747434d7f9d56035c7894d7d81be039c06c8e8a9af740cc3c3902a95d721245754891809200e474b8fd31f9e3f0cac38157112135e641c909499bb561c240804b02a2095c66e4d77837e070c79c4d759efe1e1c7c34d6f82b6053c7b64d6d8d0e41ea6b2d2f725563cca6b0cf8f1f161a147bb4d5fa0f61e1c8414d5b9f221e1c7c54d5995ae0f245764d579e123f040ec90809aab037c06c8e88910b20044424d518aa24d226a7cd45153d35361d5839d1a97210c4248c9e9a8b20ec5514cbd909232f214ec29d0a910b9e1738b269a7b0b945c349159efe3dbc0df8ed0812b245404a806511e134ee7b68f79037e3b3a575c84315d534d63bc965298f7055463d4d3382ae50941af4d259d963dcc0df8f689a43036c7894d138dee1a5c0404d0d8d0e4552678cefd19b306fc7d94925a2aa19bc8ab412d820e04b4492811499931b6c5b44cbd90862892655c0491dc5119606d80e11d0d10969958465084a166a64ac68d2031323e0e381bf203931ee0ac814d1f99030e64a80c298c3053c0ae8f7098ab06fc0e29002989b1a7c38a87d314020cf2241c48329e1311e7c38f9f0d0a3e82620c78d1d8d30f601f8c3097b31e045ec4c298f1a3e7a60dc7472eb1305660a8c1a9123224443548b1891222c260acc15185126664cc9794982b06ac3418c1492ab18f44aa4c299ce619b40d58e6e8b7f16fc57f4c1b98521a3c60d4c299ce619ec6f94c1d8e2a1c942744c1b8cee37ea60ac6771d01303660690fb049a431a606c24f04a6430a5f8cbf1181a095412390e6981b2fc486d824b21f92fc6124825704a643825f6c24b04ae41aa5f4d0770492423a5ecc83d2f29224612b965a86b30cac7904073829a0d04039889106b12f36298852b195121e618981232db221e25e3cfad204a06fc77b4bbb977607440dd81cd1da92eee1c481b9036e3b7a004c2ad0011121623f8485036e06f47754bb9859a4ce223fcbb9090a11fa5dcceef1f4607648184bb5aed2029a5d9c1572839116627d845889df130c27a84ee800711e40014a898c162a225bfc60d16fd2ec621c8032970b08ac329845717092eae377848b23ae57e25cbc551260a5d5a5cac80324f92e4e40085510c2a52c22d7c3e3247d05be0b780fb0b5d05163e981448667041c1994b85817e1dac915822911c21c3ca02491380a2244a22cc0d708b10a5e14b8b7d83fe08725b5c15902ba057c7bc4b638e4a1c7428d4b51812e027416d4b35807253721fdc4bb07f52cb61db923502fa592258cc559096617fe31185fe890b06e42424b1580f65bd2589cef3204206fc7d44b0d84224abc9458bbe930f1a543fe85cd0a9a115c4c3893723cd0c9e0148326961304d481781b7037e3c02581d0a1098a3aaa57dc313062e2eea57cd1772ba5188631091e50e32556256ed04f0d1e40b24eac31313a92b46077808095872b0c8448689210d2b0e347868d22512a8607680ef08312a6ead380fb0831081e1038289064f009c1934a898c7a05f4b4193a29507015412f808092571f84495960692db4cc40c743a9875210bc4b64a7b84e258d253bc7e10fca2fb2536c68f0d1a4542532c801262d25862b6896122e1296603c807f060d2956298852b1879294e529878d0f12414a529d03b0f0e40fa527c7892221292e38d871316f929061e68a35878a0f2c56a4a1f8d0a48d2503c67b0ce6425a501d09d0d4a42424ffd08520be0cac7bd49fb805600c41444645a1da1a34836463b8c8a18ec3248af893e33ee40df8f0293db01ec2ed49eb9f2e0cac89049df980a0c445e149d586222cd24e2c2cd256e1caa46ec317174e05f446e49c384561d941e88273062e4b0c4c249bb8ed626de05f89388b53200411584570b5247d24dac0d301a200a403b823891bb4e9c46e49af86260dc2486c4b7121926ae4bd888692c71f5c2c9892588520002364c7650d91246e2a7849d085e2efcbbb892512c619c448d84c6924b) (ReplayFast.packedGroup 6 0x2e3a43ac30d07be0c1a185c2c5231903b66af8a53036e03b4150c78d1b1503b66af8dbb0f1221d2042c5d901da511c185816d0f0222dc737956b034a04c41b382a1080e0e941d08e59010a36a428988430f0e37cc61845139cbe42747e981cd1af50a8618580ed0b0e16343c08ad1054220946a5445b9b021e24620430b8f0222dc076816d2ad617642c38e5c84b71e2480940ed84b61764317825b19ce06ac2ec85830afa16142b58e6f0f0222dc75e8d4d0c4606cc07684f10ef6144c75c94130616101c20883a1010a4dac3c08da908b6397c3c38df31879116e448814d214a365c6bd8d7517d24f746ea887d01c6242422d430b8ef639bc16e881315a20c2c15096cb0f8a14b275ec25b19ce06ac9b58d4b080e39661c48da89c5b01ac03385e099cf096c2ec862f04b639bc3c088b719ce17642be858505ba204c6a68623035639649b586630ef6144c75c94131b5238b441687d706f6352c1ef832701953ae691f8803234a1b5c1bd82cf28ae51ba72cc25b03561e0445b8ebc84b717643c08eb91cb2024e73781b51c6e5864bae93c11bbe00a404984070efa096a296c5110a59396620a8ebb0efa396275cc5d91d721e0445b87e9104a1c4c75d8ec9a63237fc71d4ebba7f20b74247839b1d7620ca716ce2d1abd3ae63c088b71d721eec3e3887127f220b42f081730832352a45bc493116e1782763d23f2612106275cc2dd1d723aec0da8d4b232a53d475ed36b162636a275dc4092cf13ae641996cb0e4255626add571083130a66ad8789185138b671687891cbd2b064218ac095eb210c57a4eb7852a4cb272ec1a51c7736343438d5e9bb30b246c6ce5d1c7533c67878dd9037206dc7704b1395e23adc5898d8d19e139763c68e5c90eb21d45294ce78f021a6c34c8ce701893ade3c68af09ce33ccc3c48f60952321245484e5d8f0e445a71dd10f0f124552718d0cd1c763e7270dc265265936360dc81b70f1a3b92589c78d16112bc65898d8d037206dc76d40c381862bd43078af09b1b3c240e58fc081db4f2c3318623036a03b470d4b099f963c4c0e5902a90eb06dc80942fd8aa20bf2399ce71161221d481742b1839a3d22157c7331b190aae15782ab05624402062d48b018a1e247184d5fa34e357a60ece5d0b0a15f42c18c1d0fad397645c8e5c9cd7189cb104b118c32182c58845d18ef6204c258899501961c6401585d12ee639aa758cfcf03ae3c5a72fce5f209606dc8014e9fa12a3f2c0e6902a9d3712a49064e958ab25dc2739c28d20c1323e6478e731dd900260a880088123024405b40438e36010a748c18d0cc535be4388d6e8eaf3794066442391721094aa787ed005600c421187572d453a3e10291a489cb1c5439284e49c831c5439284ec976312ac5d88e4085630ac486f4e899fa642f40e790328bb701ac03385da80130d140044e87a3460b7a740cf831d1e561c7664cab809632aa739c1c31ecd27b624b89ed0ded39c65848fb69b9b37340e181b72079381e70384e285270a841494e6f80fe5042669ccd3073539ae3bd94292ee9397e0dd81c11f750abe15782aa96c7527c5b14e4b8952578222cd1111f163ccc75c910b08b23f926b7c5592bca4ba4b8e45c78b8e392a0a6cd6f029911ae84e8bc71fa50a96244846a852b0a541524e5da7d2138a72dc48f088d39669dc93f10bc1395e1a88c169cab1d542754ad58136034a566c3bf159a0ee456a4d3d879e49c2173c2e705d234f2173c2e71689394e6ff96289c9b1fb4b224e4b8fda59140194e49aa8655040c742d98efa0b62722c21116993796014809929192f562988bd4991b18346464d85a076361479949eb93d643222bfc57f1bca111a720c0330b8e109a71fc60f0c3632ea71ed60122312a4654891d32a6138ee195912a9c6f0a7c0da401d9eee007483c47339f1643e419590c08e631cc439a8732974b2e945b249ff93fe3e140ee92851e0908ee0aa823a9c3f013c02680491e4d337624b9218806f00e401e80371d2925064a093e119b935fe6bf8e1e9c5742848578eab210e3f2c7159087049e4182655c04f1955376e06a8ddb1aa938ce2d982dd235505360a68f6b02a23de2717c65f15dd38b671681bb036e3f8a716d03903823ea270dc6632a3e55626ffc4970df256b403d8dfe97972f2c6494ad1a2be386a436c243047e2fc2179c0ef15a20bcc06580d10056026c234977481bb21b406e4e2b82a2001e26280069c4b4f8cada8fd49c430464bb34d7f81ca35fa70fcd7f01d20384755403b807200ec01b8e909c3b00acb114e098f021bbc7008e089c370b7491985e09c1338244924e19ac6251bc8d24e159c2a06dc0de901c9c2b3eec0e190589c1740ac85881cf1f95382633c868522b9381e249829c8963146424484b09c0b5d0cb9a8b649bf33c6c6fc8fd29c034c9c58b4dff89124b326fdd013038244ea6fcc1d7213922e63df88b89be737cc88e8ffb068a43aa6f9cdf31fde0cfc7ee4df386820d1c8714ded86820d1c8724bc786820d1c8354389978e0e225f6cbed0511030e306861b1621023604680c29bcb1a7494c4ddf94b22c542f04ddb8a1a151a6eac14d1ba935966b281b7037a40426eccef9037e3eba6ebc1c71da53756a0e804102063e8a258c77b0a3a146425884689acb41440e18fb29123012c4484bbb81ca35921c4c3891776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c97183a11bbd065e2ec801d266e1e04a0981970ad61e0422c88b7034220e222cc1970f1e00749719337054a1e040da92fd116e357c4af89250f1211620cbc78f074a007499b92e30f0205c4aab8c850bc2504c2478ac1032e07660ec8da895830e6c2048834887710ec3c48a91991e58aa4f5c2c52a56349a179c4b1058a0c149f893b905e5230e18592e123191e3e3c7878115a20eb46a5478f8f0222dc3c7440199922d921ffc40107fa0ffc84148759c2a3a2241ccc291abe35fc0768a9114a51e3e2ec8d9f003a4cdc9ae874f8f02504c71d4459a226116423b910a83b3294c0ec8c3d1ce115a607885428a27153c178446b9e8a0ffc23f443b8876355a224c4651aa9111e24e8070887735dcb078fe883b31e1c3c691df1fd6076479d443989f63d7a1c2c78d1eed0c1e6e6961685870c9c06942b3a1063fac0df8f3a810b130c25f8ea8803b02140cc801c81bb427c715409796fa1caa00ec085033a02143c08307003a025c37e923f055e1bf424b95bd09c603742b49513070a4c8c35791a4812f0c1c1578085003a56f418384e30852000440985d905ba1624977865d012e20b41bf8e20812f021400e809705ba032c40983072b7a506ca0084e30566176424785e102e64b3c9fc95130da24ec41c184190586210c6208ba91be61a3c235438399b21762159c48f25b210ec8c4844925dd0076183808510261e04157801d0dfa1a6c91f877510060dfc06e8e330bb237fc36b8d4d2652111ca33917881bb1bf440187750d36204c6ff84e30e9a1abcb339620803b0c1c1578085276205d431a88130b961e043a780dd0a46124caab8e330bb20b7473782970bc232ac36892cf11723534638814b02e61dec32e8383076220b41bf8da1047a088401d84391c0e392c39683af10ea0fbc1ef8d81003a3654421851317520acc3c7443989ae1624b10438391724b3c40988330736135c39583831b4208f44218da918822ea46fc8c550b8e3cbc19f8f50855f18b42ec40dd860e138c2148001010a15a424788390e9e4ec440987810bb20b7473782970bc24b3c2c48d4d1af605cc11280dd105a0dfc43a8c1d02320ebc6af8d8d28de38641ef86851ce20abc0df88431752404a06ec74f0bb2353418382971af6138c24785e102e610e4967856b2802021441c93b1247e5dcc28d8e91075e210c6d480dd17521a3c6fd4839a7f2065c24784e28e9f0c1c96c85d88d673a740df8e8a8b8f3d1c0df8ff68a3f125cad6425b84b63f9223ac1bf2025108e48a93e31c4a3fba06ec0dd11862b02183c781116e176416e8307074a0eb4317967915a23b22183c2dd0bb226043c088b7010a204c183882d1a960f7c98984230cba2d8c08b84750afa16143eb447585ba02141838d4b07be4c4c3c088b708462d8c41685d91026260432e811727d22bbc6a683b102ea18d41d084071c7637fc3f6859b0a96210c6ca851f05ca11d4666442395de1e0445b8085060e352c1ef882f105a176471689811026198c2fd85f7030e062c1d084071c7637fc24b94130fda171c2118e8f0dad111e3f6874f2c410c1e2ec8d4d1cde0b744c08781116e02149d88813247e504c5778d4b10721dec32e88331c3a1eec3e387c52ee655c420c81a107420e6c4388307088e2cc428882bf05861acc4218da9188231ac6f983c70f0e27ac5ea4b318a36219c3948e8722dd20e65778781247e504c16e88b7010a4ec433192ef0bee36a4461868f0d0e20e2577c19501092b0684a8d5f1b8a3f2c2088341210d275691f849723d63b1a41cd13910723d7a4c0c38d12ff0e646a548c39bf21e1c6bc401d97e22b0400e8d89196d1e3e5b286931566210c59c42b38ebe09bc3c7898112fe45d446183750566498c632451f90862d3c5988b3d16c2275428f4a558c3618345d1496d873a25b2157cac1055d045e08b8d4d12d915c65778a55194a2e341e587870ae231547a8495f9abe257c5774b7987a22e124afc78d1b061e1c0df8fea8dfb125c4f686f704ca561226fc389080e2c4a042c0850bb11226101823881671014419401d803a02ca14bc4ad26c902ce7e0907920d2257c7bb40af8fba1bf2042c0850c6a204c2e58781259e4874331877b095218b46a68d51015e02d40598e6f17060e349b5848901f2555c719850d2926137c45c839b0e565b2c8ca8289052e0ec443a820322f21b5c6d48af10a271e245bc4489810a48749b58d510c5a198c96787811d3637fc6988489100620b46cb8bf30a25365e3e387bb27f2068c43844899a621e04042921d0cc618b474d8dff17064dac7378d51016602d4254877b2d96465443a94f501da146c24493f89a6302145d2d2cf1b512e0e66c808496f3210c6988b39174a0b945c18a3b16f13546042862d243a198c3bd8b5d1d7606d25aec0f90b16138a59ccb6516722cc459e8b6116ba1f8c6a84d8b8f7e1f4c3e888e69b0b03b46d443db87b65cca559c843156536066ed846581ca11926bdc7551caa160c2744cd9a59e352a5ddc1b5016a0eba006cbbb00192c265848d7b037233626bdcefd036e3b926bac2b11f663bf40eb9044856335d41588ee49aeb07440e58ffa987b30f46c24ce795de1e1c3c68dad1e7532363198dd898f3363407680c29883210c6184c3d8f12072c8094be9947218345394b91969e18345b04b8f991a31e2448cb910c1e) (ReplayFast.packedGroup 6 0x4c6437b8da917b2201c65691951966034426f401589621e0400a85d5018606a40ce83a51b522f6426c8cad280d030e25880c30b7616dc1d28bd9106a102424f926b0369030e25882b30812030c1d2819503ea294c6d48bd9100a32b48ca883301a2500467382b0818712c415987811186030a159ce3b09621e041d282b31b522f6421d8cad08010ace25883a5074200543c085b50b6603b44218da917b232b48ca86d10a7e365496c8ba905660b945b840ed8a1a100200ac8e91b1a00540d480ed0b6e11aa076c01511d23634258819d074a03b4179401591d212c41d2801511de357c0b8819523a212d2477c3830cde363200ac4b1074a1e0447781710812065425a9691002923be71d88e989621e0465988c3995a22de1d28bd88963352c258935f1a9a155c2ea81a5116e20441cc93190fd2166c1b288050afd12c66a584b10f024c6471d84970df21bbcb1b825f100e47a438986d70b664cdc1b248b7916e33649af48b78f0222dc6a59319259e58da45bc4b11c75223e2af9180896312c46a548758dde4eac9fa825f08c512c63c08839259e12c429f48398f0212c465947f99d5639cc83d47f1860e1e346b244d99abe294c07681bd0b6e0e0a179c4d92d4e0bca3eac80510265cb2001c0e300051e3e1e18d3c84c30554130448582ea12123a7c80d2cc91cc6308892a8dfb2bec4ef46dd8c9e33ca2d5c14f0b5518760ad861c8d7719b436e463b8c9e223a2adc55b1c9917460aa8c608b7f1d14b5a45a38ee2332a0c2c7d30309005600a8a8e84530f44114403980724d3a2c6c7d511d1161e3b185a289cf18f42734569877647f22b1c8151201150e2408d328a3b20f41ca44efa0ba0a3475343e5907a0f9226ec1c3038e3ba208cd1cb023225b226ccb111602183c58344d390ce16cc28e446b88d6357a261c4c30c762552261c63b0b7d12d6ab985e30926123c2718c8c896332b41b2446b8cde0e0a22cd25d0b2110e675a8fe321fe40e42778f30880303c46384341902e2e6a19fc341067e3f7a1ffcf5908ee3d4a1c1d1df149e455a179c843107a2c92174c7ed28550b5e690905b049e41e214fc7f1053e28d4636429f8fe22eba042c0850ff1076675f84c3098a448a075c7130e360b5a042c0851605024e01c88ee803b176400e80eb233a1f143bd95470126511c99b858703b20ba414f82f3003a024ca2381d901d6161caa3877b233a1f141748d4a85e74b8ca7a80f909610ba609883b1266e1e041d283ad26320d8c377819907320bcc43a840117960ba418389eb08d50bce70082f3162e2ac4569929315910bce56b8aa7158e28ec572429f81d60074aa393370f02352c2039413012603ac00e829f1a96551c0ec8587266e3a5409583dd05e6511c07c8c7885e71decbb3818f0962124c25a429f8b0e2d7207ad4fd198503ae2ec8093288e0764049858b0f02007499b80eb01ea230c14f8ddf25c62b4214fd46d075a11620ecc1a5012503ae2ec8093035a024c2c38b5d05e60e9400e82f325c6024ca2385870b1a162c99b82a50b961e040ec85230926555c14f8543282601dc0988d5b07620f740cc83a12a920e0c10586bb08762bf470080eb1c790e0e958873108762bd457e8ab3124a2b2424d826f0ac622f42a2963b286e31920ecc01d05e64b8c0499447266e1e040ec941305ba03444af41d9803a4cdc3c09413003a0bcc9718c850126511c0c881d885e7024c2c38b5d0126511c2c3801d266e172c3c0813126ba504c179976f263206641b183830a460a7c21d8ab91c020ffa1c1cd5f01da3822179c781003a4cdc049935d2826511c179829f0f1d0bce3c0801d266e024c9ae9413288e0b746c292ef0f1d0b362768729041212aa157c4972bf21bba14fc4930ad1065e21c914681d72aa41728924818703ec6384093a6d6024c15780c3032e007499b878101d6551c45b82f309624b8ca7a40f5892e47aa075c1970126030c2e8878110720a7c5684093832e030c07a801d266e024c0758383233903ae2e88781003a4cdc04986fd0186230c54885d88127065c0ce85d10f02024c061c5d1032e1e0406184d909ba007499b88130f021d3c9e580eb29ea4674aa382cd0f8a134c0cf93c101da2aec2c189ec8e9f067c58944d9832e00743a78aad233a13643a78781116d2ab63a78493003a065c2e882dd01864cdc3c093cb0a861bf421d474f803a065c2e880c3266e1e04a09819d01d9030e06185d90c5e36a2061c197003a4cdc16e874f233a030c1c1c38309b31364555c39b0bb10e0e1c192d081871d3c0cb8781116e00748ce87c72ee24cdc3c084b128264f046c683ad01851d3e55e874e924b249455b4aa995562abc554893f15592af65d285d88e9f0b743c0874f0926150a3a7c01d266e17443a744dd89ba22da55dc9ed19ba1bbc2c2934c95732b7c5718ae7127e2b822e8c1a9032d0e0e66985d8832f4dac0cb82af0bb200741c192e30f024cdc0cb86fd259e4b642e88ab905ba4c4c6d48843175221d255cc5d1032e1e0400e93370dfa2a4696c92cf08b1257e21d8da8924b2aec55e893f157117460cb95570ba11e3e21d8aea87070e0c0cb45d1a67e138a0cbd36b0f0222dc00e93370f1e4b8c0cb919d0f8a1e0416e85d090731e0400e88c325c64cdc2ec94131bbe160c1d1946d08b3210c6d48ba91521065e3c08197003a)) (q (ReplayFast.packedGroup 6 0x15c28c42e585ee0f8a167c1eb082d0b1e108905e858b45dc3b042c38e321c843d242bf95da211c59242b38e6e0c62157d1770e1104664cf84532dc9037693a9170802b046406e8715002a1e0415783ad23d20812157c1191a950aae3078d1e8233005406e87c50e3a101c419851c820b4ad415f40dd82320e9400a8781075a0c14155862f01ba0b143f488250e260abc2da883306c9037608c82ab0fd218bc41287190e260414269811905561fa431788250e320eac1d6801526324a043c085d52b424b3c1d292250ad6457c1828105058606940cc81ad0b16043c6be82b30b6e16cca24866701ba2f3458440dd9c5e380468680dc8587046415587e90c5e175498c92cf0756155c1cc88110b360acc2da857e8567005408c83ad0f020e9418282afa5ca0d92155c781002a04641d283ad04090a860b891dc840b457c9a592330bc504666a58daf002a101c102811883e317542eb9540827f157cb554119871a0e841ce8015080e10543c0813f0b6e2f64409923f2d225bc415089d51b520e246d095c928f6005420384150b6e36a41c485b503e210440828c41023237cc2c487ed0ae10a861d08781162a29642f141f1802a101c0f8820597b2204c40285e683e30054203813f0b6a2f64419810503e21c84389819d034213aa0f8c015027e101c2db84151cb104fe00a840728b22f62086c3cb16cd04163c08015092650340868105027e124c35441d3857a0b1c395413f875a457a08bcff509ba406c0df8f64821b0e94082c0150f02124c6d79474818b074c7864015802a06840868781020a04fc0628493002a50243e287cb03620a843168549022e01946c5413f8f02005408294a10f7e1c5434d82ae821b041438e85b7240e1472082c015035600540d08015036600540868d9f002a04342c185570b0a04143c0813f13aa10645ec93ed2e96201c0f8413f802a043409f82050b0a18bc2ab8bd91b52201465683dd232a22bc5898d4d0585081608685d7002a161408284970f0216ec45882ab0dde1be412f86d70e3e5caa09fc015021a04fc3c08d4b06ca18ac656853e827f0b3c0828015021a175c3c082050c5604fc1598e58840b1e0443a85830aae161424b85490a7e1694656880704090ace3c088750b061614315861f0e9a45e42678bd9055e51944028cad05664cda167c781020a21d408680150b0a1f541b282ab8b76005408685850faa160c2ab820597b207c6408882307460e7c3eb9465265a1af2086c10d03e21e0408284972ae601ec37b8167002a352c1b2881110424cdc3ba923f239616cc9d082052b8a0b3c589825b90922ba20f8c839021b041424b957302ce4d2c00a825b055604340f8844522f65aa401580cd09be0ac2086c105092e0054a758781055658dc356825b2ae605cc20c807b0dee059c0a584bb100e4d2c2cf82e5102218940868b13060e0ccc06891950ccd0cce23183830c810b965ec8da910261dd48ca899516250aae12d81052ae61e0424b807b0dee201c0b3814b2c6e4d2c00a94eb0b3e0aac0f896a917b2157c410882307460b9435e42ab89761d34274833309be043212dc1052ae61e0424b807b0dee58dc9a580151966364c65684630e9a13545ec882107460e7cafe41f1874a18ca09fd5730b0a096c43a84db28ca244a08bc0f11b2504366bf811703e2228c434810d0f1a04fc7d485911d31045e6bf81171f9640ac1558f7e822f1e341c28fc12042045c7524401921211721c1c2cb09110d061a08efb037e3ec21a0c1b9036e3b8a0e1c48508fe27c40e18dd6866712a495a4327a38e0e9c8ea43078fe20c1a159c5b10cce20bc40982b3115d0c1e183878d1c150bce0be851285cb2054b09833326590ace1998eb6820b1e0408282e50a7e32b400a82b30c5e2f62172c0150c5a0ace1508104856320f459142a1802a1e04249934b0a9232cc656863117b1041600a81ab020a16dc1c1867b1abd041608281b30029041600a845b034206ac6bf810484b7160c8f0413f829e07c4450813f11122594749413f9142228c444886927aa04fa082cd5f0b3e136452982a104b6053c082813f111222840f8c84903e10a86150814f020a04fc298845885573aac08bc96524ba5582086c8a111462224434810d0b223ecc4b28f74821b3a8474e80c3820a16aa00ac781002a1a6c34c80c30dde0312076c9110591030e00a80130f02124c6d780010852501c720853e802b1e042588015092e030c0b88409082606a42f183a501da36a45ec8805195a46547298833247e20d46ca8c850fda1c4c66e85b70b66480c1558195188237cc1e8878d087103b60d2849702e2178c2ab95a505d221d2061c01509621e0406180ed074a2f64402810d0dde37fc99b410d8aae4c643f68bd9068222bcb53811681db030c00a849709621e04ab9963700f605cc98c86f708322f64403837f2d4e465499b8da10b665712061c01509621e0406180ed021a0e946d48bd9100a32b48ca93370b4a1bbc06887ed0faa137a086c78110ea4c645ec8cad266e169463840ed8962005406187810b6e16d42d980ed073a0e341d28da917b2137c4098cad232a147c06987ed064e472a076c5b30b6a16dc06185570f0221d407693190fda36a45ec88af0712204c656882f07ba31c429f85a505d250cc36b810d28dd030e24b8781269655ccb1b807b02ce) (ReplayFast.packedGroup 6 0x1e66ac987a48f271e4c3cc497d8ede25f2127c2570492093c85f4593986620ec61842038e36080c2c9434199e211ec238834121512b562db8b3c85df23ac46882ee95672acc66d488f902a46c2334c667111e19a2320c72b0c822b524a3cae9128e2b225a0c34520e52cf621d955296731dc439585050f49114e2298b391e16072c7e14b39837206dc76e4b31907633aa595d5672d5d2c9e4198998963b0a5c28d45c78b8e423a56ecb1d2109208e4118adc963b0d148364b158b9a308a589c07d00fe0d9a588d4c910492c1e12f848896071e9ca0c87a4960311c423d8e6290a7214c978821d0062111257ac4b30a392bbe3d287a70eda1bd237cd359092216522dacb2110762c8a0aec15d0df216d48444aeb802a0072573c50d07112b96331831d0ccd2b8e7379570949f1eec5274ae19b522c7256fc5572a520de42e14ad99f1a1a347bb4ad7971220ec5c54ad194aa18e42794abbac16327a53ecb3716762c9c2bb8b6892c728ec69c45938b2608e22efc71b251117465d6883b175d164e2ef824089ef171402f8592867f37b419f8ff2890f05acb2b4325890e1502039cdab1b2237a46f5948300e5057e2e8815e85cf0b9c191411b864a046a130cabb17c1065e130819689e72f6c72b8c7c84c313cc27b8f5a82bf31ec4b181531ed5012602780491e3e3d4c53e8f5c82af09845b5815682bb05740af4157a112055c0ad8f80958f37447e14abb9576320a560c5590b2d025ea1e82650e9a025a55ecc0f0a4a305a55dc351183d2ae61a88c22956f084439d829086931ffc3b283488f531f8c3d44ab38b9a335243cc87914752a461528a908b83154431b85c08d531aa468d4aaf97f220ec5fb438f8ae226641c78c6c8547110c8bc82a31c952ab641e8aa990763452184c3090f3d2a9e34a89738eca25ca52aca5519152a563fe8d40869308ac1dd831106a20d221b4c80106d12a46926846c94db0eec3b2939694b71cfc8bf4a5997f21f7c6a44879876221e252acbe706a23092529cba91a85293e3e38598946b0c5c9b7925b069928ae04088cd0bbd1de647c877e846f1de411b86d681631d5405849f18fda5b124d3c74d134d27b639d8211242a4a9c36c82e1251a4ea24d4c7df026d269e22187ed2be9229e4d489a72d32229a2c3c4570b0d27ae36c974893bf0be48fa898b044e1b64075927692031f1448049d585025c0a4bbc7452e71134e26987a492db200418b8988879b1dcc17b95ee855f0f3415789768c4b1894af440db895a5452004c0db0011259638c87210f3d17762ee9722900f0e8c9fc46ad8d5a201c84d41db839e40940ed8fa2870b352c1c249638ba231ec7c0479b85f65bf20e9c2930f36074c181495f924a211c27549558f7e1f44a668000928f0d44569492ba1163e0c1959064924b4b1c683491397960c8a480c7bf0fa61f444b148219042186c2d54821904232e2477c09d17d907060e08e9e91d330fc30d8c50918737240e88d728fab2f842e68be4839b1f548169097039a3f3226dc4db11863ff40e58f4a918707340e88ee6906b20d446148238d1a208a41aca6d1069230e53690b70cee42b2451cb7310762dc23d1c7a3212e1e8c81681d11e29136e77f904703ae3ed21b2ca8f06ca136a356c8070d5922862ca848d26b1224671f8d290c1a3332444c88914b6222430b8a389113186430d8a2a8b7716ec9ba487588fa11c48a54839907206ecbd04839a09207147814807900e20e2434c2f92b6d20e66e58fb903923eb241ac6890ce642c20e7c1cf03aa3f12417c6891f95208e344902a9043173465841c1838206ec0db8ffa838341140e08fb2900f06ec0db9000811b06e404647f1a8be14fa3ead3771b611e8e3d1904703723d2a3d1c1bb038a3bfa38fcf4f200206fc84d461faa72187a384c4391d6242620afc15302bd1086210949882bf057c7e146f982b6053c7f846ada06207347e84347a02a0d1c87a46a99076346206fcb4b1721036606f80d91d1918ae3e385928c3f017c20b45e78bce30bc9c88b1e8bcf30bc1e485e681171a544554089811602244a345e787aa2b622e9c5d301ca036479a45d3a0fa036c78a45bb83820714773448382be120a2dac1511f9916ce5ce85cd173d121e2468487084d16c680a81bf1ec516ae66686171a0d1696a1c94990f4516463468e788b172d0c5b2842f168100d6407803489d713ac643457186ca0c8a28fc5cd1a1113ae2e68c8289d313ac54a44df89be13a228ec07d27a113a627486730cf642d213cc2790065144e343867f212d13ae34186870cfe42b226fc66d09bd023606c808c89d3456434690b889bf19fc34390b689bb03c48b643078ee214d418392a689b75abc19144d9a79611fc27144d38eda134a26ac32b051a2caa269c3a32d15133e684883b1a0d12d600084c5097e358a258c4b119ee183465844b18c16185c65d43f98e3a1c541fc879e894b000421480b51c8112168b89755065d11fe07885d287ff0ffc23e84711eb911ae2528b2088c72e3c307861b18e5117652a889088b71d1cb82858c88b31dccb7587a088a73eac77a81bf204510ee24b84930f4510e621c81c1037e3d3221ccfff038a3ba220bc7710a41104e249959e8747125c24987a6873f000423e84711cd10e165b68c9a87073204648842f18e90cce3148910860f564c28d430580a2))) (q (q (ReplayFast.packedGroup 6 0x84c270805700aa014c001869b1d06388c732835714c102ce3cf869b0d3203d466089c1198901ce38e86990e2a1a6cbd6840a80db1a6c34c86ef0f96000c48080011cf23a0c6d285731719000e0d5800300ce01ac03680730c5e178a039c00300a6054c109805509c201a434f869900da0eb410f928300ae0e7c0028067008e000401e89030c6218bc1d583a5145a2d841b580c70f021b940a089f280db000c033806b00da53ac2f085e30c5a019403580730a8232b46a740738ad6138402b839f00a6001402a806b0d320fe40398d9d1a9a409c941804102ca371a039c06b07f2138402b80550d362772036c00300aa138403483d72506014402981a107b606cc0d8890300ae0e7c023871d0e2a0e443d0846b07de5f0420381bb00e5000e0d881ab000601b405987c50e3a0a6c0aa83a5106208141ca800108521a64513867b2e85055603680030f8a1c740aa838d080e20c44cc82f9053e394433d8dea840b1c743e28831072a000434c8e851c221a9451340b3af5a079c73d406d80061c743e288310e2a01b43d080b3030b0e942b840b38e2a1c743d080b280db000c036871d0f8a20c43e986990d361b643778c67111606145a783b1071a0e841d283950d3220ec4518aaf18d628ec69b418580061a6c34c86ef2f561c743e28831072a00045478a272e1a18c4641842f18ed0556001871d0f8a1682036c71d0e2a1e940aa83a500d9055638e80b38f8a20c44cc406d8e3a1f144188570800706ac0d8800280b31434331400384ce000c14d80b3073a0fbc10281e700b20e7c3e2871d03660684203838d074a20cc0aa84931332278417c88cd04920a7c0b38dd31aba37ac0368db682ab0e5434c8955155e133c41d9495113e34da059c1b104ce081400187c50fa21f4c3e587bf036606840aa83ad0c6218bc1cc8185082602ca0c2c29b0fa60cf417080010f8a1c7434c818510660e545138841178a162c61b8c8318ee363ca2e836f161906160f3829b00b20004214869b0d3e254464e8b85030a0aa419b94831bc65d0cbdb8214830b079c5c2869f0d36254414d87d3067a016438e871507d21e7465683371bea520c3ea4155834206cc133800305361f4c19e820501fa1f1438e87250fa21f2c3df82e5075e06141ad81550c5a09321adc00304ce0a6c3e9833d05ca0ebc0d0835b12a62a3a1adc003040a079c13394a70366068414d87d3067a0b941d781850d3e1a6c4a8805900021f143e887cb0f7e586c235954b11ce051c2cf83371bea37bcbdb8942866f1a6c34681eb22e6325a172c7c50e3a0d6c1cb800305ca0e12133c0030822000c0d881b30342099c1d5836284cf1f1438e8363074e099c1ad42058356000c38e8715066e0eb431783a51716240cab9879f04090cde00187c50e3a1c5419b8383080e1e7c5934383866e1c7438a879f07090cdebd68902849b104c8b688e70b6e22c20aac7c50f965e0417a8caf1b1502cebc088e6800706c4001403984d60cda00ac50d2a01000e0d58003007200043e2871d0fa21f4c3e586990e2a1efc0d981a10c6218bc1d283ab0bb25e04986801511ce52041c1841308760fe2001c1ab00720fec0d9949f0e3a1a6438a87a10166055419383d729ae01dc73782f50b6e15ac3168b5d1b26059400141558e2a1c743d08a5f073e000421487270d3209341538e0502ca05546d38e391c2639a4a4a8d6b009e0a3459a40b38e2a1c743d087c5070a02cc4cc43fb80721f1438e87d10fa61f2c34c87150d361efc24b86ef2e622b5417a81b3034218b447384130f4906ee5c48001007a10a402d8cb710b606ec43f8d9b1ba6393ca9841bb918606ec0e28d708073255438e86990e2a1a6c01c87a12f2206cc0d081ab072218c41d2853f0ae232b45b684eb122639f21c8c955000205944cc8e7d1b4e35ac6f08dfd160215cc1fd40398e3a1a6438a869b0dde1e9402c81b3034206ac52f869b0d321bbcbd58b890e3a1c543d28c6704ca090c4e48b4b0f02000401e846f0722216c01c887f294e584491b954d1b9e1a34a918e0c84cf099c3e287d10fa61f2c3df8d03195e239a01cc7d3067a520c01c4b8d8d321a6ca638d00971701f41fc915e8007000473a80031ad52e16000869915e62c142178b16945f2fa4307861b145d2dae39386990e2a0a9cabd8b6496c738d471182ad1b0d15be2b780008493092412b824b1c2d092672382491c4d27765b58a8688731a1c21c458b80021a642c544dd8926000421487252a2e137403280109283037c34397348b230cec11143d7800210a43e287d10f961a6434f87bf07ae25020aac15502b6366201cc9551bea36446e48b8513ba00e20c9c1930d0e1642580c7c50fa21f4c3df86330a7e1974b304a5f80b6379c0708d528adf15bc2ba8da2949b004c1644a2d80021a645168a4d085e297a237cb01000109365b1950d049a380a0a9c46f02a52e26a7b9504970b000421494aa970739fc73686791bed2dae730868f2f6d2d8ea868e2882a737d40a98daa96c301ac032854894c31b0c5304ad58e3a1c5456a4b4b8e3a1c545a587a089c301ac2704b5d96ba37a40a88daa96bb053c0ad8db2969f1c7438a87a108322d2ebd487a488b351c422c4b438ede2c0a59ec55926822b02458c1671162551428d479d8a7e1e7407e81fd00fe0c0a3ccc76f0f31144628887710a1a) (ReplayFast.packedGroup 6 0xe22b8002866f1ee44874333879a071c95b9250856b02fc464892326e21e3415a407182fa1f74189881f00e2265c38796ba82ab20040aa43078136058217ad18b180d0bb657c876085cb1ff42c342d3a5aa0b4c10a40018002223a168c0010f310b260008510857700043c842a780021e4a14ec0010c810a6e000966e852b000459c40978002025a149c0010fe1074e00081d284eb0004bc4426780020c1a12cc00109b109460008292849b00042964249800239aa10fc001052902560008094842b00044e242138002195a102c00108fd080e00088ae83f30004b1041e7800247320eec0012d29076e00095aa83ab0004b4941d180025a3a0e7c0012359071e00095d8838b000416841bd800256720c4c001031106ee0008506835b0004a2f41a380024e2a08ac0010229064e00093e882e300044ca4165800246f20b0c0010e55056e00087d682ab1a543dc88a482a7229c8c840f780021dc438d872901ed052e0a48147004e033603a80cc828334fc22b8d18825f1dcc2184105887a087a07bc5110a35002e3db800a81eb07147f640ed86222de2067d18d000203bc08240c7877a45f2062cb0906160702039c6ad00e6076c6e58fac818707240ed40c18182030c0ea81c903ba3bba061c0c1107240c40e88f188183030406180c52049030e0de81c71ded030641c909a81772ae45f240b38bba1462047d0930c3d00463058010800b18b400240838576080a039c1bd039d01b6321937c80b75bc48da404f88f621d2026c48f0afd006640080188097379498340478c7e16a201ec5371325004e38280c080231f8448d400b8ffa5752004c3c711090016190858c8007192c5cb400180060014004806b00ce004400480050006000421487250f961c5448080c7035206940ca84ed0ade48b451b860d14a100260018005001605c40048493002300442f14009807a000c02380130011011e002800b02e2000c00084290e2a03ec249829d0bc6068c45c4009800624440048005000210a42728011059100f6bcd8005007a002e00180130012000c48887cb12020014000842900160b22004c0090096011c00281710e3a1c543cf87a109262334a18404b8006011c741800300260592023c005007b05c400195730023069445c4009800a000c00084290012002e0d48e40801300140d28009000639e40008da50ae601b43e58901000a1c7438a80130f42133c68384510fd5002600281a5000639e40008da50ae605640058d670d361a6437787810002000c73c847b0f9624040048cb0801706a40024009898239b40f397a918ce272471a8e430486099407083fd025d0016001800108521a6434d869f001201a402a805709c200146fb97b71bfa29e49cc821f075a2a3430d84a5146100163438009018e00142cf8e2c800b138402b839f00a6001402a80470006000401e8dc31c463994741814f0496106c3618401109d0026001800108521a6438a869f01ea002400584e50926129492788bb009622e400882f50bc63644b8a8a0102e615d46fe8c4d2732520c5ef404b82da55fa008c6870011002e0008009009a013c6a984c501ea000c02588b9001603e42cf856b09ba004427881f9116637ba027c04d0016000c004804b117203d4000866f009e13146b484130021013e004866f009a002c02580f5000622e407c859f0ad6000426e801109e214340fc88b31ccd002e004800b0db21c7438a804d096a02ca026c0030012012c0d688b880970504076400b8012002c3438dfc801703d4001800b1172012c07c80090d321a6cbd686ef2bda5c54b73826500265eac32c8463074206b44a0404b81ea000c00588b9001200043938715009637f46f897ad2e2a12fc13281ad2e6a0a9c5a6404b80e61a1473a400b801203d400185d926960bd4b8a8dfd0d0a39d48b686591499002607a8003000200f42148df700b6013c2b588b902da0024741847d001612ec2728e41092603e407b94790b3e02046ee8243009a370c025814f25e6030a026c59f000600042db8275017639fc732808f116613ec6c3400b800603d402788b902da002400580f9010606b402640838926000c38e87150f7e503446681fd195a0d92026c0030016000407a804f117205b40048e8308fa37dc02d803d0d321a7c71a816101060ce4721948f02b6033c03b82591b26388c3c0804d246e0a2c2c840cf800622e434c869f06760882041c003000210a48938b6a8017000400180f5009e22e40b680091d0611f42b5869f0d3a39b4095803301062e0ca4f8e650836002c0d68d668013000c6fb805b000200f421486990d365eb437795ed092e5c5471a87812a6a2a0c12182651c86523c711815b009a002491b92fb025e55ec1548b631836033a004c003000211c423c8e651cda527c0fc8275022e361c0048dc2825f000c711804d1c6a000401e923725f60a2cabd93c116c5013e0018df700b603d400085d926960bd42cf9715029602041bc84931cca39b45c1804f08365e046e1814f02a6013c00080031d0611f401e869b0d3e1494260812f1ace2424427823d05d9054e0018e831bee016c1eb800108fa000c01e8429224e383c21982512635052e00080032e2a3a0c23e803d0d361a7c0a5816d02e6059c6d28e431b86040412b83eb068a08f47114141866612c2076c00301d903d60018192818f)) (q (ReplayFast.packedGroup 6 0x270c5bc853e876b075405f806700ca0144034806b0a563d242038d131ce10d864248a22861b2db450e42df8d863d4427a913a85ab44cc3c3913681570b5405589d705be1a5c54542df85be0b544f981d500ce019402a806900d608ac87587871a2643c216fc2d5015627cc0ea869700aa2a1c4e9822b21d61a3c341906d035643ba16ac3dd05aa28744238399152d0b561ee8399197907560ea89f307a226f20eac3b105aa275c055c0ab1496075216ac2d5061a0b7c502430d9086282416a830d13b20f144fb430d874a275c1da8a2285bf274c1e589b885ab0ec4409806500aa014403482d50156292c3be816104ee0c341d28123807e2a7a059c05700a2164409180b305be351418e895906c20f4c05583cc87a70f4c32e806700d61784010801f031e26f402880531aea1a2426d43d393d227441e289fc86c301a434b806b0ede2c0c1cb838d0b810b7e091859105be0d821ddc70d146d0b7e18e869707a60b7c54589d713e608ac1dd43d380ae014439483cdae46290a1ddc05521d638b434490ec86c33514059c123153e015c028970d0e8a16742c58a4301660c1438697230db218d425984130835048e2c885b70776048c033805500a601a44f98a9f07560d845118df306a215ba1ddc5b707750f0602b805500a215fa1ddc3a5153d048e0918573074a27644fb83d1137d048e09183cd0b3a0eec1e089cf07a6279a1e0c3bb0782275a1ddc9db14520eec4fc43cd93b228941dd89f6824702ac52581dd0246289450583b313ed048e52587730f3e1b64028805505aa0b8405581dd079a5c341d5858b0bba167450889e31396048c54245ddae1a162c034806b10521bd469a87bb2592209431484128b6f16442db8d448b83019403489d505be0c0a2dbc69700d201ac5a182e10b4215cc4f9838d151628242bb89d68b2301a403585910b6e1a5c5a184070b4116de6a285918b2216dc5518841144516de54f859dae1a1d142c5859c8b2301a40358591074a353a2d4c26f154d16864238a2288271b64b86858b074a2104209459d80d201ac34b86f50e0d164620386971685163663289e5045627322c5c3ab0046009498c87e7075a18c4afb458780ae014458e86628217155c085457f9e4a43a427a90ea8ae7015402896c885bf0154028877305bd15be02b8051223613d479e453f94c6154c53545378b9a299a296c76f0d2e014403482f907be4c1a28dc63924c114463ff86c8832f065c44d4507999a34649758d2889f71b9cb18435186a20fa227bc0ad189d139e41887bb2591138e4238c06892f12a46a6849709c5139608388f102b5138e96c809722f1138630785c0817702ec64344dd9cde554226cc7e52ca9135e3b781ce899b1da432a44c1a70a0f2c48f917523e508de401823707c5128e316967c892f02d431684431c950fa638b849717820fa45fb8ac909822fac8f48be1099a2fe425186290c622f9c5e9817d0e62142c3ea8cad17b5128e2668bf907d22fdc38b91e917c22b2424b8bc1075a0e945978bcf04e20edc26b8be702fa153c8b584a311ee253430585ea89af0fa45fb8717099a2fe426091e902662f845f586931592125c5e096a717ca22ac5db40f7902218c460d81bd0a6a09a4a3580f6899b0fa45fb83a523fd13061f48bf726322b2424b8bc10e2e47a43148631075a0e945f08be717a62cbcae88bce896b153c24e893087d3482c01f84b517ce205440c8717155e1dbc5648bb707d22ddc1ef92e3242649dc17c923f092a0814b7543e9ad0a2f94321849717820f1c09d8801062e09cc26081752c122f6c3b580bf16f208a449c8bef044e113c1f444c1892e2f0413983c7062e078c8f980bf11e62f6c46f968d114a200c5f744b59032125c5e084b517ca183c5578847195a20145e78bdb232a2b242508b77176e05f43bc9234896b206425a8aae894b05f42a884a4896b2b242518497178205f42a8860f176e129618b83c705e1128e327864d17b632b45f24497871a0e645e7884717ed124e0be8b7f11f229ea0a1c07900fa01fc0a142b185620c8a23dc62f0fd25abc23d447f91f22dfa23dc1850fd25abc40292cf263211ec575832288f74d5424f855709ed004e3f2854f0ff60c440094115a6a232244028114888f1cf422344798f7618aa0e9c79503a50cae4b2893a840b143410241278a1a1234102410182024fbc195812688e71a4c53244718d1644ba237c6790cea44a221fc43f09c511464208c76886718f49cd8c5688631d5c983433790020cda20dca3d14ba29d43628a848827286c50c8a170d8a284a205cd5907aa0f1c61d44018b3a18021fdc78d2b5d050e0a18ade87f341d434690f687d71a3c7e643e990061b5a1edc77b2c125cecbb843d782fa193c25091f6873f41ac79181bf1fad0e564048a5a872304540a44383abba23642b64307ab9e189c334415384e60f2c8c9919b25bd004e0098152848f1b9c93c94672b11079630784e6829f4ce418380d281cb193c250876b017e4cbc13983cb02fa224c31d88f511ee458407288c9124622742aa82b90dba4dc40f2824708e6053c1f5436f84e20c4c544436b8eda1b9cba7435b8e76084447a86d91182460c251427d84e61ff4115959684f348740c396bd04fa09e21abc4d7099a058219dcd0518d201c45fa43398fb65bea061d303110d01ce35680c300e5) (q (ReplayFast.packedGroup 6 0x313a056c3cd07d62064056842518920f7c91f8c65082600fa212c65d25c60f3220dcc4918b20fac2cf851718ca198c99b40ad98d631641e683eb0b3e300456d891d129225ec44380ad189e252c48c849d0c2a46543e387bb0b961cf434484c7085211e40d8859887d7315cb788cad100a016c1f58c0118d631646248c37075a0eac40683e908f6212462783232cda153c28587e51292317442887e7048e31921f5cc572de20f321eed44726d605240a387cd0b2e1654017807d26ad0f4e25d83d307ba0fac635441393be25a44c143eb8756188c3f496af075a0e9432d979f0ab21df44098621263206642cb859b10e210942f08e6f05ba0134ad686d122be20b421843dd8c464b9c38c91e518d50f4ebcf84bb07a600fc1e683df05f25cfc91f84590e32556cac692ef2e1249521e9c77d2d0a15643118107026250bc438803f27f217840b99255079b211c61b43c1813a48721ddc3bb1a7a2ba21ddc3c307722b6a1dac7670ce601421b0c51d286101960329089210e19c4846416382c650c20b7c5df02de2a4a11ac76d0dd208d49ca43478e461c6c0788170803f007c2724279803e09e20b7c01f02dd0c3600f8a2a860b007c22d42cd803e0b3216fc01f176102c600f80b0828b007c0a242d5803e22b214bc01f121907de00f890a83ab007c2b141d3803e23f209cc01f11e1048e00f88ec8217007c2b04005803e0012059c01f11a502ae00f88cc8103007c2554033803e00ca035c01f010101a60348bc715b901a65638fc480cb11bc238912c80af03e4555405580aa1a34417405587d64032029cfa7037e3bc200fc845003d0096316935a80473c1c0e5901e80432aec130861314a9007e00f80250042008c059806500d607542a44023803e019403580230a924b3c09140238b96015c34b805500a65c34339802313e62a7c5338a8b0b4214b44eb822b137a04ec1e88fe1105a3f62011d70d0b9619cc33f876f0046179434b8813003e47e40558505021601a43a18161153e0eec545826d0b421cf4975852d12962a9c4eb40698d2e1794055876f10660ec4b86805700d201ac54f83bb14fe26f437a85a10fb61e6c49389c7133610ca085c05714cd02ae8fc866300af20140854023803e019403580ab2e1a074c2a08a71285a4874974863502ea1a3409c8a9e8043009400f806500d6008c02b802101565c340fb85412f3e28ba0fbc0250046015c0108a71003e00940118057004202ac29a970d285a487454f81750cda1a1c09cc5a1137a290c504852d0272275a010c697003e148c306860f052e4b3c54681f7148a24fc01041f78d2e4b3c546805300d201ac3868cad05aa2a5c5348a810de6007436d89bf13e604ec80c40578046009402b860d03ed015e01280b30155008e012802301565c346a780ab003e019403580570a82074ebcf8a7080cf21543484057803e14d4316869700ce015c0358a710aa6299c2f08a8b2292290a055c01f00ca01ac2a48547259e353cbcf80ab14e5008e012801f03a6008c0fb84bb16c202ceb868d4e8047007c01184bb00ca01ac059854080470b7c51b8a7f00ce008c2d092d702620e844d342df852e4b3c54f42d590261c343bd8497152d0a5e16f801e83a7009400f81d303ee0a5c01082d505bf2d84b868a3885ab167c34b86a1003e148c034806b0c5a4b3c546893f148a1c343798a97003a1b6c8ad4021803e019403582d5195a15040108a9e85ab32e49678a68852f1a8400f829710321a5c032806900d61bd42d08843079a1dbc5338cad063a101cba48540852f206434b86a1003e019c032805500a601a4035859f0dea168442185e1079a1dbc4f983bb0a8218b4ba48347080e44f20fbca3d03ab4b3c6a741d3804a007c032806b097615045b0970d1a9e02ce6568a67137a4bac4a489ab13e500960128aa280a31ce425a402580ce01ac2f1801f004a074c3a6858b14ae02cc29a869700ae014c5458a9f1486168430c87dd0a5a275c4f987ff0456014429b8553100a17145388927137a152ca588a0880a301540288f2b017e26f20e9c0250d2e019c03585e3003e015c02a80690dea295c54580b30ede14d4ba4802114862a7c2d0852d080e275c4f9831d045614dc533845721e502ce01f8323153e0e941b040218c620082012c06b003e019402b80510a822d846568759004a18cc3a2858b14ae29c451b89bd111a29fa012c06700d6178c02980252632222452b8537202a0c144de4025804a01ac22280670bc6295c29b8a7f146e185c8a140ab908629aa010c01f00ca01ac2a3876f0a821a5c4098069074a4c6459596af09ce1bd44399749052e074a00fc0b30646007c41e8aa2803f02cc02b805105aa007c28c8a42803f26f4010801f14861dec32e865f0b0e02ac0ea82df03ee0c164f9813b14cd07de034806700d6019472481f714e10b7e2988a3683ef1a5c02a80531ff63ecc7ee83df02fa1632010c0ab140a28fc182877b0cba197c31a8a6b0b0e298c4dc89ef14661834252401f803e26e442489b2803f0d84033806503ee02ac02b8021003e01445028a3f143a219c182865d0cbe063c535817d108e208c54b91e90bb50b5605989bd05aa0d8418642d583aa1a5c02b805100d201ac1da89d707be0f0437b83a5079a210c16a82df15190f3601f8a96876b02ac34b80bf076a2a1c50289ef062e) (ReplayFast.packedGroup 6 0xc72055c5d70baa02aa151c40712b10a860548acd159d00060c3818d2ec6000214fd72f1ff90a461e482ec850f48d447c93a283cb09c431e817d232e07941bb894d0f5a268497c40f78aa2237204bc4a925b245e415180970eee03da142c6d72bae1b4a13ec5d909bd0936a1d967b0f4d05c6068877102e108ce3249190842b0c5c139876504561b1cb7688e512de072c42b420f8936203c13993850ed625d2106c38d053d07ee407896c82170e9c0854151878e124a080c151020103a607483fa81e30f4413e401581e200520bfc32102fd03be28a80ee8377180c2004115902604520d7c4150541067e20a976a809b16240264019901a00620bfc62d060903be077824c812b1f3c04a417b966233b20accc6b107631b20a1c3e5185d04f61e883c71701048641e8c6c82370cfc08d411f8a1e08541a381ba823743bc19f8fff068a447a082c68d202903de3a687ed0886519496c862d2eca488424a86f681c700c408240a9877e102a037c5570b8617242ea8466806b5934088814308cd002e5bc813b0ca6115c00540178ace00ca008cd3926323522007c0e30742003c008801701c6179435080a9074a14d4684860b006a267c4cb9275118225140378635182a09a2037c54f0bd617a438780f708525a04051806f02fa2b2c55b8ab480df01bc5e140f78a9e17a437f86a114ee256c35340e38d42003c008801701ee1794350800f0022005c054853509523424305874701c618d42d1946b230d038e15f854f01c605f49bc894d1342047c45a831319460edc17840e381c631ba085c0b52e1e475402840e3908e30ea054c4a90e8e205c0ee96270cca099c40b81bd050e0a1408585350e8e51ac23085bd24425a0401981af033e046a049c5350ee21d1c18492a680df2adc59f405185ee09dcb6140179a12182c2a786a114ee003c25d85e509860144049801717ba292457f8a4719de05f40bd81770e6e312c1cb8b5508aa084409e806f133e26744cb842d0856230446b89450bd21c3c55b92af122e02a412a886b10be2134090820c802f024c684860b0bca130c00b926c81272c8c0078631074a0eb4684860b00a2179433384c302fa2dcc04990b90732542a049c6a12b06089486a821107d101462f2866709863424350800f012601441d686310732368411190d517f208445b940518bca130c9bc80179292235c4a689a100a2179426186a114ee047c45a8017164a33bc2508b2d18de0e5c07193c51869047e5fd884717a1038e92c8bfa8127003c2f284c30cce415c3188d0926f225344d08a8f00a30e841c68035916a2fec6378b2506de2dd200bcca3056631fa008c38f1a1200445b6801717ea2f441d28b330e5e153c3508a770d2620345fd8613103e267401a8afb131100d639782710d4229dc309881f132e15143d893a31595005e1918b6d002234243508a77001e12ec028801710862dd200bc60b0626153c349880d06de00d42a28863286e005c45f88c111ae267c2b68b6f068630d200bc0350a8a50dc2a7869306262034431827104221cbc55b8017122e111c43788fb07b20d0c42e8b24806b09c4108872f0626257445e88d5254a25c49d48917065e2a9436f86e1024200d2028cd0916da00441d28b4906de2bb2008c3ad107e00441d6836d1a12014439783a117a2328c038c61300e101466848d470e6e184c19d4011875a2c7c4218b24801f003c008811f18a5003e049839701260eb40ac80110516003c0288a0d141e038c63741598022311408fc397012500466848051001e0044049811f0fc618440ac411f875a32d435185e502fd004602880930bca047c3808011196a0eb40bfccd1197e01c457b4011823e1c04008411f823e153c684411f80a20c4c3f18693101a05fc08f886282ff024c028895d02fe2efc684417f996a05fc1d68cd082ff0c4c952411f80a20c4c04987e30bca151408f8cb5075a334439b8cbf06e2207c609899d0686235c1fa411f8e7200460088d088127083c667403584e20c4c108873b0a9e1f8c42f884f10d622a422d811f088e0a4445f88bd120e235c01a8545065a0ddca1b817f0686024c42c82330d5607ec215884a84671b041194447888e02a222dc2710626084439d87e30b4e259c0bf80a8888f021c2538432841f342402887e3041e0ed610887390021083e3068b5902b30ed433b876681c718442178739093a1f8c40f8447133e267493a8919125e2efc265959902b2083c043848101c633e2222c64d0be1003e684800f199d04f6b8c8454801f153c02887e3093a1844362813d0ce2003a0acc54f0c2210bc2bd81590af101465f1844517ae1a8453b8611262a19dc02844458ce62f8c3b38bd687e309c4189842f02122c344b0895d07e25a72219c54f04e20c4c2d3837711ea23dc93a894d22e215d42f744318c7a190c685442587d60e42209c42922e10fae9b5849f28050f4e28e88348427210468440c38952084a009c651002502b605683eb180231ac40083d318922b6c20992e3266e30dc6328695075a2cec20d8c59101a12742a880c326320eac62e87a907d1030e32685510b3e182431785e909ee030a20dc62907b5104e32e8c5925d6252446f83ab074a0fa44878c3687a70f4c2098ada87a713c420d80ad18d60fac49683d30c52313c98c916918b9104e278841b18020fac49b806d07a6))))) (q (q (q (ReplayFast.packedGroup 6 0xeb40ec832902aa089437a821104fa511448990d721b219ac869427d990e13ac32190d0844718bc4bb81e683930dac36686d4827f1f9c1b2402d874a088c314802d027e226463b861712f2320a09fc2230c5204fc1f5827c827f0e94111802d039210a409f41c9ab9e5c8463b8617190504fe1d283ad03b2088c1cc8c3704e20c4c314817506ee23d493a917102134c64649402d874a2ba4111862903920eb40ec8399186e0c4c0e9802d07ca31f40848429027e0a1c3f4976f2e422b0416e955525de045a09fc2711132474409f8c7702ea12643a0852506ee0fdc263410984460e94574862903920fac641828711324c6408443eb8c521fa4bb79294850f0e9414343e58c520e9432c8b19050f176427591588393191c3218c7d0cb2321a084c56b074a31dc1118399186e18a4af28ae9075a07640aa844b021210bc4ae9145214615140e4943684470e94574814104461a1c04bc63d075a076419483a5102207a4189827102fa0dbc9d18287190623cc47b849d09421fa4317894d18ee31f42f580970a961eac1eb815484470e9457481410c7a0eb40ec832907ca18343058c77190607a41cc817d206236844d381550446419a1f2c63d075a07641d290b90c5e320c1b781e887af084448388d70909075e1d2978c81eb03d47e18f0b03ae42121dcc7e9074a18bc1b24315862a0d2e1cc8c58862b0e946458315074a0d2c68f438f908234aa1a5c31314aa30942b694c323d90c561d68b5e84d70c4c1a8890f0ada343a114c94707d250dc18988f311ae15b458b41e780360c8a0ecc3a5168905561d28c9282830e9464540fb989e2cec2078c5c81ef0764b0f912481e75a6c22695c1049903761dc83c31589022e135955080b71e9c24586cf04be4eec58180310d95000e3fe80028037210c00d401d95fa32b4585401b81ba0e9400d898118d5006e02d80dd074a2a6454e840107de203c00e832901ee34fc0458bad25c65bc48ca86351a321f1c3fa8c31062e2c84205813b01f634a432e8ceb028224e405c80bd00362dc413880f3199a5ba447a88f312d6237c4bd898b0696120c2d640fb81ba0e94200808b175a30c4b788d191642102c18b92e30c6a0552045c0dd074a03ec68c80f71a7e016c590840b18620c5c04540fb81ba0e9407b8d3f00b6007408384010f0232b46758b21081603ec694865b2d0a5aa42af81e70e2605d461891d717565bb435a8a5281ef016c20080dd074a4cdc401923f232a0ec45d68c31164203dc68c8cad0cb633ac07d8d2881ef0c5c139923f07624cdc31a87751006200409d82291a524e9407b855111e6089c4bd83150dad08a609d8801247e0ec43ba88032d1a0f94675844f017e1b5c113822880b7100406e83a50eb61d7c69f97411759007606e83a5186203741d283e9003a341c2008b2108160c4c02d8bad25c65bc41ef91950c6a346491f87bb02760554694865d19d6050431183eb07ad055609d817d0aa20e3a02dc0dd074a0fa400e8d0708022c84205831300b63464400813b011634fc99b88030eea18d40aa82270dae113c1f28d29274a15448b188f287cb5a344db8cea82ab09cc1f48313045203dc05f8d292f3e33aa045c8a5042a08ac1fa88e080b703741d28401081632b467580fb1a52196cb5492e902ea1304666401d81ba0e942008b2108160c4c407836d0fca00743d7854f0a9a34a468c805b0cb65aa46568bad266e05d46758273186234fc8f9821504561e1427c401d81ba0e942008b210816203c00e8d19195a5bc46758bad01f634a432d96a9266e05d46188d3f2d5a47ca00ec0dd074a1004590859f003a30c40aa83df247e022c69f4155964230c48c58d290276167c2b5880f175a055469f933710061dd432e83e5124a36fc455440b878e30c2200c8b701b90fee1e7962c87eb1e2467043e5828e052403d802f005a08e414243d987be1044ab243d795223fe2196c1a508bd03766a5884901ba0eb45a240dd9a96037412dc3ab07d103764248d4b01ba07a61cc8c3681bb21246a5825b01ba322c19684a107ae31dc406875d02fa09c418981e92b96324c9768c8287af4b24967839907561f9c6418c3707d2324c0be843281bb2124196875d1a960e643148c3707564c64407827107d2324c18981e90932126c63b8751162205d40ce837709da23d421480dc83d31a4c39a81e90e221e2448393a8865b096c3c08571065a352c4248c7d0836322a196c63d109225fc3c08c7d186e0cb40be8571195a551c64383b10aa2301c18b813b071f4e9c44b893718c50cb66a58781075a2d1413885710cbe321c2a8832d0c12263c603432d84e20eac98c83e919260c4c1b793a3190623d4967832d18ed0ad632688011012129440d838e81f703ec47a894b07ad03ee13982b4818f0c5c1de85510c9a05f49d38897018d01ae24a80fb00d504b69b5814907d604b4a238c8924122eec1ee435786ae16521dfc0ad07c50ea60568b80871f0c5c1e385510e1611142a8962e868f0664a0140f59b8206fc07a4185830a26621a1c1070662056a19fd43d25021e8219dc0fb057612ccb73432d918249d4349827122e24ea49578ab70f0612f4b8b400f801e34e2178c2f115e50c266618b651a3e2c5c0a88c2a860b0ea462e42f199620dbc65d42038aae080a176c54d1306115c2e68920857f2aa468b42b3880e) (ReplayFast.packedGroup 6 0x2d944798369166d004e0f5801316da18a4b6084ad0ea20e641d697830ede13dc2ec931916220cfc0ca8c5d0422418a009c6292d8212b43a883ad286e212447a88f3064649d446b88df09ae1dbcb578b2b26322c4419f87c3070e06741358187059a10a48b88c2a8023019c0098307095a1d443148399075a0eac054881907d221040088b73033a03ec276895d0825019e3148399075a0eac0dd80a900262db412d806701e60ee410940f3874a04fc079810c81f71514420943718d903ce0798c43060a3122079c3a5103203cc1f88a27002103ce2288cce80cf18a40f5874507320eb400983a52f061dbcb5996af263203cc19f87bb0fb247e431a81c100ce310c65c8cc3101e0c4c2a68693066e303a033c61701f6019c5ad8b65275a2d4a033c61707e250dc6718d0f11ee14949df8066838333ec5ab8c4f147609c41ad94368377096c19480a9074a0eb41cc862915622b6c98c822881530e6405483b10c522cac5b683b10c522cac004801b0fed02a61d280a905421e3c60283b71815067e0e683890d1214340e04135940e44fc84d40dd85de0d7a009c25b083612cc00983230e8a18a419480dd162103b6420800881bb0e6409a83a501da03745748bd1079e2ef206ec0dd15960edc5e140ed874a00241dd80ed164504d60ba86290cb20e641d6825b001204344208b231a3631b49a288f311be243c619410d90822dca063c1eb018d03b61e183b718d902e60768141108e09cc154836d09c60f1494b88f5119225ac086819f19161d941158511236a0ae42278c870172140c3ac8c7c821b03b42718317108e043457440ed81da04d4612860f04e62b4c31e83cb258904d60768141007e202409a960903420f6a09ac76f2d0a308c1b6827315a606ec61687fd0eca0f2c1548c17017e115c49c813503ae1054203918d07123c340d0843883af2b4c05f836d04e606ec61687650ede5a14611864303b2075c61541d988ae1dbc3a1897d0f42148c36c88e30a01075e1b6827315a606ec616876f2d0a308c05f87650c860f2c90b83a1181e2cdcba486d9147608da0ddc76f2d0a308c32182a9100648fcb468407182e5b3c3b580bf1856485c1d08c0f039e020c4fd828481db050401f876f102609cc154836d10120c5c1e2929711ea23cc92388c91246237c4bd89a303760a2c39f81e901da18d40eb968503b2088c41681f303c65b3c13e876b044e2c5c58586930fb622d413d887b03f6182424c8af30a9618143a381cf03b6020c14480310509089e3b5876f2d0a0aa405f93850572089c36b8285089e00ac018850105121a0c26b88b5198509f657e8cdb19c604ec4008ba7116a089c33f93830dad07ce47988df04561ffc0f942238ede5a14479897b11be23d449183c5062e09cc93e923f0fea078c11581f389f20d3457e813b19b5078e1398d1119ca2c6c03680bf270a33fc0f1971b198d076694b88f511920f1413982e1080e15dc91f8ce526f62c6a0ebc0ed03d206ec1459297248e268c47a896b078a0c5c0a0803f0ede198c15982230e8e5d243d286d9092a14f436381d72d9e0c340f9823708aa21e415540ed83d206ec1459297248e268c47a896b078a0c5c0a0803f0ede0a8c99b920723f21f1c07681d9044627ac36340edad8e0e741f484550c3632a465c8af301da331a0f4c1bb252e491c4d18141007e09cc0f48237873a0fa2111d297248e268c47a896b078a0c5c01f81410ede38fc45a83090e865b3c3d0831b03ad07a622a86090c36183c30c83db197633dc4f697651a3d06ee1d081ba83b3198c99b81d796362d9c69141bba52e23cc4bd88df078a0c5c01f81410ede2ac45b38b5f2d662d6c0788801027601b45d38b6916ae089c40186d72f3e113c4dd8b52833f16bc64b414186da20ec0eb86fd1482050441d88190b6a2d9c695414183b20db441d81d70dfa2904b9481bb007e09cc40488190b2616d40a08d410c36207411587ff0aee333c27c82e1033d076601f876d0376075c520836d05520fb441d88190b6a2abc0a0861b0c321a1c66784cf0e8e0e8490e9747067e228c0ca82c71a71075e423883b073a32820ddc8471429067e9538cec82ab18fc4c34141879620ec40c8aaf14b20c4c0f783a116e5042605f8f62812f45e496c87b50aba386a016c69524d1004e4248009874a002431481410c12025c5744009874a04240cf83ad03b20e9400981410012320c1b78ae88013004c0a087e30d26067c0aa83a515d211ec0048c8680271f8c34983ad03b2067c1388155062200b400983a50cb62ba4643923d115623cc64187e90ab20f5a0cfc3a503d105561d28c06805b0eb40ec83a5194200b464b8ae9263205542b887450eda07a413896d5079e23d451d88c10db24a8c957402d874a32840098635075a07641cc8ae9186e0eec16296d480270e940cf8ca10446320c574802d0c1218a40a08013180d00b61d2819f027e0e94574819f19421924016822326be320cac183ad03b20ca40aa8225042209f486a860b0c2e050444c8c76833f0e9401682231906075cac18ae9075a07640d58287100650548fc819f05ce05041cc81d3046e06540dd42e78c7a182c1b79115186e4c841734287874a088c641802d03ae560c57483ad03b20ca414387e707325abc61b81950dee0dbc429862502810a1e1d2802d04464d7c0eb958315d2)) (q (ReplayFast.packedGroup 6 0x5ee004817a870b0024283438180122aea1b5c00908d50da600485b486cb0024570435f8012164a1adc00915ad0d3600485d0869700241c2433f80122aba19bc0090d510c6e0048aac862b0024492430d8012257a184c00911210c1600488a285e7002447442f18012208206fc00901bd0bbe00485aa85db002426742e78012118a172c00908b90b4e00495de859b00249e942c780124ab2162c00915310ae60048a9c856700244fa42ab80122d1a150c00918110a3e0048c02850f002469b427d80122dc213dc009199909d60048cea84e7002468c426b80122c8212dc00918d5092e0048d288453002462d42278012327a111c0091831084e0048c30841700245d641f3801235220f6c009187107a60048d1c83c7002469641dd80120eba0ebc0090c6507260048c108383002462f41bb8012341a0c0c009184105560048cfc827f002462841338012335a07dc0090fe502de40a8275038e02da076c0ed1026006c19187dd0c3202e409983b101f648fc4ac813f078e2dec6168333166e079497c8c25133e19744b589df182d04fe3ee854d10122b4c55f8b1b062e0cccb198ab1133a4be2099c61907022b4c07686430c32167c0998c170012006c30c83230ad6176458a84e301722dec1ef92e32dc244f432e8632826715ac2cf8133184a176458a84e301722dec1ef919525c648fc89e87c70fea30b42fb82ed267a303a099d2c50e020c6207dc4e3078e0ecc57440ed801216d42c98619078e0e02054c25704960e7a033c4a108aa267c4cb87b3072900f61a88b7a805b002469f401d801219243218d1c80270024547400f8e8e1dc4007401181f6337c31b8cda801f4a9c01e80928013004c004800f075a00441d283ab03c60074b868399168a0fa45af8b5315622d5c59d84a10c162cb2009c00f075a00b45ad4009801e0eb41d280130012019a009c8410025019e1d58b288027003c1d68b72801f003c033801307723422009c013015218bc4bb8b6c8153003c0168cf5001e004c6568399189e33541d5801119ee12841f48b6d100a00441cc8cf7075a49f41d88b0503825b745964067801e209c42083b9027d007632f9444801f02a4033802d0c620eac1f48009001e03b45b6836f165600741d8966d11f250da076c3ab07d21f94004863103c61dbc98c839909ce317462b865f04223124b36894911ae4f14600400f80ce0eac1f480090c6202a42b593191082003a054c067075600441f495cd0629019e033802d07560fa40088d0b00220e6462c8011015204cc47a891919761d042b584b101da10a4ac78cdf195a0e3a076c011015204cc18a9675041603b2099d1ed184903b613887e511ea23cc46088d7051e0ff494d40a980220e940048bc880cf0eac03380ed07d1019e1d2806700122f3a033c3e902660ed43f28741093a153c406856b16da02a41cc83b50fca12742a7880d0ad60eb40c08067037630040aa8c6483771f9424e854f101a592c5698155163506061d68011061231720aac74110a215a447991ed075102a63a283ad1a7230cc3f380671a821a5442887ff0ad223cc46d8baf23da082c63680a903b904ce12d839918860dbc5794125a5d6084c4a5402d802607240eb825b03c600b409981552e1a18dc2cf83ad024a2d5c9ff9315169904961cc80130392075c406855104b6078c01681bb026606042cf970d0bb205543b783290e8a0eb4350833f0c6e307c2e681b1034206cc0d58211206e3acc7c49063010e07b40f583f30f7a04920c0c0112e1a0554258859f0bb21dbc1948745075a1a8419f863716560ec41cc81c10b9a4c5472290ce82ab1dbc1948745075a1a8419f970d0c6e167c3188399165617641d881c10b9a182c867821116760c4c1798ab0826700b40eb8551101a0eb45b981bb186500b60eb802d0266333c0eb802d02660ca42a886370b3e0eb400886311a721f9cb1c8441073231b418981e9152a350423481552eca4b643308ced0db212843b1845705ca453433e899082ab1a542a8880d19d2342443281550c1624cc0c08cec83d30ca42a8880d0b3e0eb4ba3836b0b7e33a4684851f0bb21fd4105860b1cee236c6194133865215442cf83ad2e1a07a42ec81f310060dac67d8133277e330c3058631073239dc62e9643185507ce2cf970d03d217642a8880d03e618c4964839926322cac3ec8c5d19f64efc69783b10626182c73b87fd2d7d07ce0f4970d00220e641788c4283d30eb45b287e725922d32016c32903ae0eb425d81e916ca5c341cc8b5700ce2cec3f28b69062600b20f4c1d725d6253c9238949129612ec40681e92e1a07cc1cc8213062647b460f84d91859084e3a08c650b520ea20f9d70d06520eb45ca8067076250dc1cc8c5c83d3075c975894f248e30cc8f6839918d906ee34981ba83c72db400941d984e248c20ebc25b03ae0044194831483af1d2c0eb825b2b9a47a40088cf70fca153419483ad16be2db40338d230d2a590c61241d780220d2a0e4c84100250606b4f8c1a824b040c0c08124837720043d4413f874a320a08fc7410b51043608f82d281f718fc31c8d0a81e708ac63240a98d6e1af4375841e80cf1f9c3a581c88027002412d4011874a004400483ab179d00461d583e900ce18a400896c107320eb41d581bb0152004c59d8b5b101e2db426b978304da2d5c98c89af0a9a) (q (ReplayFast.packedGroup 6 0xe0400d8323128e193400980470c1e138c8fc83e90622200433187df015e13849cd8261116a31dcbb28c9283cf1f7c1f440758482079a013c147029201d401341e982fa05ea037c4a900dd065e306839e831f0f4410a416b82d64d72074c25301d1061600c897c82f7465c1ba87011d810136026967682cf204c168406f8e8e099a01ac65b100a01bc93580348287188caac8559020e04c4a1783a70b362cf4268414180163192038c17d00e20c4c38086ff06ee23e4aff40b1a2f2085c05882e8827b3f3c33f8fcc826b17fc0c741218aa24e32088c8051cdd03ce05c85b281e32e74076803e81df3cfc7f781bf210d02ae055834c81975144bce4027804e032a00ec4190033007400c8185019e0be41a680b903e5007600e80f0819f0e340ac406981de033a00ec06905f2006400e86351076082c1ce83e9055e1fec1af40f1871a00640ac40ab81720562034c185003303c40558407247e007431a8411082a0b840f3831d05f6090401f919f14fa0e741f487df0222045c09e813b062203cc2e585d926d601a46da86090c460064b7d8c58822f2dec05c8c0081e71f7c09e83110a2619140f780f31701044655f8ad3163615dc56d40ab815603c617c81e6815702ac0f3824104b502ae135840703ce48fc18e803f005a082c0788212813f1e7c24681fc803b007415181e6803b007417c82fb013e101c20a8369066e0c141a6864304de0e341ce8159067e05041e58313026a0dc484d85d9248e1a1c4d6914105fa133431181e2803b027c00e8407082a4dac09a838d0241007604f8407082a0ac403982b1028607a40558fd106e6007442182be81571a1c33d81a12035027e0c28407082a0be404f820d0269027e04f82ff06020be42038415015604440b3832e82230b541bc95730656463418d409f832e1044203841505f6027c0d0886903320e341ce8da12b920da419f81170d0e27fa04fc19706020be4989811105fe10541c681a1031e137c04f85b902ce07c4a7f841702f5065e1818196865f01cc1b44197832e101c20a836900e656dc1af834d07a2068438f866d022d065e2af8407082a065c303917b097248bc18dc0c106d10c0e17c8184832f10540d0926b09bd05ee35d819702f504862f382b102860f1c090416b82d64fe40ca85d9091e10240d281ab07360c0a0f4c2b1028604ec15f831b108607a2181d6cb10661c84aad416ba7f210540b542eb8f16131425f8e9c85bf35fcade84488503183c033427f8e525be212ace1d114106de8b892af122e15b423e825506aa4bea066c0472409018637384fb00c256a200bc27f0506005a029c3df0efa0332011c281004606dc02942819f7e3e9c0dc8ed884d33e947de81b91dad09762a68cf684af04ec59b4247a1162d047e740fd8c32183c67b403d807a2e1a03fc0fd0a8201fc0239205072e0c0a120c047124d087e20a977c843b150c02f90a4813700a404d821f0439046608c881e847f197c84941df8422241c46b93a922e215b4197825708fa2eca0d7c54f0c7a0baa0bcc47f130904e64cb8545133e24640bc923d289a1322025c13b0c86077a01fc337035e315c01f8b9f017209ca01fc273007e09cc09c8273009633d430c87dd1846204c0d78c5707be2c2c19996fb16b5012e3be82410746321c1ef92e305f248fc5a884592b7a08fc909979f045e03acac6804b154109061398139035e315c13980b9173e0f7c91f8d11048209c439f801b0646308c4048b0b047e4e24b0481f711ea336cb1f8cb884830e845ad423f84e6342c0d78c571616308c1e3831716cd08ae32e8dbd2f0906be139813904e606bc68d8047124e00fa0d7c83b04e504e64238c8682371fb4123410f86420c7c09c841d05bd03361b28833008e20140668b0b04d62c140768ada819b20dc41988050cc6188c41987bb0f8e201406681af0659033641987bb102620142128ad3106e0dac3318069106620143dd839d15c62c4cb8484e915821504256810e80974d8c12e82f908b2012c066836680d348fc92a8419233e01a4343811a835f06bc40341bd842600b4135820b001609d2023c38d072e0d2c3b783a5100620143dd8047105a0f841b581bd04560904b71823f233e0ea401880292e9201fc03b87a708d2032c2908540837b204c4238213005a09f4105800b14da09d446388c504d225ec8fd806d070a5e7c0dd4047872e0d2c1d28803100a06f44238213005a09f4140824b0756082c0238a6d04ea231400791fb07090eae0de884704260e9440287c9276e0e4c1b1838106d64824bad4281837a200c423802d04260d2c4ac83a50f92197413a836b00160a0410541bd869625641cb83a510061f246038c9706d606f432e8c7d00162e1c140c18d276d06f65a282270e7e200c64b869512b20e944028663191606f45c3800f04de31dc9758973129506f611389590c6a1f244098281276e06f40ba8c7713520e4c1f4422b8c86301c64b8b87027608ac7f0811526d60fe21d4d6e3233e5c2a1d2c805074a0e3464343a5900a0e8e4238272873f18f49604081810213b2005c22b0eca002a0f2c60f03c905ae1d18184821f06640b5810e87331dbc20387a486cf10641ce83668087010c04c9578802f205400b801e871f17e414b412d90124e7a004c00902590afe00482be804300240104159801205620a1c0090285) (ReplayFast.packedGroup 6 0x2cc88790cd09aa1aca006c14d006e32ac0068085213e0b5c03188611252220c21185330d063df48d981011f9d02a607786830255027e311865b05ee4874aad8719097212dc04f83bb0b2a0ee416e8e6f23860fca04fc1b51c6e586201cd21d2ab61c6425b943500720eea04ec0070c460c0c32d82f702d6165432e8559032a4874aad8719096e1be404f405f864a526201cc07d1931001e0cc86232f3e017c019856b243a556cb9084b70cb6001ca23871900a60bdc4098069012a532c01c81fc80d31c6403481be812b0024229408b81b23ab406b8f14800f511c38c805305ee006419f81d107320eec1d28af119e21ccc07c956f090e1254b73815d0682114ca4480d504a6001c33f8ead1d4606e4746405f8ab205a40c89785243a556c64c871900be0cfc0fa83992dce0e9202fcc9928620b0a019c559052e556c09880330ab2041c2cd85f7060500ce2ac82972ab6156414b8813020e056c04a805f01520c7c0c4832905ee02740b082e1006650e415382bb2ca200ac418833f2d1a17dc9048131073a50bc1f1808b055206540ce82df0076014c2b582dd045e32ac05b82d70d0e303205bc14d016e2454077812911062344ad78d6d2c3902de0a680b71b72217c69d8d61119e03a205bc5290a5e32a2054c65b289e160cac5403383160bdcb429209106217dc04e8131073a50bc2ac8189067e0bdc41883e31026041c0ad8321063e00cc21b80532d0a5a3404a805f0da20a5c0b082e1065215ac59e84dd05ba39bc0a6822f0a8202dc11e80e31c3e35f401d80a9021e34ec48a80e710be218443588eb188e1874740410f821e36e2054c0a9049e171a087c10f026a1a3c10e41359ec211d4859410f88ee12048538687228d02764098559020e056c04a8321063e0bdc38d809d006610dc087968d03f9043e4098559020e056c04a805f021e0c8418f809d006610dc2ac8813020e056c1908297031204d4a17865b0235037612980dc823739bc37a410f90261564083815b063e0bdc36b95c5059648fa04ac10f07820fc200bc55910060bdc40983eb05a20c0403083c30fda0f940ad843d0236086c04a801f052e005c0ed81c50141046e18088030746046a0e8c813021a0e620dfd2b7058504e62dd829e825f071c15f827f256e04ba095c68f2115047613a938504f503ce78a9071055a41f2058cc430c2e0bca040c62d016a1d540589179088604ac10b8080817f13dc079831480e701cc02940bb8c7a078a059c6b3016606fc7aa84c51ebd02ce175900e815f3f740df8f288147210c00c835480a70dac13580a306d201d41f487df108602bc02983df075e4b84b78865d15e618d401f939b161d02be1358adb01722afa051c39d06d5012e15881f0807b09e40e74021823a05d4051822d036a21ac0eb888127c900260098947015e2954010979f0702138c0578a5500360bdcb4280bb0276211c40a802109e6002402380cd060600f405f818d285a188caac80b307ba0b3438c829d1dd10026279838109c602bc52a801b05ee5a1405d813b07d20d4c1888847102a00840f38c3701720f1c5c386230012012c0ba81f718ee0b3439e852503de207c09c8b45057e3f9a025c3c70276006c17b968525fe23dc44e804b0d1a1a3c3439015201e077416e81d122d902be1c0884700260d4405785e5070232b406684f315a200f430783f507d10d4605785e500360e040098cad063a251c56883b10c1e09860f48c36815f098405780bb0702138c61b82b515d1098642383808043098452a80210036004c1a88047060618d4066803d0702211c1f48365195a13cc1fac067072e2d121b2c26114aa02bc1a8426180260d44066803d0036011c17b894704c20e04b4280bb2d1a13cc2ec80bf0c32211c271830d06ca31dcba2806c86a30d4400d801305ee251c130838107d201c452a968501da02ea1a8cc3706a23002191d3e70645027e04f832280c3018419143a987520c8a08dc11b064508fe11f832287330e6419140b7816e0c8a097c12f0645003e007832286770cec191405b80b60c8a1f9caef064505be0b7832287e3135c191424d849a0c8a0b8c1710645024e0498322846b08d4191410b82160c8a028c05106450fb6251832287d713ec191433386660c8a1f2c9f106450f6e92a832282cf059c19142c985920c8a1ebcb4306450aee15d8322830b0614191408381060c8a153c2a706450f465818322879f2b941914295852a0c8a1e5c4d306450f164b2832287875d1c19140db81b60c8a047c08f06450b0e161832280df01bc19142b7856e0c8a1ddc5a506450ee621d832282ff05fc19143b588b20c8a1d9d5ef06450ebeb708322875b21dc19143ab8d720c8a1d2d70b064507f60fe8322874751f4191439faf0e0c8a1cdd21506450e16ba4832286f35c7c1914377ae7e0c8a1b3d70f06450d96b43832283ef07dc1914355ad9e0c8a0e7c1cf0645071e0e38322863b0c7419141ad835a0c8a1a6d3db06450d2ea228322867f49f419143378a720c8a197d2a706450cae9288322863725641914303a3f20c8a180c6e706450bfe376832285fb1e5c19142fb8ee60c8a17cc77106450bde3b7832285c31d2419142d58e8e0c8a168c74306450afe17b8322856314f419142a38a6a0c8a133c53b064509063d28322842b1e84191420d8f4e0c8a057c0bb0bca)))) (q (q (ReplayFast.packedGroup 6 0x196c005801f1026006417b82d504820e1424a82050812014cb3486270065007e0038075003200a400680530cba196c00582f7102600ac1ef801f05a206141aa81d1042a147417f806b2dc6051c0198af108a6008c1d0805d0bea06c4156839d0086058469283e916fa0c541ac402b803200a4006865d067e00743e381f5035618141d296e70585007e07d801900a60bdc409882d07be0e4400f9501002a26d4069807900ee00ac14283d6803f0f7c00c824d00ea0174021831504e6007c02a804d19621ce40aa4029801a014c32d800b000e0bdc01c807528a200a401e84050711010e05c8043007e045c62480a3028101765c080f10415013603a804304e6013402a8cb102aa04cc349820e80ab01d402682870d260b4c21788ab0391013662181c1085e04fa021c0b9007e310c6278c5d275a312201ec01900a6103401e84db05b602fa014c00d007200a41ce97088053197411780d1005202641ec4039807212b41f882d5001a1974409803d002e4f2c0b38127008500f61a7816e8073003432d945100a61974005800710260d8cb06940f24e6150427485f3068620b401ac30d0399007e8038f570396413200bc00d00a6196c00580071026007c00b8389105a00cc18685f300be00f41f18329020e0aa4160815b15e2174c198815d00aa114a00bc01f001a014c32d800b000e0134006865b000e0bdc409882d0722051c07d803500f60b4402e8489002d007e006865b003e00bc0a4801f096e1594302800d00a6197432d800b000e0e24416805f267a00f4029830d0712204c19483e3055200fc0d881b30686057c045845300720af45788055859e037201cc81305b20a4c062805502762af200fc00d00a6002c4098039071220b402f803d071e00cc2f9801f07c60a0c0d980a080bf0e4c01ec363012900e6006865d0cb60bdc01e846d0072051cb34851c80bb003432e865b03ee14740a3405b80b6211c5c3405b817200ea026c30d0f4500e600680530cba196c0058007009a011c4168038809b003432d8813006a0e4201cc7a309d62acc19a84f6806b041c006865b001651440048ac2801b0bdcb42800d2c12003401a95cf00a6002c01c81c307a6051a01cc00d006a00e201ec803050900e617b970105ee00e418581bf0c0d00e60299455045601cc0a580c0806b00340d586010f8e0c0a018cff11e82072c820400d834206540064017839e2bd40b0400d89be002e00382f72d0a1762003c007001620b43dd8559001a188c300819915810036029800d000e002c41692e9100620143e487bb0ab205ac9b582dd09ba005c0b686231d2a1804973859b22da4bbc1e286b11e8a0cf400440178ab255acaa283c50bfd003600583df0032001c41692e9100620143e4979f0c46074c9738729074a0b0c1d482090d621474aa284788017002c00388050f921eec2ac82f70c4604c4a1788710b360444987833d074e050c0718123043207fc0e78e5a8017002c0038053100a1eec4098623084a5e7c17b800d002e00c40cc940305ba2b8c977801d00b500c6029955b00d20e2200bc55902d65db40ca8038801b188c2ac9239033235ba005c00710560b44023881300160ddc19981dc8017001c41582d100a620143dd88130c461094bcf82f7029e002c1d083630012005c07a400b85a2011c3dd82f703ba00640c282150a3a12542a0951b1535001e00388130ab21fb40ad800b0c46156414b831f026255642ad81228017204c1818559000e1fb40ad82d105ee0004aad80690e520034bcf86230226014c00580310032061410a851d06765514019c7330d0e1ccc33f813d1e2a072c816403180a60d8c0048453002f069459e400d8c465e7c003865b23a2579400b803480170174994400785ee00cc0038303013a027c0c6800d007a077401982f7001a00f41f8826d060619743118007013a027c16a818b031a05d4029865b0ab2204c00c833f073e0de41c280830762000414486d902b600c43ec828502361654214800b18ca0dd447a92751a5e59045b4400b8016305c624818f1731002e0058c2b166e59044ae89350a8a262c1ba8bfe8017002c5c0936f11ea25ac4c5803e8017002c01f400d801a0e84026405b801203d2026c2f7060619740298007013a027c0ba818d102617f400681c705c2061c0c5816504da0cfc1d8803b06ea23d4491804d108e02e45c3404d823a082a01dc3cd04b5003640982f70066001c04e86230606027c0c685fd00b6197432d800d265605d40298559033a077416f833f073e10141d89209009a4bf40a68cab00be01e403b8703044a00c401d931f04721bd45f8803f037a045c01f8801027604f43408c95019211dc37186c31469017e181865d001a001c04e809f031a00cc409804d0c4617f42ac805f09d1003618182f7000e027404f85fd031a00cc409800d00b7006412881dc801b0c0c32e80070c46165432d855905ba45b404e809f25de39bc9d885fd031a014c31a80330ad6003401892a9084e08842f082a502e61afc02d82f70766077202dc0530cba196c1d0805b033a02a4029863500c632e404280910d0641fc8398eaf236624ac123823081233f2c3fc8256810b1a3c34380af221e43343598e31201e0d141184063810a1a3c059400d85ba45b4737818d2a9e0f2c1708091044a077419f8405015200343478687122a) (ReplayFast.packedGroup 6 0x163c11280370092002c02783ff237e173c046904c801700642048449080a055c001856b283a2b6400d80190892007c3968001001e0c2401a859f00a6190c03a804d25f60c44005804500c900ce02980410362066401940418f82014c001801b000201040d08254808332ac2b5873315e234940d9858f08ca0d040208dd504761a347da401f8036000400783090b3e014c03a8019000615ac17b88130482085424a801f06060cfc1cf86630a12567c14a8011066e54d437a811b00f6090c132814700ba1f041d0840900c60a642298733089206c42c7805680bb167c00d801905ee08541208495001e007c18180010cc60e7c00886f500f6051c1328243023654d419b8813052a567c284805300ea07e400d839f067e000418480750032000c2b58813073a0e842048299040e114c399844902b6160421080579a4a0d040208a0304d1007e00d801905ee0854120849500061eec3e388032a6a1bd408d80770a82007c416832d0831007e00d801905ee085412084951006046c001831b03a2023c527801f08f1003e2cf801b0032000c17b800105aa18b4007832f0482198c133831b266e046c20484de8057000c02b84788023200c00d88130a1214143688ca7160e0aea007c01b05ee00641c24003800606ec008800f003600041cb800300a6005c1de824b2f2e096a008c00f00060e84113400f8006006c000801100ea092c029802b0b3e32b4b78820b00ba096c0be8317001e1dfc09988f7094218ec006894d143d0176159822301ca0a3a015c0030036000400880750496014c00c831504e600ac197803525d625244bd8887166e0604147836f046d00ae001801b000209cc33192e3266e06f2008c0030022005c15040118006006c000824b000606ec001822700a600ac00888ff0726000c13e83bd03d6002420182e3019a082a008c60b00a618f4001894d127a593c465806d04ea00d4008803e8057014c001801b0002092c12d81bb001f09f413881ae8007006c0008003001e32b400c8075065e014c01a83a1005602b401f80ed19ee07945ab402b8036003c01581e7000632b4000807500a610c400c832f006a017401f80b900cb4e6c62c402b873a003e0018cad108e320c029802b001e0e5c3ee8c8705ea30da015c01b0002020a007c01b0002014c032843100360004041884700560194001801b102601c401a82d501860e6c007806f065e024c180946b17f901c61318c82805700ac032ccad00050046aaf83e10cbe006c17b8813047e0b54151839302e20a6c1b1800926960192001c011000601d43f58075003600041cb80530c8e020c18c88470e7e2d12008c00300ea1fba001c0030022211c1ce8c7c8023000c00883e919aa312403880528023000c00d800119bd000e00188050022006c000807300fe020e4238c8a80ff006c000839f00f302e45d0407380062014008801b108e01cc641839f01722e72039c003100a014c008807107d2211c0f2839d0a4d004600d82f70002316462786392542252c491803b00320e7c0298b81270a4dc401a852305aa0902001c01b000203f401f801118b213dc0018c65100601ae33183028023006c00080110cc6211c029803f0036000407e806b03ce0fa4189830306361fd41d881e904ba2692035c053007e006c2ec800101fa0bdc409810700d6322c27581e502fa000c8ac8b4520aa325c0eb82e110060922035d2e301720172034c1a1068d018e0d081991c3a23bc37c835709d1017e573807280ab099c21f404d90c223ac91b835d09de3c7414682110dca3b1201ec2e701be0b8c17240218206008201ac27b108e014c01a803d009a015465c8c0f007a0ad4621405590860c741a583b10c6a310c026817d0c1e05ea026ccbb10860002021c50500fd00f601e807518ed00f6667883b04f500e617c83d0806b20ec667403180a60b1c05d402983e60f54109402382ea17b200fc053288e066c0d381c2802f211c109400da6e21d4c9d2400b807e0a1c13d84730495001e7f98f430396410a000c00705ee204c005800d0c6a196c32e8053002e05d42fd85f7003e006490483a1032a0e740ce84e92b7a00a416a83f1070a036c00080230e1220b40ad86af01f5008e33f8075003204e41ef8387004500a603a83e900520bc4058813907be1a1c02e8153008609d2014c0750e120f7c02e804304ea0c54084402380ba1a1c079401f803e065400b401f801a005c32d9209001a005c00585f7000e13a4ade865b00a60c3400f86870b61007e00b80070016003432d85f7003e00ac029813d04e604ec109401f831a005e006805300460e4c00f80290cba196c0058007019a002401a801719120c340184035990a552c5614023801a196c00f80530016001c17b8813004620cc3e38035191200e418684da807301a40d58604806b001c00f800d00a6197432d800b002e052c01a40238046007c006865b000e00e4015c03b108e00aa01cc007003e0034029865d0cb6002c18a827b007a07ac01c827505de149485a8361229d00f600f8226807300342fa8609003e001c13d865b062a014c32e863505ee204c0f5803f04ea00e429282d10d2205844ab8bb91246005c4c18361069a00b201cc27b04ea06ec9d682868057321c0768c828047007c17b82d503aa4cf43e383e3067d007e00f8023067e1f1c99e4023801a)) (q (ReplayFast.packedGroup 6 0x42141f1837f2046011c1be837b001a12ec00280030ad6006c40981b303623a9c7bc80870206007c0ab93dd10fa22540c1863d211a2b0c02181ac803f000c409801e803b002c1f78017002a014c0f583bd06c6001c84283e3008e0dec00684bb0006006c0008813007a422c00e801f8afa16140ad401d800e002c00b83ef06c6014c0f58015077a42141f1837f2046006c00684bb000200f484581b11ef206cc753815700420b8c423820a800f006c00a821f00160fbc1b1800d097600040d58007061243ea003c00b07de0d8c0d581a90036005400e9583001a12ec000803d000d0076005800d09760fbc001811526a2058cae387ed005e4d8407b4007835206ac76181952086021c07081a51f2a014c001856b00360bdc40980071fe65dec04d9663176900560068005019a02b2006c00b07de00d40068053002e07ac1de801100120d8c00e839707d209f400f820b07c24cec00a401f8622000c00d826f05c60e0c1a48287078600b200ec00b07de001401d401180160fbc002800f872600ea006c8470015001600588470016014c00b80050036000412580c7004d0016109800b003600140008053007e031c125400580a6006c000824b000a1c0400583ef002e0db400d831d07c60c5c1db8179006a007c00e827d0e760a1a002c00b07de0db400d831d07c6003401a801f04fa006c000800b002e000c1f7836d063a0f8c0068035003e092c0be801d069618d418b83b703d615ac0ec8271057209d414388f511e623dcb3f874f113a1eac2aa802d03c208d405e800503be0fa2006c01b0002092c0058017076e05f4bc78b7e8017003c00880750036002c000839d0742008c01f83e9069618d4006825b18b231245c082811675003600d800f001600fc1a58635000200940298075074200cc1ce83e90622201401183b100221bc41b888f7129a003401581e900fd00ae125936904e9003600d8001001e014c03a83a100660e741f483110022008c00c82f706120b5412085230056092c13a800d041500ae3078078804f32b401f40258036002c18e803e8023006c03a801900060004409839f07be5bc497187bb0f8e200c1da866300220b2402980cb030a0834075825f047a00e4a5a8da109225db40cf400f801e008e6568022801f089c00d8001191631f4007803500360004173802712321cf48c28639004a263400180230aae20142b58a2119261a4c3ed802b186e0e5c0c48b4500a60fa41ca80a508aa04dc5c3899d02ea05dc9db830f03bd00ae0078027004a324c3ed80350c72014c0be8136804f003c01a873d00360004173894b133e31f428d87ab103d009600180230fda080c00d82d10d42003c4c680350e7a20242ab880500020b9c2b58919124631f431c85252b1e461421483ad056e325c10086950ec613f404484ff086a035c482886b014e0a2cb0a95f5031230da011c00b007d003e005803f044e003c1cb805b003f0e9c402801b000618b405a805501020b54409810b057e014413b81c723aa12bc097832304ca096408696b927c2064c274400f801e089a002c0030aae201400d8813034600940bf804b0009007600185570c5a1fb496c917905d2080c0988e1a802b006c16a82f7028a4eda007c01b05aa0bdc0008c8b18fa2d14307863900a6079461b839307d211540338997170e25140a28023276d002e0018015006a18b4005859f00360bdc000800f008e0eacaf9400f802a00d400d800b044e0004645860f186e003c00d800119161544113800307da020463e8c932eae1a4c3ed894903f6301a00ac01b0016089c0008c8b0c1e4bac4a689a1002a22d46494015803600040058c8b25d6252c113860f0c6e005419f801d003600046458003072e03345a28b8700c2047c64b401d80a60ec41308226802b006c000800b19164bac4a48551044e011c4018c07186e325c09683e9074e003e5a281e500a5002e2cf801b0002002c00a80350612003a00ac01b030a006400180010c5a0cbc221802b00d5003e1d0801b00a601d40008033001e00545af8c592df60e740f340158036000403a80530066003c005801906aa0ad40928b3a801f00dc125400b8036014c03a8001001e00d4184801f0e5a0b84019801500160074013803784b6054413e40278036000403a8053001e0c24019801d0aa200d40cb894b24ea006410686d9004e0e744d84027972607943ed8b64803b2d7c1258c590672347a00ac01b00a6000403a8033027620040078309006a190c001856b0b960e7409083e916be29bc1258c591a3e079c08c400b803e167c00d8053000600040058037002a1014a28833f06360f3c034805e802b00dc00d82fd000201d42cf805305c200cc0078309006a000c409801d07b60054a238027028e1f341c8807d2a421664416808e802b006c01b801d00a604ec400864300ea00040ae8041036606c40d08015202e0484416824b00fe316200ac01b0b3e014c00e813b0032000c2b580010b9e1a348e48fc11ed63e8c74b8373020603843318509002a32aca0e4041820a3f3a01bc003003610240d281ab28060cfa019cc2504262cdc0f28c008023006c00080588017006c000859f0f760c0c33184f1073e0044286850900ea007c170810707d20cfc3ec82fd001e0c2400c8003081210144368033093e48240a3814907ba055c03d80ff0366) (q (ReplayFast.packedGroup 4 0x3a000c0010496006c000801700a6000c00c800b074200241c5894d001a2dfc4058035248e001c19789ad04e209d425082450f5e0fea006c015000500260058003071a096c1e4800e8003002c4208001046e000a000c0030036002c02986490032002400782b9058a00043fd8311071a004413896d505220abc47a88f3248e00b493a88c111ae26b41aa8233050e1bec10881b71475002600483a1000d002600d800b00a6192400e881505560e5c0f68009055e0ccc006401d80161fec1094001800200a200bc0010061005600080ce80270004055401180020562007c00106bd0036000835a801700040f9400980020f9a002c83b0002000c1c6815910860bec0018019000a07940048035070a1b64005861900020ca41af82ed1a560f1c04b8962801700040f287df08aa5bec4cb8545268e05d41838c26801300043ef861b2df630ca002c005000f0004182400587420014000801b07ce0afc1958367279601441938355234500161c683970002211c41d8b488007004c000c00b07de0014000800f00110006008800b00a6005c1de81eb001a0fbc002801b00020d8c0018397077e421400381ab223d001e30d860d0451000e00583ef06c6014c0f5800d0976006c0008007003a41e400183092115000e005805303d60fbc00b8015077a) (ReplayFast.packedGroup 1 0x6014c00380010012001411b4009871a004c000400780360064000832f006a1cf430d839d03ce207c4cb85450742014c00a80072712)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h112 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3015 57),Z7262,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4405,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1626 64),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2344,Z6354,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z174 68),Z3415,Z7431,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4688,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5613,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u48 Z2467 48),Z6692,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3620,Z7656,(R u1 Z389 1)⟩,⟨Z1228,(R Z5013 u79 79),Z1228,Z1228⟩,⟨Z2002,(R (R Z5783 u60 60) u124 124),Z2002,Z2002⟩,⟨(R u53 Z2725 53),Z6928,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3827,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u94 Z1479 94),(R (R Z5232 u60 60) u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2169,Z6074,Z2169,Z2169⟩,⟨Z2859,Z7077,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u94 Z3203 94),Z7295,(R u65 Z25 65)⟩,⟨Z914,(R (R Z4459 u60 60) u124 124),Z914,Z914⟩,⟨(R u65 Z1694 65),(R Z5471 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2380,Z6430,Z2380,Z2380⟩⟩,⟨⟨Z225,Z3469,Z7462,Z225⟩,⟨(R u94 Z1117 94),(R (R Z4726 u60 60) u124 124),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R u53 Z1885 53),(R (R Z5651 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2560,Z6773,Z2560,Z2560⟩⟩,⟨⟨Z456,Z3683,Z7703,Z456⟩,⟨(R u121 Z1271 121),(R (R (R Z5054 u60 60) u79 79) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2029,Z5827,Z2029,Z2029⟩,⟨(R u117 Z2744 117),Z6954,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z3878,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R (R Z5289 u60 60) u124 124),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2194,Z6146,Z2194,Z2194⟩,⟨(R Z2907 u128 128),Z7168,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u48 Z3274 48) 64),Z7348,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4542 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1750,Z5528,Z1750,Z1750⟩,⟨(R u48 Z2407 48),Z6514,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z302,Z3531,Z7506,Z302⟩,⟨Z1160,(R Z4935 u79 79),Z1160,Z1160⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2622,Z6833,Z2622,Z2622⟩⟩,⟨⟨Z517,Z3726,Z7791,Z517⟩,⟨Z1347,Z5115,Z1347,Z1347⟩,⟨(R Z2078 u112 112),(R (R Z5867 u60 60) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2763 53),Z6987,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z711,(R Z4118 u79 79),Z711,Z711⟩,⟨Z1562,(R (R Z5337 u60 60) u124 124),Z1562,Z1562⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨(R u121 Z2933 121),Z7190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3355,Z7405,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4604,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z5576,Z1802,Z1802⟩,⟨(R Z2448 u112 112),Z6630,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3577,Z7576,(R u4 Z346 4)⟩,⟨Z1182,(R Z4982 u79 79),Z1182,Z1182⟩,⟨Z1968,Z5731,Z1968,Z1968⟩,⟨Z2679,Z6909,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z574 68),Z3780,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u91 91),Z5170,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),Z7025,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z729,Z4310,Z729,Z729⟩,⟨Z1594,(R (R Z5379 u60 60) u124 124),Z1594,Z1594⟩,⟨(R (R Z2293 u112 112) u124 124),Z6286,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 Z2954 57),Z7224,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),Z7273,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4412 u60 60) u124 124),Z859,Z859⟩,⟨(R u94 Z1635 94),(R Z5441 u91 91),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2348,Z6374,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z181 1),Z3422,Z7439,(R u1 Z181 1)⟩,⟨Z1070,(R (R Z4698 u60 60) u124 124),Z1070,Z1070⟩,⟨(R u68 Z1853 68),Z5628,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6719,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3642,Z7665,(R u65 Z415 65)⟩,⟨Z1232,(R Z5021 u79 79),Z1232,Z1232⟩,⟨Z2008,(R (R Z5787 u60 60) u124 124),Z2008,Z2008⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3837,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,Z5245,Z1499,Z1499⟩,⟨Z2176,Z6090,Z2176,Z2176⟩,⟨(R u64 Z2877 64),Z7090,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3221 64),Z7300,(R u65 Z29 65)⟩,⟨Z930,Z4468,Z930,Z930⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨(R u78 Z2384 78),Z6450,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R Z250 u14 14),Z3481,Z7469,(R Z250 u14 14)⟩,⟨Z1129,(R Z4910 u79 79),Z1129,Z1129⟩,⟨(R u117 Z1900 117),(R (R Z5660 u60 60) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2582,Z6785,Z2582,Z2582⟩⟩,⟨⟨(R Z466 u14 14),Z3696,Z7718,(R Z466 u14 14)⟩,⟨Z1288,Z5075,Z1288,Z1288⟩,⟨(R u48 Z2035 48),(R (R Z5835 u60 60) u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2751 117),Z6965,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z3883,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u94 Z1544 94),(R (R Z5307 u60 60) u124 124),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨(R Z2911 u128 128),Z7176,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 (R u48 Z3284 48) 64),Z7367,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4551,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,(R (R Z5539 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u48 Z2411 48),Z6570,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z317,Z3540,Z7537,Z317⟩,⟨Z1165,(R (R (R Z4949 u60 60) u79 79) u124 124),Z1165,Z1165⟩,⟨Z1948,(R (R Z5702 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2639,Z6884,Z2639,Z2639⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3737,Z7823,(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,Z5126,Z1363,Z1363⟩,⟨(R Z2082 u112 112),(R (R Z5872 u60 60) u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u117 Z2783 117),Z7003,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z715,Z4186,Z715,Z715⟩,⟨Z1566,Z5344,Z1566,Z1566⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z7195,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3373,Z7411,(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z4616,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨(R (R Z2452 u79 79) u112 112),Z6646,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3583,Z7598,(R u4 Z353 4)⟩,⟨Z1197,(R (R (R Z4988 u60 60) u79 79) u124 124),Z1197,Z1197⟩,⟨Z1973,Z5748,Z1973,Z1973⟩,⟨Z2699,Z6913,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z583 68),Z3787,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z5184 u60 60) u124 124),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2131,Z6018,Z2131,Z2131⟩,⟨(R u53 Z2821 53),Z7037,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z766,(R Z4328 u91 91),Z766,Z766⟩,⟨(R Z1603 u79 79),Z5396,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2316,Z6306,Z2316,Z2316⟩,⟨(R u121 Z2978 121),Z7235,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3136 117) 121),Z7280,(R u1 Z16 1)⟩,⟨Z882,Z4420,Z882,Z882⟩,⟨(R u94 Z1643 94),(R Z5452 u91 91),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2353,Z6390,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z206 65),Z3428,Z7453,(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),(R (R Z4710 u60 60) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u68 Z1860 68),Z5639,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2476 48),Z6734,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3649,Z7675,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5034 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2018,(R (R Z5808 u60 60) u124 124),Z2018,Z2018⟩,⟨(R u53 Z2736 53),Z6939,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3861,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u94 Z1531 94),Z5256,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2180,Z6110,Z2180,Z2180⟩,⟨Z2891,Z7116,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3258 u128 128),Z7304,(R u65 Z33 65)⟩,⟨Z941,Z4496,Z941,Z941⟩,⟨Z1734,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1734,Z1734⟩,⟨(R u78 Z2394 78),Z6470,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z264,Z3495,Z7476,Z264⟩,⟨Z1146,(R (R (R Z4918 u60 60) u79 79) u124 124),Z1146,Z1146⟩,⟨(R u117 Z1909 117),(R (R Z5669 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2602,Z6791,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z485 78),Z3712,Z7727,(R u78 Z485 78)⟩,⟨(R u94 Z1315 94),Z5086,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u48 Z2044 48),Z5855,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2755 53),Z6973,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4066 u79 79),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2216,Z6186,Z2216,Z2216⟩,⟨(R u57 Z2922 57),Z7181,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3331,Z7385,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4560,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,Z5549,Z1770,Z1770⟩,⟨Z2417,Z6590,Z2417,Z2417⟩⟩,⟨⟨(R Z332 u79 79),Z3548,Z7558,(R Z332 u79 79)⟩,⟨Z1174,(R (R Z4960 u79 79) u91 91),Z1174,Z1174⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨Z2660,Z6895,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z554 4),Z3756,Z7834,(R u4 Z554 4)⟩,⟨Z1395,Z5137,Z1395,Z1395⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z7007,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z719,Z4212,Z719,Z719⟩,⟨Z1570,Z5351,Z1570,Z1570⟩,⟨(R u48 Z2249 48),Z6250,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2942 121),Z7199,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3380,Z7418,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R (R Z4640 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z5587,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u48 Z2459 48),Z6662,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3591,Z7603,(R u68 Z367 68)⟩,⟨Z1208,(R Z4994 u79 79),Z1208,Z1208⟩,⟨Z1977,Z5753,Z1977,Z1977⟩,⟨(R Z2714 u124 124),Z6919,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3799,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u30 30),(R (R Z5190 u60 60) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2149,Z6038,Z2149,Z2149⟩,⟨(R u117 Z2835 117),Z7048,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1611,Z5411,Z1611,Z1611⟩,⟨Z2321,Z6326,Z2321,Z2321⟩,⟨(R u121 Z2982 121),Z7243,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7285,(R u65 Z21 65)⟩,⟨Z899,Z4440,Z899,Z899⟩,⟨(R Z1657 u128 128),(R Z5462 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u48 Z2360 48),Z6414,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3463,Z7457,(R u65 Z213 65)⟩,⟨(R u94 Z1110 94),(R (R Z4721 u60 60) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1871,Z5646,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6752,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3675,Z7685,(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R Z5046 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2025,(R (R Z5814 u60 60) u124 124),Z2025,Z2025⟩,⟨(R u117 Z2740 117),Z6943,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z3874,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5265 u60 60) u124 124),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2186,Z6126,Z2186,Z2186⟩,⟨Z2898,Z7150,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3263,Z7334,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),Z4508,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1743,Z5519,Z1743,Z1743⟩,⟨(R u48 Z2403 48),Z6486,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z281,Z3503,Z7483,Z281⟩,⟨Z1155,(R Z4928 u79 79),Z1155,Z1155⟩,⟨(R u117 Z1917 117),(R (R Z5677 u60 60) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2609,Z6823,Z2609,Z2609⟩⟩,⟨⟨Z506,Z3719,Z7783,Z506⟩,⟨Z1328,(R Z5100 u91 91),Z1328,Z1328⟩,⟨Z2066,(R (R Z5861 u60 60) u124 124),Z2066,Z2066⟩,⟨(R u53 Z2759 53),Z6979,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z707,(R Z4108 u79 79),Z707,Z707⟩,⟨Z1557,(R Z5325 u91 91),Z1557,Z1557⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z7185,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3341,Z7395,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4582,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R (R Z5563 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2438,Z6610,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z339 4),Z3568,Z7564,(R u4 Z339 4)⟩,⟨Z1178,(R Z4975 u79 79),Z1178,Z1178⟩,⟨Z1963,Z5717,Z1963,Z1963⟩,⟨Z2666,Z6904,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z561 4),Z3762,Z7843,(R u4 Z561 4)⟩,⟨Z1415,Z5156,Z1415,Z1415⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2806,Z7014,Z2806,Z2806⟩⟩,⟨⟨Z723,Z4248,Z723,Z723⟩,⟨Z1578,Z5368,Z1578,Z1578⟩,⟨(R (R Z2289 u112 112) u124 124),Z6270,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3386,Z7423,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),Z4676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z5596,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u48 Z2463 48),Z6674,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3596,Z7637,(R u68 Z377 68)⟩,⟨Z1217,(R Z5004 u79 79),Z1217,Z1217⟩,⟨Z1990,Z5766,Z1990,Z1990⟩,⟨(R Z2718 u124 124),Z6924,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z613,Z3806,Z613,Z613⟩,⟨Z1473,Z5206,Z1473,Z1473⟩,⟨Z2157,Z6054,Z2157,Z2157⟩,⟨(R u117 Z2845 117),Z7071,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4368 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1615 64),(R (R Z5416 u60 60) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2332,Z6338,Z2332,Z2332⟩,⟨(R u57 Z3011 57),Z7258,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3036 121),Z7263,(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z4407,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1627 u30 30),(R Z5429 u91 91),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2345,Z6358,Z2345,Z2345⟩⟩,⟨⟨Z175,Z3417,Z7432,Z175⟩,⟨(R u117 Z1065 117),Z4690,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R (R Z5614 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6694,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3633,Z7660,(R u1 Z392 1)⟩,⟨Z1229,(R Z5015 u79 79),Z1229,Z1229⟩,⟨Z2003,Z5784,Z2003,Z2003⟩,⟨(R u53 Z2726 53),Z6929,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z624 u14 14),Z3830,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u94 Z1481 94),Z5233,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2173,Z6078,Z2173,Z2173⟩,⟨Z2866,Z7078,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 Z3204 94),Z7296,(R u65 Z26 65)⟩,⟨Z915,(R (R Z4460 u60 60) u124 124),Z915,Z915⟩,⟨(R u65 Z1698 65),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2381 78),Z6434,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z228,Z3470,Z7464,Z228⟩,⟨(R u94 Z1119 94),(R (R Z4728 u60 60) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u53 Z1887 53),Z5652,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2573,Z6774,Z2573,Z2573⟩⟩,⟨⟨(R Z461 u14 14),Z3684,Z7706,(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R (R (R Z5055 u60 60) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R (R Z5829 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u117 Z2745 117),Z6960,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3879,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u94 Z1541 94),Z5290,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2196,Z6150,Z2196,Z2196⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R u48 Z3278 48) 64),Z7349,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R (R Z4544 u60 60) u124 124),Z970,Z970⟩,⟨Z1755,(R (R Z5529 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u48 Z2408 48),Z6518,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z303,Z3536,Z7508,Z303⟩,⟨Z1161,(R Z4936 u79 79),Z1161,Z1161⟩,⟨Z1939,(R (R Z5695 u60 60) u124 124),Z1939,Z1939⟩,⟨Z2623,Z6835,Z2623,Z2623⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3729,Z7808,(R (R Z540 u79 79) u91 91)⟩,⟨Z1348,Z5117,Z1348,Z1348⟩,⟨Z2079,(R (R Z5869 u60 60) u124 124),Z2079,Z2079⟩,⟨(R u117 Z2780 117),Z6988,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z712,Z4127,Z712,Z712⟩,⟨Z1563,Z5339,Z1563,Z1563⟩,⟨Z2238,Z6218,Z2238,Z2238⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3357,Z7406,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,Z5577,Z1808,Z1808⟩,⟨(R (R Z2449 u79 79) u112 112),Z6634,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3578,Z7582,(R u4 Z347 4)⟩,⟨Z1184,(R Z4983 u79 79),Z1184,Z1184⟩,⟨Z1970,(R (R Z5740 u60 60) u124 124),Z1970,Z1970⟩,⟨(R Z2691 u60 60),Z6910,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z577 68),Z3782,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1442 u91 91) u124 124),Z5171,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2818 53),Z7027,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z730,Z4312,Z730,Z730⟩,⟨(R (R Z1600 u79 79) u91 91),Z5381,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6294,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3116 53) 57),Z7274,(R u1 Z13 1)⟩,⟨Z864,Z4416,Z864,Z864⟩,⟨Z1637,(R Z5442 u91 91),Z1637,Z1637⟩,⟨(R u48 Z2349 48),Z6378,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u1 Z182 1),Z3424,Z7440,(R u1 Z182 1)⟩,⟨Z1076,(R (R Z4700 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u68 Z1854 68),(R (R Z5629 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2472 48),Z6725,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3644,Z7667,(R u65 Z418 65)⟩,⟨Z1233,(R (R (R Z5026 u60 60) u79 79) u124 124),Z1233,Z1233⟩,⟨Z2010,(R (R Z5793 u60 60) u124 124),Z2010,Z2010⟩,⟨(R u53 Z2731 53),Z6935,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3840,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u94 Z1527 94),Z5246,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2177,Z6094,Z2177,Z2177⟩,⟨Z2878,Z7112,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,Z7301,(R u65 Z30 65)⟩,⟨Z935,Z4476,Z935,Z935⟩,⟨Z1720,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1720,Z1720⟩,⟨Z2391,Z6458,Z2391,Z2391⟩⟩,⟨⟨(R Z253 u14 14),Z3488,Z7472,(R Z253 u14 14)⟩,⟨Z1134,(R Z4912 u79 79),Z1134,Z1134⟩,⟨(R u117 Z1903 117),Z5663,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2585,Z6787,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z473 78),Z3707,Z7719,(R u78 Z473 78)⟩,⟨Z1302,Z5076,Z1302,Z1302⟩,⟨(R u48 Z2038 48),(R (R Z5836 u60 60) u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2752 117),Z6966,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z3885,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u94 (R u78 Z1545 78) 94),Z5309,(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2212,Z6174,Z2212,Z2212⟩,⟨(R u57 Z2917 57),Z7177,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z7368,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4554,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1763,Z5541,Z1763,Z1763⟩,⟨Z2412,Z6574,Z2412,Z2412⟩⟩,⟨⟨(R Z328 u79 79),Z3543,Z7542,(R Z328 u79 79)⟩,⟨Z1166,(R Z4951 u79 79),Z1166,Z1166⟩,⟨Z1949,Z5703,Z1949,Z1949⟩,⟨Z2646,Z6885,Z2646,Z2646⟩⟩,⟨⟨Z546,Z3738,Z7825,Z546⟩,⟨Z1364,Z5130,Z1364,Z1364⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z7004,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z716,Z4188,Z716,Z716⟩,⟨Z1567,Z5346,Z1567,Z1567⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z7196,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3375,Z7412,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4636,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R (R Z5584 u60 60) u124 124),Z1816,Z1816⟩,⟨(R u48 Z2455 48),Z6654,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3585,Z7599,(R u68 Z361 68)⟩,⟨Z1203,(R Z4989 u79 79),Z1203,Z1203⟩,⟨Z1974,(R (R Z5750 u60 60) u124 124),Z1974,Z1974⟩,⟨Z2704,Z6914,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z586 68),Z3789,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1446 u124 124),Z5186,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R u53 Z2822 53),Z7038,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u48 Z768 48),(R Z4330 u91 91),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1604 u79 79) u91 91),(R (R Z5405 u60 60) u124 124),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨(R u121 Z2979 121),Z7236,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3142 117) 121),Z7281,(R u1 Z17 1)⟩,⟨Z885,Z4424,Z885,Z885⟩,⟨(R u94 Z1644 94),(R Z5453 u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2354,Z6394,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z207 65),Z3430,Z7454,(R u65 Z207 65)⟩,⟨(R u94 Z1104 94),(R (R Z4711 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u68 Z1862 68),(R (R Z5640 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6736,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3651,Z7676,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5035 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2021,(R (R Z5811 u60 60) u124 124),Z2021,Z2021⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3866,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u94 (R u78 Z1532 78) 94),Z5262,(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨Z2892,Z7123,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3259 u128 128),Z7305,(R u65 Z34 65)⟩,⟨Z942,Z4500,Z942,Z942⟩,⟨Z1735,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1735,Z1735⟩,⟨(R Z2395 u112 112),Z6474,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3498,Z7477,(R u78 Z269 78)⟩,⟨Z1151,(R Z4919 u79 79),Z1151,Z1151⟩,⟨(R u117 Z1911 117),Z5670,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2605,Z6801,Z2605,Z2605⟩⟩,⟨⟨Z490,Z3713,Z7776,Z490⟩,⟨(R u94 Z1319 94),Z5087,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2053,Z5856,Z2053,Z2053⟩,⟨(R u53 Z2756 53),Z6976,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4072 u79 79),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1554,(R Z5317 u91 91),Z1554,Z1554⟩,⟨Z2220,Z6190,Z2220,Z2220⟩,⟨(R u57 Z2926 57),Z7182,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3335,Z7386,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4568,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,Z5550,Z1773,Z1773⟩,⟨Z2419,Z6594,Z2419,Z2419⟩⟩,⟨⟨(R Z333 u79 79),Z3550,Z7559,(R Z333 u79 79)⟩,⟨Z1175,(R (R (R (R Z4963 u60 60) u79 79) u91 91) u124 124),Z1175,Z1175⟩,⟨Z1959,Z5713,Z1959,Z1959⟩,⟨Z2661,Z6901,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z555 4),Z3758,Z7837,(R u4 Z555 4)⟩,⟨Z1396,(R (R Z5145 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u57 Z2099 57),Z5970,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2788 117),Z7009,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z720,Z4240,Z720,Z720⟩,⟨Z1571,(R (R Z5360 u60 60) u124 124),Z1571,Z1571⟩,⟨(R Z2266 u60 60),Z6258,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2943 121),Z7200,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3382,Z7419,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4644,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),Z5590,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6664,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3593,Z7613,(R u68 Z371 68)⟩,⟨Z1209,(R (R (R Z4999 u60 60) u79 79) u124 124),Z1209,Z1209⟩,⟨Z1982,Z5757,Z1982,Z1982⟩,⟨Z2715,Z6920,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z592 68),Z3801,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u30 30),(R (R Z5191 u60 60) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2151,Z6042,Z2151,Z2151⟩,⟨(R u117 Z2836 117),Z7053,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z796 78),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1612,(R (R Z5412 u60 60) u124 124),Z1612,Z1612⟩,⟨Z2322,Z6328,Z2322,Z2322⟩,⟨(R Z2998 u124 124),Z7244,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3170 64),Z7287,(R u65 Z22 65)⟩,⟨Z908,Z4448,Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5467 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2362 48),Z6418,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3464,Z7458,(R u65 Z214 65)⟩,⟨(R u94 Z1113 94),(R (R Z4722 u60 60) u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u53 Z1874 53),(R (R Z5647 u60 60) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6756,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z436,Z3677,Z7698,Z436⟩,⟨(R u57 Z1251 57),(R (R (R Z5048 u60 60) u79 79) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2026,(R (R Z5815 u60 60) u124 124),Z2026,Z2026⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3875,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u94 Z1537 94),Z5273,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z2901,Z7156,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u48 Z3267 48) 64),Z7337,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4510,Z966,Z966⟩,⟨Z1744,Z5520,Z1744,Z1744⟩,⟨(R u48 Z2404 48),Z6498,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z289,Z3505,Z7484,Z289⟩,⟨Z1156,(R Z4929 u79 79),Z1156,Z1156⟩,⟨Z1924,(R (R Z5684 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2610,Z6825,Z2610,Z2610⟩⟩,⟨⟨Z512,Z3721,Z7785,Z512⟩,⟨(R u94 Z1331 94),(R (R Z5112 u60 60) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2068,Z5862,Z2068,Z2068⟩,⟨(R u53 Z2760 53),Z6980,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z708,(R (R (R Z4110 u60 60) u79 79) u124 124),Z708,Z708⟩,⟨Z1558,(R Z5326 u91 91),Z1558,Z1558⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7186,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3351,Z7399,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4584,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨Z2439,Z6614,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z340 4),Z3570,Z7567,(R u4 Z340 4)⟩,⟨Z1179,(R (R (R Z4976 u60 60) u79 79) u124 124),Z1179,Z1179⟩,⟨Z1964,(R (R Z5722 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2667,Z6905,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z563 4),Z3763,Z7844,(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),(R (R Z5162 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 Z2117 121),Z5986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2807 53),Z7018,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1581,(R (R Z5370 u60 60) u124 124),Z1581,Z1581⟩,⟨(R Z2290 u112 112),Z6274,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u57 Z2951 57),Z7220,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3388,Z7428,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z4682 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5604,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6678,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3611,Z7639,(R u68 Z378 68)⟩,⟨Z1223,(R Z5007 u79 79),Z1223,Z1223⟩,⟨Z1995,(R (R Z5776 u60 60) u124 124),Z1995,Z1995⟩,⟨(R u53 Z2721 53),Z6925,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z614,Z3808,Z614,Z614⟩,⟨(R u94 Z1474 94),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2161,Z6058,Z2161,Z2161⟩,⟨(R u117 Z2846 117),Z7073,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z833,Z4378,Z833,Z833⟩,⟨Z1623,Z5417,Z1623,Z1623⟩,⟨Z2334,Z6340,Z2334,Z2334⟩,⟨(R u57 Z3012 57),Z7259,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3037 121),Z7266,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4408,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1633 94),(R Z5430 u91 91),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2346,Z6366,Z2346,Z2346⟩⟩,⟨⟨(R u1 Z176 1),Z3418,Z7435,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),Z5621,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2469 48),Z6702,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3635,Z7661,(R u1 Z398 1)⟩,⟨Z1230,(R (R (R Z5018 u60 60) u79 79) u124 124),Z1230,Z1230⟩,⟨Z2005,Z5785,Z2005,Z2005⟩,⟨(R u53 Z2727 53),Z6932,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3833,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2174,Z6082,Z2174,Z2174⟩,⟨(R u64 Z2870 64),Z7079,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3205 u128 128),Z7298,(R u65 Z27 65)⟩,⟨Z916,Z4464,Z916,Z916⟩,⟨(R u65 Z1700 65),(R (R (R Z5485 u60 60) u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2382,Z6438,Z2382,Z2382⟩⟩,⟨⟨Z244,Z3471,Z7466,Z244⟩,⟨(R u94 Z1120 94),Z4731,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u53 Z1888 53),Z5657,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2576,Z6781,Z2576,Z2576⟩⟩,⟨⟨(R Z462 u14 14),Z3686,Z7708,(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5056 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2032 48),(R (R Z5832 u60 60) u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2747 117),Z6962,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z3881,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u94 (R u78 Z1542 78) 94),Z5301,(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨(R Z2909 u128 128),Z7174,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3279 64),Z7364,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4548,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,Z5531,Z1760,Z1760⟩,⟨(R u48 Z2409 48),Z6522,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z304,Z3538,Z7514,Z304⟩,⟨Z1163,(R Z4938 u79 79),Z1163,Z1163⟩,⟨Z1942,Z5698,Z1942,Z1942⟩,⟨Z2634,Z6837,Z2634,Z2634⟩⟩,⟨⟨(R Z543 u91 91),Z3733,Z7812,(R Z543 u91 91)⟩,⟨Z1349,(R (R Z5124 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2080 u112 112),(R (R Z5870 u60 60) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u117 Z2781 117),Z6989,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z713,(R (R Z4178 u60 60) u124 124),Z713,Z713⟩,⟨Z1564,Z5340,Z1564,Z1564⟩,⟨Z2239,Z6222,Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z7193,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3359,Z7407,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R Z4610 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R Z5578 u60 60) u124 124),Z1813,Z1813⟩,⟨(R (R Z2450 u79 79) u112 112),Z6638,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3579,Z7584,(R u4 Z351 4)⟩,⟨Z1186,(R Z4985 u79 79),Z1186,Z1186⟩,⟨Z1971,(R (R Z5744 u60 60) u124 124),Z1971,Z1971⟩,⟨(R Z2692 u60 60),Z6911,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z580 68),Z3784,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1443 u91 91) u124 124),(R (R Z5180 u60 60) u124 124),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨(R u121 Z2126 121),Z6010,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2819 53),Z7031,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z731,(R Z4316 u91 91),Z731,Z731⟩,⟨(R Z1601 u91 91),(R (R Z5387 u60 60) u124 124),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u57 Z2956 57),Z7232,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),Z7278,(R u1 Z14 1)⟩,⟨Z869,Z4417,Z869,Z869⟩,⟨Z1638,(R Z5449 u91 91),Z1638,Z1638⟩,⟨(R u48 Z2350 48),Z6382,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3425,Z7441,(R u1 Z186 1)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨(R u68 Z1857 68),Z5630,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6726,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3645,Z7671,(R u65 Z421 65)⟩,⟨Z1234,(R Z5030 u79 79),Z1234,Z1234⟩,⟨Z2012,Z5802,Z2012,Z2012⟩,⟨(R u53 Z2732 53),Z6937,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3841,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u94 (R u78 Z1529 78) 94),Z5247,(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨(R u64 Z2879 64),Z7113,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3256,Z7302,(R u65 Z31 65)⟩,⟨Z938,Z4480,Z938,Z938⟩,⟨Z1726,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1726,Z1726⟩,⟨(R u78 Z2392 78),Z6462,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R Z254 u14 14),Z3489,Z7474,(R Z254 u14 14)⟩,⟨Z1135,(R Z4913 u79 79),Z1135,Z1135⟩,⟨(R u117 Z1905 117),Z5664,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2598,Z6788,Z2598,Z2598⟩⟩,⟨⟨Z476,Z3708,Z7720,Z476⟩,⟨(R Z1310 u30 30),Z5084,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u48 Z2039 48),Z5837,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2753,Z6967,Z2753,Z2753⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z3886,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R Z5310 u60 60) u124 124),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2214,Z6178,Z2214,Z2214⟩,⟨(R u57 Z2918 57),Z7179,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3321,Z7372,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4556,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,Z5547,Z1764,Z1764⟩,⟨Z2414,Z6578,Z2414,Z2414⟩⟩,⟨⟨(R Z329 u79 79),Z3546,Z7553,(R Z329 u79 79)⟩,⟨Z1169,(R (R Z4952 u79 79) u91 91),Z1169,Z1169⟩,⟨Z1951,(R (R Z5705 u60 60) u124 124),Z1951,Z1951⟩,⟨Z2648,Z6886,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z548 4),Z3739,Z7827,(R u4 Z548 4)⟩,⟨Z1367,(R (R Z5135 u60 60) u124 124),Z1367,Z1367⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2785 117),Z7005,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z717,Z4200,Z717,Z717⟩,⟨Z1568,Z5348,Z1568,Z1568⟩,⟨(R u48 Z2243 48),Z6242,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z2940 121),Z7197,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3376,Z7414,(R u68 Z164 68)⟩,⟨Z1023,(R (R Z4638 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1817,(R (R Z5585 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6658,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3586,Z7600,(R u68 Z365 68)⟩,⟨Z1205,(R Z4990 u79 79),Z1205,Z1205⟩,⟨Z1975,(R (R Z5751 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2705,Z6915,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z587 68),Z3791,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R (R Z5187 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨(R u117 Z2833 117),Z7042,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u48 Z777 48),(R Z4352 u91 91),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5407,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2319,Z6318,Z2319,Z2319⟩,⟨(R u121 Z2980 121),Z7239,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3148 117) 121),Z7283,(R u1 Z18 1)⟩,⟨Z888,Z4430,Z888,Z888⟩,⟨(R u94 Z1646 94),(R Z5455 u91 91),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2356,Z6402,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z208 65),Z3441,Z7455,(R u65 Z208 65)⟩,⟨(R u94 Z1107 94),(R (R Z4712 u60 60) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u68 Z1863 68),Z5642,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6740,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3671,Z7682,(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R Z5042 u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2023,Z5812,Z2023,Z2023⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z3868,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u94 Z1533 94),Z5263,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2184,Z6118,Z2184,Z2184⟩,⟨Z2895,Z7124,Z2895,Z2895⟩⟩⟩,⟨⟨⟨Z35,(R Z3260 u128 128),Z7309,Z35⟩,⟨Z950,(R (R Z4502 u60 60) u124 124),Z950,Z950⟩,⟨Z1736,(R Z5508 u91 91),Z1736,Z1736⟩,⟨Z2401,Z6478,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z274 78),Z3500,Z7479,(R u78 Z274 78)⟩,⟨Z1153,(R Z4920 u79 79),Z1153,Z1153⟩,⟨(R u117 Z1913 117),Z5671,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2607,Z6820,Z2607,Z2607⟩⟩,⟨⟨Z493,Z3716,Z7777,Z493⟩,⟨(R u94 Z1325 94),(R Z5088 u91 91),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2059,(R (R Z5857 u60 60) u124 124),Z2059,Z2059⟩,⟨(R u53 Z2757 53),Z6977,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4082 u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1555,(R Z5322 u91 91),Z1555,Z1555⟩,⟨Z2221,Z6197,Z2221,Z2221⟩,⟨(R u57 Z2927 57),Z7183,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3337,Z7389,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4578 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1777,Z5555,Z1777,Z1777⟩,⟨Z2420,Z6602,Z2420,Z2420⟩⟩,⟨⟨Z334,Z3563,Z7561,Z334⟩,⟨Z1176,(R (R Z4965 u79 79) u91 91),Z1176,Z1176⟩,⟨Z1961,(R (R Z5714 u60 60) u124 124),Z1961,Z1961⟩,⟨Z2662,Z6902,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z557 4),Z3760,Z7838,(R u4 Z557 4)⟩,⟨Z1397,Z5147,Z1397,Z1397⟩,⟨(R u57 Z2102 57),Z5974,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2789 117),Z7010,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z721,(R (R Z4242 u60 60) u124 124),Z721,Z721⟩,⟨Z1572,Z5361,Z1572,Z1572⟩,⟨Z2270,Z6262,Z2270,Z2270⟩,⟨(R u121 Z2944 121),Z7209,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3384,Z7420,(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),Z4648,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1827 4),Z5594,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2461 48),Z6666,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3594,Z7623,(R u68 Z372 68)⟩,⟨Z1210,(R Z5000 u79 79),Z1210,Z1210⟩,⟨Z1984,(R (R Z5758 u60 60) u124 124),Z1984,Z1984⟩,⟨(R Z2716 u124 124),Z6921,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,⟨(R Z1471 u30 30),Z5192,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2154,Z6046,Z2154,Z2154⟩,⟨(R u117 Z2843 117),Z7062,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4361 u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u64 Z1613 64),Z5414,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2323,Z6330,Z2323,Z2323⟩,⟨Z2999,Z7245,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3172 64),Z7290,(R u65 Z23 65)⟩,⟨Z911,Z4456,Z911,Z911⟩,⟨(R u65 Z1689 65),(R Z5468 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2365,Z6422,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z218 65),Z3465,Z7459,(R u65 Z218 65)⟩,⟨Z1114,(R (R Z4723 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z5648,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6758,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z440,Z3680,Z7699,Z440⟩,⟨(R u121 Z1268 121),(R (R (R Z5051 u60 60) u79 79) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2027,Z5816,Z2027,Z2027⟩,⟨(R u117 Z2742 117),Z6948,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z3876,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u94 (R u78 Z1538 78) 94),(R (R Z5274 u60 60) u124 124),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨Z2904,Z7159,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u48 Z3272 48) 64),Z7340,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z4512,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1746,Z5521,Z1746,Z1746⟩,⟨(R u48 Z2405 48),Z6502,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z290,Z3527,Z7486,Z290⟩,⟨Z1157,(R Z4932 u79 79),Z1157,Z1157⟩,⟨Z1931,Z5685,Z1931,Z1931⟩,⟨Z2611,Z6827,Z2611,Z2611⟩⟩,⟨⟨Z514,Z3722,Z7787,Z514⟩,⟨Z1338,Z5113,Z1338,Z1338⟩,⟨Z2072,(R (R Z5863 u60 60) u124 124),Z2072,Z2072⟩,⟨(R u53 Z2761 53),Z6983,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z709,(R (R (R Z4112 u60 60) u79 79) u124 124),Z709,Z709⟩,⟨Z1559,Z5327,Z1559,Z1559⟩,⟨Z2233,Z6210,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z7188,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3352,Z7400,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4588,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R (R Z5574 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2441,Z6618,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z341 4),Z3574,Z7572,(R u4 Z341 4)⟩,⟨Z1180,(R Z4978 u79 79),Z1180,Z1180⟩,⟨Z1965,Z5724,Z1965,Z1965⟩,⟨Z2669,Z6906,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z564 4),Z3775,Z7849,(R u4 Z564 4)⟩,⟨(R Z1419 u60 60),Z5163,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2119 121),Z5994,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2809 53),Z7020,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z725,Z4275,Z725,Z725⟩,⟨Z1583,Z5372,Z1583,Z1583⟩,⟨(R (R Z2291 u112 112) u124 124),Z6278,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u57 Z2952 57),Z7221,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3412,Z7429,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R (R Z4683 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R (R Z5605 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2465 48),Z6682,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3613,Z7641,(R u68 Z379 68)⟩,⟨Z1224,(R (R (R Z5009 u60 60) u79 79) u124 124),Z1224,Z1224⟩,⟨Z1998,Z5777,Z1998,Z1998⟩,⟨(R u53 Z2722 53),Z6926,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z615,Z3823,Z615,Z615⟩,⟨(R u94 Z1475 94),(R Z5221 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2163,Z6066,Z2163,Z2163⟩,⟨(R u117 Z2847 117),Z7075,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z840 65),Z4380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1624 64),(R Z5418 u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2336,Z6342,Z2336,Z2336⟩,⟨(R u57 Z3013 57),Z7260,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3039 121),Z7267,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4410 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1634 94),(R (R (R Z5440 u60 60) u91 91) u124 124),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2347,Z6370,Z2347,Z2347⟩⟩,⟨⟨(R u1 Z180 1),Z3420,Z7438,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R (R Z5622 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6716,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u1 Z404 1),Z3641,Z7663,(R u1 Z404 1)⟩,⟨Z1231,(R Z5019 u79 79),Z1231,Z1231⟩,⟨Z2007,(R (R Z5786 u60 60) u124 124),Z2007,Z2007⟩,⟨(R u53 Z2728 53),Z6933,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3835,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,(R (R Z5244 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨(R u64 Z2876 64),Z7080,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,Z7299,(R u65 Z28 65)⟩,⟨Z917,Z4466,Z917,Z917⟩,⟨Z1706,(R Z5487 u91 91),Z1706,Z1706⟩,⟨(R u78 Z2383 78),Z6442,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3472,Z7468,(R Z249 u14 14)⟩,⟨Z1125,(R Z4908 u79 79),Z1125,Z1125⟩,⟨(R u53 Z1891 53),Z5659,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2581,Z6782,Z2581,Z2581⟩⟩,⟨⟨Z464,Z3689,Z7712,Z464⟩,⟨(R Z1282 u91 91),(R (R Z5070 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2033,Z5833,Z2033,Z2033⟩,⟨(R u117 Z2748 117),Z6964,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3882,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u94 (R u78 Z1543 78) 94),Z5303,(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R Z2910 u128 128),Z7175,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u48 Z3280 48) 64),Z7365,Z88⟩,⟨(R u4 Z976 4),Z4549,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u48 Z2410 48),Z6526,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z307,Z3539,Z7518,Z307⟩,⟨Z1164,(R Z4939 u79 79),Z1164,Z1164⟩,⟨Z1945,(R (R Z5699 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2635,Z6872,Z2635,Z2635⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3735,Z7819,(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,Z5125,Z1358,Z1358⟩,⟨(R Z2081 u112 112),Z5871,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u117 Z2782 117),Z6990,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z714,(R (R Z4180 u60 60) u124 124),Z714,Z714⟩,⟨Z1565,Z5342,Z1565,Z1565⟩,⟨Z2240,Z6226,Z2240,Z2240⟩,⟨(R u121 Z2937 121),Z7194,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3372,Z7408,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z4612 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R (R Z5581 u60 60) u124 124),Z1814,Z1814⟩,⟨(R (R Z2451 u79 79) u112 112),Z6642,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3581,Z7586,(R u4 Z352 4)⟩,⟨Z1191,(R Z4986 u79 79),Z1191,Z1191⟩,⟨Z1972,(R (R Z5747 u60 60) u124 124),Z1972,Z1972⟩,⟨Z2693,Z6912,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z581 68),Z3786,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5182,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u121 Z2128 121),Z6014,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2820 53),Z7034,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z758,(R Z4320 u91 91),Z758,Z758⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5394 u60 60) u124 124),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2299,Z6302,Z2299,Z2299⟩,⟨(R u121 Z2977 121),Z7234,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),Z7279,(R u1 Z15 1)⟩,⟨Z879,Z4419,Z879,Z879⟩,⟨Z1640,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1640,Z1640⟩,⟨(R u48 Z2351 48),Z6386,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3427,Z7442,(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),(R (R Z4709 u60 60) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1859 68),Z5638,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6733,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3647,Z7674,(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5033 u60 60) u79 79) u124 124),Z1235,Z1235⟩,⟨Z2013,(R (R Z5804 u60 60) u124 124),Z2013,Z2013⟩,⟨(R u53 Z2735 53),Z6938,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3854,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u94 Z1530 94),Z5250,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2179,Z6106,Z2179,Z2179⟩,⟨Z2882,Z7114,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3257,Z7303,(R u65 Z32 65)⟩,⟨Z940,Z4484,Z940,Z940⟩,⟨Z1729,(R (R (R Z5503 u60 60) u91 91) u124 124),Z1729,Z1729⟩,⟨(R u78 Z2393 78),Z6466,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u78 Z263 78),Z3493,Z7475,(R u78 Z263 78)⟩,⟨Z1137,(R Z4916 u79 79),Z1137,Z1137⟩,⟨(R u117 Z1907 117),Z5668,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2600,Z6789,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z479 78),Z3710,Z7724,(R u78 Z479 78)⟩,⟨(R Z1313 u30 30),(R (R Z5085 u60 60) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u48 Z2041 48),(R (R Z5854 u60 60) u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2754 53),Z6969,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z3963 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u94 Z1548 94),(R (R Z5311 u60 60) u124 124),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2215,Z6182,Z2215,Z2215⟩,⟨(R u57 Z2921 57),Z7180,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3325,Z7383,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4558,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z5548 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2416,Z6582,Z2416,Z2416⟩⟩,⟨⟨Z330,Z3547,Z7557,Z330⟩,⟨Z1172,(R (R Z4953 u79 79) u91 91),Z1172,Z1172⟩,⟨Z1952,(R (R Z5706 u60 60) u124 124),Z1952,Z1952⟩,⟨Z2649,Z6890,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z551 4),Z3741,Z7833,(R u4 Z551 4)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2786 117),Z7006,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z718,Z4204,Z718,Z718⟩,⟨Z1569,(R (R Z5349 u60 60) u124 124),Z1569,Z1569⟩,⟨(R u48 Z2247 48),Z6246,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z2941 121),Z7198,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3378,Z7417,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z4639 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z6660,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3589,Z7601,(R u68 Z366 68)⟩,⟨Z1207,(R Z4991 u79 79),Z1207,Z1207⟩,⟨Z1976,Z5752,Z1976,Z1976⟩,⟨(R Z2713 u124 124),Z6917,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z3792,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1461,Z5189,Z1461,Z1461⟩,⟨Z2147,Z6034,Z2147,Z2147⟩,⟨(R u117 Z2834 117),Z7047,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u48 Z778 48),(R Z4356 u91 91),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1606,(R (R Z5409 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2320,Z6322,Z2320,Z2320⟩,⟨(R u121 Z2981 121),Z7242,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3149 117) 121),Z7284,(R u65 Z20 65)⟩,⟨Z897,Z4432,Z897,Z897⟩,⟨Z1649,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1649,Z1649⟩,⟨(R u48 Z2359 48),Z6406,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3462,Z7456,(R u65 Z212 65)⟩,⟨Z1108,Z4716,Z1108,Z1108⟩,⟨(R u68 Z1864 68),(R (R Z5644 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6749,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3672,Z7683,(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5044 u60 60) u79 79) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z5813,Z2024,Z2024⟩,⟨(R u117 Z2739 117),Z6942,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3873,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u94 (R u78 Z1534 78) 94),Z5264,(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2185,Z6122,Z2185,Z2185⟩,⟨Z2897,Z7143,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3261 u128 128),Z7315,(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R Z4504 u60 60) u124 124),Z956,Z956⟩,⟨Z1740,(R (R Z5518 u60 60) u124 124),Z1740,Z1740⟩,⟨(R u48 Z2402 48),Z6482,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z277,Z3501,Z7480,Z277⟩,⟨Z1154,(R Z4926 u79 79),Z1154,Z1154⟩,⟨(R u117 Z1914 117),Z5676,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2608,Z6821,Z2608,Z2608⟩⟩,⟨⟨Z500,Z3718,Z7780,Z500⟩,⟨(R u94 Z1326 94),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2060,(R (R Z5860 u60 60) u124 124),Z2060,Z2060⟩,⟨(R u53 Z2758 53),Z6978,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z706,(R Z4104 u79 79),Z706,Z706⟩,⟨Z1556,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1556,Z1556⟩,⟨Z2222,Z6198,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z7184,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3339,Z7392,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4580 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R (R Z5556 u60 60) u124 124),Z1782,Z1782⟩,⟨Z2421,Z6606,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z335 4),Z3566,Z7562,(R u4 Z335 4)⟩,⟨Z1177,(R Z4966 u79 79),Z1177,Z1177⟩,⟨Z1962,Z5715,Z1962,Z1962⟩,⟨Z2665,Z6903,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z560 4),Z3761,Z7840,(R u4 Z560 4)⟩,⟨Z1400,(R (R Z5154 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u121 Z2112 121),Z5978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2805,Z7011,Z2805,Z2805⟩⟩,⟨⟨Z722,(R (R Z4244 u60 60) u124 124),Z722,Z722⟩,⟨Z1573,Z5362,Z1573,Z1573⟩,⟨Z2272,Z6266,Z2272,Z2272⟩,⟨(R u121 Z2945 121),Z7216,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3385,Z7421,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z4674,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R (R Z5595 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6673,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3595,Z7624,(R u68 Z373 68)⟩,⟨Z1212,(R Z5001 u79 79),Z1212,Z1212⟩,⟨Z1986,(R (R Z5765 u60 60) u124 124),Z1986,Z1986⟩,⟨(R Z2717 u124 124),Z6923,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,⟨(R Z1472 u30 30),(R (R Z5205 u60 60) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R u117 Z2844 117),Z7070,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R Z4364 u91 91),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1614,(R (R Z5415 u60 60) u124 124),Z1614,Z1614⟩,⟨Z2325,Z6334,Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z7246,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3183 u30 30),Z7294,(R u65 Z24 65)⟩,⟨Z913,(R (R Z4458 u60 60) u124 124),Z913,Z913⟩,⟨(R u65 Z1692 65),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2379,Z6426,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z219 65),Z3467,Z7461,(R u65 Z219 65)⟩,⟨(R u94 Z1116 94),(R (R Z4724 u60 60) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u53 Z1883 53),(R (R Z5650 u60 60) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6764,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z450,Z3682,Z7701,Z450⟩,⟨(R u121 Z1270 121),(R Z5053 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2028,(R (R Z5825 u60 60) u124 124),Z2028,Z2028⟩,⟨(R u117 Z2743 117),Z6952,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3877,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u94 Z1539 94),(R (R Z5282 u60 60) u124 124),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R Z2906 u128 128),Z7161,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3273 64),Z7341,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),Z4540,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z6510,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z301,Z3530,Z7499,Z301⟩,⟨Z1158,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1158,Z1158⟩,⟨Z1935,Z5686,Z1935,Z1935⟩,⟨Z2613,Z6831,Z2613,Z2613⟩⟩,⟨⟨Z515,Z3724,Z7788,Z515⟩,⟨Z1346,Z5114,Z1346,Z1346⟩,⟨(R Z2077 u112 112),(R (R Z5866 u60 60) u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u53 Z2762 53),Z6986,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z710,(R Z4116 u79 79),Z710,Z710⟩,⟨Z1560,Z5336,Z1560,Z1560⟩,⟨Z2236,Z6213,Z2236,Z2236⟩,⟨(R u121 Z2932 121),Z7189,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3353,Z7402,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4600,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,Z5575,Z1790,Z1790⟩,⟨Z2444,Z6622,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z345 4),Z3575,Z7574,(R u4 Z345 4)⟩,⟨Z1181,(R Z4980 u79 79),Z1181,Z1181⟩,⟨Z1966,(R (R Z5729 u60 60) u124 124),Z1966,Z1966⟩,⟨Z2678,Z6908,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z566 4),Z3778,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u60 60),(R (R Z5169 u60 60) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u121 Z2121 121),Z5998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2810 53),Z7023,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z728,(R (R Z4302 u60 60) u124 124),Z728,Z728⟩,⟨Z1588,Z5376,Z1588,Z1588⟩,⟨(R Z2292 u124 124),Z6282,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u57 Z2953 57),Z7223,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3413,Z7430,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R Z4684 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5607,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6690,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z387,Z3618,Z7653,Z387⟩,⟨Z1226,(R Z5011 u79 79),Z1226,Z1226⟩,⟨Z2001,(R (R Z5780 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u53 Z2724 53),Z6927,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z619,Z3826,Z619,Z619⟩,⟨(R u94 Z1476 94),Z5231,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2164,Z6070,Z2164,Z2164⟩,⟨(R u117 Z2848 117),Z7076,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z843 65),Z4390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1625 64),(R Z5422 u91 91),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z7261,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
