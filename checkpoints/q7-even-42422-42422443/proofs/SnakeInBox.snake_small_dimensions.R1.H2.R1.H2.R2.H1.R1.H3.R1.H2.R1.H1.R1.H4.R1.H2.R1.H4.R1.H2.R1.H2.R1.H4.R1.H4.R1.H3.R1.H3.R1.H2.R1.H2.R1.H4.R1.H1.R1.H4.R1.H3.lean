import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s39195 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227913) (lf 6936768495413189017636) (lf 90119)) (node (lf 7010483411371519295630) (lf 1144026464464650316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969645944864) (lf 8412634134196832010298) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 59930430971941) (lf 1022424879901212728) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1646737) (lf 3522875) (lf 1153042463637340222) (lf 1646737)) (node (lf 15637815465) (lf 918821190502809630) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9298194954321929224270) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 140746883760140) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3375485) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 9371981904228622581790) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 1022420479036063758) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 7010609502809062080526) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501148682) (lf 918829990421299246) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124558541550665770) (lf 7896125293534955274286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869851) (lf 1022418281220735008) (lf 6241869851) (lf 6241869851)) (node (lf 13872496543862660726840) (lf 1153042460952985622) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335431) (lf 3178773) (lf 7010609516003201613862) (lf 1335431)) (node (lf 11476967587) (lf 1026938371710943318) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 9298140900131284402234) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1022438074309378108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 9297942726354516951070) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 9372062999808240975958) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 7231916387398939181068) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 86870478651422) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1135006070465789996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 124807186710548) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 846764694902669332) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 918833288956182580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 8486484154289517969454) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 1044959918857977888) (lf 16980353243) (lf 16980353243)) (node (lf 136904835801273) (lf 1153040262198132762) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1613957) (lf 3195173) (lf 8117423173124600873008) (lf 1613957)) (node (lf 1026919682362613892) (lf 1135026961925505114) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023060679) (lf 8412679180088710447180) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1022438074846249028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 8486340030305348829214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 9372081023002843512934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 5682272792713718054926) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893331) (lf 1116979578067157022) (lf 10268893331) (lf 10268893331)) (node (lf 12819308695) (lf 1135020364117164076) (lf 12819308695) (lf 12819308695)) (node (lf 5973401623) (lf 1022420479572934678) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 140750776483860) (lf 16712114405) (lf 16712114405))) (node (node (lf 120958896832652) (lf 1144013270325116980) (lf 120958896832652) (lf 120958896832652)) (node (lf 8523341883) (lf 7600977391653600460852) (lf 8523341883) (lf 8523341883)) (node (lf 1040463) (lf 1044959919126413348) (lf 1040463) (lf 1040463)) (node (lf 14020088513050675347516) (lf 1153018272367902752) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3408175) (lf 1153040264211398712) (lf 598033)) (node (lf 3825541159) (lf 1135033558861054054) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9372062994310682837068) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 1130531063778312272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574581174406) (lf 3506539) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 8412679154799943008286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 1022424876948422668) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906709713) (lf 6936696425724523053070) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893717) (lf 119855693643820) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 1144040757645852716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1108003719927611542) (lf 1022420479841370138) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114800375) (lf 7969714098252183502870) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595983) (lf 1135009369739460666) (lf 2080595983) (lf 2080595983)) (node (lf 17114325151) (lf 8412697181293080428596) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 1022420481317765168) (lf 729169) (lf 729169)) (node (lf 9445881521099734106302) (lf 8560145022098342395936) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 6936804524210208047140) (lf 286731)) (node (lf 855771900802154638) (lf 981897977390645326) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13356277955) (lf 9371864826031473524794) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022438074040942648) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3440961) (lf 1153042464039993412) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 1026907583170314270) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 9372081009808703979598) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 6051252709085342334988) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 810743593928343596) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 1022431474152505358) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974899) (lf 1153029266276384782) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 981880385204600878) (lf 14698143899) (lf 14698143899)) (node (lf 105016045559979) (lf 7896134300734210031662) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 1022421579755667488) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456473) (lf 7010483408616565243930) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597579) (lf 3293461) (lf 6936804530807277813808) (lf 1597579)) (node (lf 29140078338083) (lf 1117010364392734806) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369609413) (lf 9150620990736868098106) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 140752723607612) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 7896017198347805163550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 9298185953719744233562) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 7674674273965792755724) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 810734803405406238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 981886979388424236) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836805) (lf 124807857881108) (lf 14832836805) (lf 14832836805)) (node (lf 1859795) (lf 828752495148040212) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 963869285229969460) (lf 12684845197) (lf 12684845197)) (node (lf 4094074925) (lf 9150611976940543574062) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 1022408385884373028) (lf 16980353243) (lf 16980353243)) (node (lf 9187586568371679461560) (lf 6936714450018637217824) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 319495) (lf 3162407) (lf 1153030368069730352) (lf 319495)) (node (lf 10847144904496058220550) (lf 1035953267547095140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 9371909871923351961676) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 1022431477910601798) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723245044590043142) (lf 3424613) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 7600977379558972555294) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1022395190134030348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 7010438366023221690382) (lf 1958095) (lf 1958095))) (node (node (lf 10671546515) (lf 1144001175226662919) (lf 10671546515) (lf 10671546515)) (node (lf 16577405079) (lf 1035945568885194796) (lf 16577405079) (lf 16577405079)) (node (lf 119311441748167) (lf 1022431474689376278) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 140753058463764) (lf 2072821) (lf 2072821))) (node (node (lf 34636831121435) (lf 927843786745823290) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576082975) (lf 9298077846437966217268) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523571287) (lf 1022418281623388198) (lf 8523571287) (lf 8523571287)) (node (lf 141304224719037) (lf 7674674284960909033504) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 8560145037491505184828) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 8486466157483194499150) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1044959922616074328) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 3391859) (lf 2214731791) (lf 2214731791)) (node (lf 3288719401) (lf 9371909846634584522782) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1022438071088152588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906513073) (lf 8560009904213916385294) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805780631) (lf 125353386082348) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 8043591159733843034158) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1022424877887946778) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 1153012774138593302) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 927853682350473292) (lf 4228112407) (lf 4228112407)) (node (lf 4228358193) (lf 9371927873127721943092) (lf 4228358193) (lf 4228358193)) (node (lf 6241853473) (lf 1022425978875985968) (lf 6241853473) (lf 6241853473)) (node (lf 17249067261) (lf 8560172043696106668064) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 1153024869706203172) (lf 548899)) (node (lf 270361) (lf 1117005966212005966) (lf 270361) (lf 270361)) (node (lf 14161600707) (lf 9371873833230728282170) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1130507972691607612) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5033271307) (lf 3195205) (lf 1153040265822011472) (lf 5033271307)) (node (lf 12550791339) (lf 1144001175226777630) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 9298140915524447191126) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 7010483400919983849484) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1144009971319816236) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 140752723230734) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 1153042460416114702) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 1116988374025961518) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 9371873826633658515502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 1022425977802244128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303956283609) (lf 6789194537325686030362) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7010609521500759752752) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1144031961552699399) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 9372080998813587701818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1130517868430622782) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 9150395795362336374814) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 9371981937213971415130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 1153024868095590412) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243022086067363844) (lf 927828393583034398) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9002857885867424759972) (lf 1144016568389681196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 127558583386132) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 882806686598234132) (lf 2007157) (lf 2007157))) (node (node (lf 14832377997) (lf 1026919677798285319) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1130506871569350692) (lf 16980353229) (lf 16980353229)) (node (lf 1007707) (lf 6494001599448057430048) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1153042462697816112) (lf 1368199)) (node (lf 15503532199) (lf 1117018060974129252) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093574) (lf 9298140910026889052236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016103) (lf 1044959921408114758) (lf 16712016103) (lf 16712016103))) (node (node (lf 113811198713999) (lf 3359079) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 7896134291938117009438) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 1022405085738827788) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 5903651735997144842254) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 98959536521223) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577454247) (lf 1035947767908483116) (lf 16577454247) (lf 16577454247)) (node (lf 135804250415255) (lf 140752723296278) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 7305604289999667413014) (lf 2007221) (lf 2007221))) (node (node (lf 2214846487) (lf 981886982408585274) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 8486430114392524308532) (lf 12819325103) (lf 12819325103)) (node (lf 8523571231) (lf 1022431475763118118) (lf 8523571231) (lf 8523571231)) (node (lf 9445872513900345131228) (lf 7010609512704666730528) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1384583) (lf 3522869) (lf 7969930291925018607676) (lf 1384583)) (node (lf 11342766245) (lf 1144050653854679160) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 8486484171881704013902) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 140752253116508) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 9298140884738121613342) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 124804099375118) (lf 1712209) (lf 1712209)) (node (lf 17248690353) (lf 1153012773601722382) (lf 17248690353) (lf 17248690353))) (node (node (lf 14563942553) (lf 138547391594540) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 7600896323561772761134) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 1022438072027676698) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 1153018271696814102) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 981896878013235276) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 9150620987438333214772) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 1022438073504071728) (lf 1859683) (lf 1859683)) (node (lf 3260675) (lf 8117504229121800667168) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1153042461892509732) (lf 1335429)) (node (lf 88521290481808) (lf 1144027563506122757) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953832472922519257092) (lf 9371909862027747311674) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003056068993060733092) (lf 1022431477239513148) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403029131) (lf 3162439) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 7895990176750040891422) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698504331) (lf 9150621006130030886998) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 1153011673955860492) (lf 1663147) (lf 1663147))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 963869282075574316) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 124805575901204) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 140747554865172) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776331) (lf 1144009971790233646) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 9150548926545760272430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1022435873407041568) (lf 8389369947) (lf 8389369947)) (node (lf 136905641107641) (lf 7010609509406131847194) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 303109) (lf 3162395) (lf 7969840213335401267248) (lf 303109)) (node (lf 810740302977712260) (lf 1035947770123173978) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 113812943986883) (lf 9150512914241415659596) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273498697) (lf 1022425980218163268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758505101) (lf 3391835) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994319) (lf 7600896314765679738910) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1153035863212032012) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 981871589245796382) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098981675520925860) (lf 1135019264605519916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184259268) (lf 1022405086409916438) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389566565) (lf 972880879511109652) (lf 8389566565) (lf 8389566565))) (node (node (lf 120957017735308) (lf 1116991671687872519) (lf 120957017735308) (lf 120957017735308)) (node (lf 138551150198964) (lf 8412553066105004310580) (lf 138551150198964) (lf 138551150198964)) (node (lf 745503) (lf 1022431475628900388) (lf 745503) (lf 745503)) (node (lf 2056411) (lf 6936768493214165762080) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335879) (lf 3440941) (lf 1153024871048380472) (lf 335879)) (node (lf 8486285992611741450374) (lf 1144039658134208519) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 9371972922318135263308) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 1130522267685158992) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198828687) (lf 3342697) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 9150512888952648220702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 1022413881831981068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248936169) (lf 6051252710184853962766) (lf 17248936169) (lf 17248936169))) (node (node (lf 3825410071) (lf 112159112134700) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270054) (lf 1035953265466703916) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 972895731106496662) (lf 1022407285701640218) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 6789122477532624715798) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 1035930177937129530) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 8043744285419708792884) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523472927) (lf 1044959919260631078) (lf 8523472927) (lf 8523472927)) (node (lf 2089087) (lf 8117414157129253093408) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3391803) (lf 1153042463503122492) (lf 1384581)) (node (lf 11879653541) (lf 1144052852877934716) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 8486529207877977800782) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 140754334580840) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 9298185920734395400222) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1022407284896333838) (lf 5436448785) (lf 5436448785)) (node (lf 1153052362329948336) (lf 1153018271159943182) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50031738740763) (lf 810743599364210734) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 9150422825756193669166) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711884953) (lf 1130493677161185312) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 8117423158830949711894) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87421577519247) (lf 1135019264605519877) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825606689) (lf 9372080995515052818484) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 140752723509296) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 1153040262600785952) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 7010555471708161441828) (lf 155655)) (node (lf 720663361889681550) (lf 963883578881130574) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1441184869865881632) (lf 8486421110491804434490) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731139018789) (lf 1022425979412856888) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384601) (lf 3350935) (lf 1153049060707205182) (lf 1384601)) (node (lf 15637881001) (lf 927828389891768350) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9371981930616901648462) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1153003977374351372) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 1482931) (lf 9298275992726942973982) (lf 1482931) (lf 1482931)) (node (lf 14027448465) (lf 1022421578547707918) (lf 14027448465) (lf 14027448465)) (node (lf 958515) (lf 1153024868229808142) (lf 958515) (lf 958515))) (node (node (lf 10671579283) (lf 927837189676056622) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 8043699246124900122670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1130504672277626912) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496542763149099064) (lf 6125039693076896153626) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597575) (lf 3195157) (lf 1153024869840420902) (lf 1597575)) (node (lf 12013838499) (lf 1026938371845161046) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9371927876426256826426) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 1130524465366270012) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 9371729702649489375262) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 9372081014206750490710) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 8117360102938608271372) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 783713205506916382) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1144013269854748716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836819) (lf 138001326243860) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 855771894291628052) (lf 2056419) (lf 2056419))) (node (node (lf 10805797005) (lf 918833289090400308) (lf 10805797005) (lf 10805797005)) (node (lf 33539064504365) (lf 9150566940944269787182) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810651) (lf 1130531060557086752) (lf 1810651) (lf 1810651)) (node (lf 9445854497302812360920) (lf 1153042461221421082) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1153025970023153712) (lf 1105927)) (node (lf 1368103) (lf 1144034161046044762) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 8486466156383682871372) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 1044959921273897028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 9150422816960100646942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 9372081032898448162936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 1134993976442454046) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577454265) (lf 1144027563506122796) (lf 16577454265) (lf 16577454265)) (node (lf 48934106488855) (lf 1130506870629826582) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 140751447654420) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 1144013270459334708) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7896125296833490157620) (lf 4228243487) (lf 4228243487)) (node (lf 647199) (lf 140752723410980) (lf 647199) (lf 647199)) (node (lf 14020088513050675216444) (lf 6936804522011184791584) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 335897) (lf 3457327) (lf 7231979464182001549372) (lf 335897)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9372081008709192351820) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 140752723771472) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 8486466131094915432478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1022425976460066828) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906709681) (lf 7010483402019495477262) (lf 15906709681) (lf 15906709681))) (node (node (lf 3825475609) (lf 119852807585799) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1144050653250650156) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1130506870898262042) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8117288050842128351254) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 1144016568860000314) (lf 4228112411) (lf 4228112411)) (node (lf 140200551768223) (lf 8486484157588052852788) (lf 140200551768223) (lf 140200551768223)) (node (lf 729121) (lf 1130506872374657072) (lf 729121) (lf 729121)) (node (lf 1153061709118619838) (lf 1153025968949411872) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 8560118002699601379364) (lf 548875)) (node (lf 855771350710796430) (lf 981897977524863054) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624713411) (lf 8043708259921224646714) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1044959920468590648) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1138699) (lf 3473729) (lf 1153035867104346182) (lf 1138699)) (node (lf 3959791659) (lf 1035914782559272990) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 8412697199984778100822) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 981880382318559276) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 1130517865209397262) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1153030365788028942) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 1026916381478387758) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 8043708253324154880046) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020867820241098) (lf 1130507970812559392) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905775456441) (lf 7305631313796454940698) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3326229) (lf 7010591507102250238000) (lf 1335443)) (node (lf 29140078370853) (lf 1135024762768031830) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9298194943326812946490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 140754334220348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 8043591150937750011934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59929625468941) (lf 9371972930014716657754) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941733) (lf 8560117989505461846028) (lf 1941733) (lf 1941733))) (node (node (lf 1243006692703223812) (lf 837756401035460638) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 1026922976333217836) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482329) (lf 124808529051668) (lf 16443482329) (lf 16443482329)) (node (lf 1859763) (lf 140748628738068) (lf 1859763) (lf 1859763))) (node (node (lf 14832328845) (lf 981883683739484212) (lf 14832328845) (lf 14832328845)) (node (lf 8389107765) (lf 9371972905825460846638) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1022413883442593828) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 7010501426313609642016) (lf 2056315) (lf 2056315)))) (node (node (node (lf 581639) (lf 3211559) (lf 1153035865627951152) (lf 581639)) (node (lf 10847144907794660253702) (lf 1035953267681312868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 8412697194487219961932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757233557544) (lf 1130517868967493702) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 7896125284738862252062) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 124803965157388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958063) (lf 7305586271203111387150) (lf 1958063) (lf 1958063))) (node (node (lf 118208171532435) (lf 1144001175831429150) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819259543) (lf 1117010363385823276) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1130517865746268182) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 5903651740395191353366) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846491) (lf 927843786880041018) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705583) (lf 9371864822732938641460) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107619359) (lf 1130506871703568422) (lf 6107619359) (lf 6107619359)) (node (lf 141304224653501) (lf 8117396142730743578656) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1106053) (lf 3391797) (lf 1153025970828460092) (lf 1106053)) (node (lf 3825606697) (lf 1135043454465704056) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 9150548944137946316878) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 140752723837016) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 3424627) (lf 3288473615) (lf 3288473615)) (node (lf 3288719377) (lf 8412697169198452523038) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416656526) (lf 1044959917515800588) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17248886993) (lf 1153009475066789902) (lf 17248886993) (lf 17248886993))) (node (node (lf 12416393367) (lf 126452763508780) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9150395804158429397038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 1022425977399590938) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 6936768487716607623190) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112399) (lf 963882479369502796) (lf 4228112399) (lf 4228112399)) (node (lf 4228358177) (lf 9150611980239078457396) (lf 4228358177) (lf 4228358177)) (node (lf 6241787937) (lf 1022431476434206768) (lf 6241787937) (lf 6241787937)) (node (lf 17249067257) (lf 1153029267484344352) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 1153025969217847332) (lf 77978150488493595035746308)) (node (lf 270353) (lf 1117005966346223694) (lf 270353) (lf 270353)) (node (lf 8338874188302428700867) (lf 8043744288718243676218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1022424880169648188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812062219) (lf 3227973) (lf 1153042464845299792) (lf 1812062219)) (node (lf 11745452171) (lf 6641611579735509680158) (lf 11745452171) (lf 11745452171)) (node (lf 14698537163) (lf 9371927891819419615318) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 8117288045344570212364) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 837768490630152236) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 140754333843470) (lf 1794259) (lf 1794259)) (node (lf 2056437) (lf 1153049057485979662) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 1116988373152940039) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 8043744282121173909550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 1130512368859136032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283577) (lf 6936768489915630878746) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1089541) (lf 3277079) (lf 7231970450385677025328) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1144031962157006934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 7896134317226884448332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1022438074443595838) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797121270128132100) (lf 3277145) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349391) (lf 9297969747952281223198) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301387) (lf 9298276025712291807322) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 8117423153333391573004) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 927828393717252126) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 963882476215304236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120960776290500) (lf 17181728788) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389599349) (lf 1044936275599491092) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832607393) (lf 1035926879268028468) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021045) (lf 7527109350565335220276) (lf 139100906021045) (lf 139100906021045)) (node (lf 745559) (lf 1022421580024102948) (lf 745559) (lf 745559)) (node (lf 1007675) (lf 6936723457217891975200) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3326247) (lf 1153049059767681072) (lf 1630343)) (node (lf 11745419427) (lf 1135032459349426276) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 9371927886321861476428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 140752723689542) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 3211625) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 8043708244528061857822) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465167) (lf 1130491476795719692) (lf 5436465167) (lf 5436465167)) (node (lf 17114718415) (lf 7010456380421731205134) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 98965106622508) (lf 1253401) (lf 1253401)) (node (lf 16577454231) (lf 1117012562409111596) (lf 16577454231) (lf 16577454231)) (node (lf 118211661586583) (lf 140754333909014) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1153006177068728342) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121423) (lf 1026922978548154426) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 9150512901047276126260) (lf 12819325087) (lf 12819325087)) (node (lf 8523538511) (lf 1130517866820010022) (lf 8523538511) (lf 8523538511)) (node (lf 9445872513900345131196) (lf 7305757417884556427296) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1646727) (lf 3277113) (lf 1153035866433257532) (lf 1646727)) (node (lf 11879653543) (lf 1144052852273938437) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9150566958536455831630) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 140752723869788) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 9371927861033094037534) (lf 11879702697) (lf 11879702697)) (node (lf 44535523156041) (lf 1022399588314824718) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153052362330144976) (lf 6936768483318561112078) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14564139161) (lf 138547525812268) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 7896044228741662457902) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043081) (lf 140752723329050) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023639) (lf 1153022669743390742) (lf 2023639) (lf 2023639))) (node (node (lf 88521357582479) (lf 1026932874152804428) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094107697) (lf 9371981916323250487348) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 1130524464560963632) (lf 827491) (lf 827491)) (node (lf 3326211) (lf 8560226086891635212320) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 6936768496512700645414) (lf 1597573)) (node (lf 1335331) (lf 1144027563976278094) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8412697184591615311930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1130517868296405052) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 8043564129339985739806) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 9298194958719975735382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023323630321834) (lf 1153012773467504652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 8925839367) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 981883680853491756) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 124805710135316) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 140747823333396) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820747) (lf 1144009971924451374) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 1130522264463933472) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185305) (lf 1153024869035114522) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 565253) (lf 3195163) (lf 8117414165925346115632) (lf 565253)) (node (lf 1026913085091496068) (lf 1117012563281772634) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007083520195) (lf 9298086866831360507980) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 1022431477776384068) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3490139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743823) (lf 7896044219945569435678) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301325) (lf 9372063007504822370404) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 1153040261258608652) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777031044749778950) (lf 1026907585385365534) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308723) (lf 1144026463994478636) (lf 12819308723) (lf 12819308723)) (node (lf 134155184308420) (lf 1130491477466808342) (lf 134155184308420) (lf 134155184308420)) (node (lf 8389566517) (lf 140750105313300) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896832666) (lf 1116991672695062580) (lf 120958896832666) (lf 120958896832666)) (node (lf 1564735) (lf 9150422829054728552500) (lf 1564735) (lf 1564735)) (node (lf 712783) (lf 1130517866685792292) (lf 712783) (lf 712783)) (node (lf 2056379) (lf 7010555469509138186272) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598023) (lf 3457325) (lf 8117423177522647384120) (lf 598023)) (node (lf 1384489) (lf 1144039658738401380) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9298194953222417596492) (lf 5973286983) (lf 5973286983)) (node (lf 16712016101) (lf 1022438075651555408) (lf 16712016101) (lf 16712016101))) (node (node (lf 6420178585566483398790) (lf 3359083) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 9298086841542593069086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 1022418279878557708) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040927441) (lf 6125039686479826386958) (lf 16040927441) (lf 16040927441))) (node (node (lf 5972893719) (lf 113258623778860) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270038) (lf 1117018059967332396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1108004270019068054) (lf 1022408385213284378) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 6936696430122569564182) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870935) (lf 1116994971095728186) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 8486466143189543338036) (lf 140200551866527) (lf 140200551866527)) (node (lf 761945) (lf 140752723427366) (lf 761945) (lf 761945)) (node (lf 8523735103) (lf 8560136014899087638560) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1646725) (lf 3440955) (lf 1153049060572987452) (lf 1646725)) (node (lf 12416524453) (lf 783713199668428830) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 9150611994532729618510) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 6051171644292049518604) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3539321) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 9371972897029367824414) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1022408384407977998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362061512880) (lf 7231952417295469838350) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10404224882845061103626) (lf 810743599498428462) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1116994424494424216) (lf 9297996778346138517550) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 1022408385615937568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164312) (lf 1153029266813255702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031895) (lf 1135019265209892940) (lf 105014032031895) (lf 105014032031895)) (node (lf 11806195463340117327904) (lf 7600977394952135344186) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1859779) (lf 140754334122032) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 1153042461624074272) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 7231916400593078714404) (lf 548871)) (node (lf 855771900802187414) (lf 963883579015348302) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1022431476971077688) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646745) (lf 3375425) (lf 1153035866970128452) (lf 1646745)) (node (lf 8560118009301034123428) (lf 963857187447603230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 9298276019115222040654) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 6493947545257412608012) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9372062969021915398174) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1022424877082640398) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 8117423154432903200782) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 963865986695086126) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 9298077843139431333934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 1022420480244023328) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956299993) (lf 6789122479731647971354) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1204363) (lf 3227925) (lf 1153040263003439142) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 9298185936127558189114) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 1044959920737026108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476885643) (lf 3457357) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 6862999530218191224862) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8486529214475047567450) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1153018271025725452) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 783713205641134110) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 927843783054671916) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352197) (lf 124807723646996) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 972865486348091412) (lf 2056403) (lf 2056403))) (node (node (lf 12684894363) (lf 927840488210939956) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 9298140893534214635566) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 140752723378208) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445854497302812360888) (lf 6493992592248802672672) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 122887) (lf 3260709) (lf 8117450194722365145136) (lf 122887)) (node (lf 10846892702916925472774) (lf 1144034160575987719) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 9150548943038434689100) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757368004648) (lf 140752723673156) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81605370651179753903570950) (lf 3375461) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122137102) (lf 9297996769550045495326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 124805308178464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 6493929531958414721038) (lf 1958119) (lf 1958119))) (node (node (lf 10671562903) (lf 1134993976576671774) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 981902372551442476) (lf 12416508055) (lf 12416508055)) (node (lf 5839052823) (lf 1022424877619511318) (lf 5839052823) (lf 5839052823)) (node (lf 16712114357) (lf 140751984590868) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 918836587491065914) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 8412634130898297126964) (lf 8523341871) (lf 8523341871)) (node (lf 1040415) (lf 140754334023716) (lf 1040415) (lf 1040415)) (node (lf 14020088513050138345532) (lf 7010591498306157215776) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 598041) (lf 3244337) (lf 7674701321951836094524) (lf 598041)) (node (lf 3288670245) (lf 1144040758115811430) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 8043744299713359953998) (lf 5973352521) (lf 5973352521)) (node (lf 16712016041) (lf 140754334384208) (lf 16712016041) (lf 16712016041))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9150548917749667250206) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 1022431474018287628) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248919761) (lf 7305631307199385174030) (lf 17248919761) (lf 17248919761))) (node (node (lf 5972959257) (lf 119855827861548) (lf 5972959257) (lf 5972959257)) (node (lf 8120639541) (lf 1144052852273938476) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 1022421579353014298) (lf 8120901719) (lf 8120901719)) (node (lf 16712130775) (lf 8560009908611962896406) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696838159) (lf 1144016568389681159) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019321196232862) (lf 9150566944242804670516) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 663585) (lf 1022421580829409328) (lf 663585) (lf 663585)) (node (lf 1148555360443678910) (lf 7305793446681575456800) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 7010609514903689986084) (lf 286739)) (node (lf 1318945) (lf 1026933973798649934) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8486430117691059191866) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 140752723574840) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1006739467) (lf 3522881) (lf 1153040265150922822) (lf 1006739467)) (node (lf 3959808043) (lf 1116979577059901470) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 8486484176279750525014) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 6789122472035066576908) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 1026916379263352876) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 1022438071222370318) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 1153035863346249742) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1035923580733145134) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276715) (lf 8486430111093989425198) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020867820241050) (lf 1022424878290599968) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905775325369) (lf 8560009910810986151962) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597587) (lf 3162391) (lf 8117396151526836600880) (lf 1597587)) (node (lf 55528894308389) (lf 1135024762902249558) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9371981919621785370682) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1022424880303865918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652990688889487364) (lf 3211601) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238057828838834188) (lf 8412526032412612132894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 9150621008329054142554) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2072813) (lf 1153022669072302092) (lf 2072813) (lf 2072813))) (node (node (lf 10182836929063844724740) (lf 837756401169678366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 1116994970222805036) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449541) (lf 138002668584980) (lf 16443449541) (lf 16443449541)) (node (lf 1728691) (lf 846773490995822612) (lf 1728691) (lf 1728691))) (node (node (lf 14832607387) (lf 981883683873701940) (lf 14832607387) (lf 14832607387)) (node (lf 8389107757) (lf 9371981913024715604014) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 1022418281489170468) (lf 1810637) (lf 1810637)) (node (lf 1024123) (lf 8117306070738196004896) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1171591) (lf 3227943) (lf 1153040263674527792) (lf 1171591)) (node (lf 11342766243) (lf 1117018060839911524) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 8486484170782192386124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 1022435875957178438) (lf 15638257893) (lf 15638257893))) (node (node (lf 96217938927759) (lf 3506533) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 9150503881753393463326) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 1022399588180606988) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 8117243010447808053262) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 95666437472300) (lf 14429642899) (lf 14429642899)) (node (lf 12013854871) (lf 1144031961552699436) (lf 12013854871) (lf 12013854871)) (node (lf 135804250415303) (lf 1022435872735952918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 6936669408524805292054) (lf 2007269) (lf 2007269))) (node (node (lf 18144022421519) (lf 963872583899070522) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705567) (lf 8043708256622689763380) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523571279) (lf 1022424878693253158) (lf 8523571279) (lf 8523571279)) (node (lf 141304224522429) (lf 8560118000500578123808) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1187975) (lf 3424565) (lf 1153029269363392572) (lf 1187975)) (node (lf 7046832169) (lf 1144050653720461432) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 9298122896727891165262) (lf 14027399367) (lf 14027399367)) (node (lf 1007725) (lf 140754334449752) (lf 1007725) (lf 1007725))) (node (node (lf 5435957263) (lf 3539315) (lf 5435957263) (lf 5435957263)) (node (lf 3288703017) (lf 8486484145493424947230) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416623758) (lf 140752723214348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17248886961) (lf 6789140487533087719438) (lf 17248886961) (lf 17248886961))) (node (node (lf 14563877015) (lf 126452897726508) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 1022431474957811738) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 7010555464011580047382) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615255) (lf 963882479503720524) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 9298185932829023305780) (lf 4228325425) (lf 4228325425)) (node (lf 5973352481) (lf 1130517867491098672) (lf 5973352481) (lf 5973352481)) (node (lf 17249050873) (lf 8560181050895361425440) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1153029267752779812) (lf 1138821)) (node (lf 10805829785) (lf 1135020364721520718) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 8486466146488078221370) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1022425979681292348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5033287691) (lf 3260741) (lf 1153042465382170712) (lf 5033287691)) (node (lf 12550758563) (lf 6862972508620426952734) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 9150611998930776129622) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 1153009474932572172) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 918833285130780716) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 124805307432980) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 720658405899026452) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 1135002772535476270) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 8412679163596036030510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1022431475360464928) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1153018271965249562) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 106501) (lf 3293463) (lf 7305757426680649449520) (lf 106501)) (node (lf 125906229436579) (lf 1026940570734198874) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 8043708269816829296716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 140752723623998) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 3342681) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 9371756724247253647390) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 9372063002007264231514) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1153025967607234572) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256524826167014998022) (lf 963857190736281630) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 981896874993221676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134155184308434) (lf 17181925396) (lf 134155184308434) (lf 134155184308434)) (node (lf 8121131109) (lf 140749836845076) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607373) (lf 1035926879402246196) (lf 14832607373) (lf 14832607373)) (node (lf 16980091067) (lf 7600896326860307644468) (lf 16980091067) (lf 16980091067)) (node (lf 745551) (lf 1022424878559035428) (lf 745551) (lf 745551)) (node (lf 2072827) (lf 1153012774809681952) (lf 2072827) (lf 2072827)))) (node (node (node (lf 139271) (lf 3375405) (lf 7010609525898806263864) (lf 139271)) (node (lf 15503515811) (lf 1144039658134208517) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 140754334302278) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124955787) (lf 3228009) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 8412643126002923978782) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302214671) (lf 1022407284762116108) (lf 5302214671) (lf 5302214671)) (node (lf 17114718383) (lf 7305604285601620901902) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 102263507337260) (lf 1677910037) (lf 1677910037)) (node (lf 16577257623) (lf 1135026961187029036) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 1022405086678351898) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 6125039690877872898070) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846479) (lf 1026922978682372154) (lf 2214846479) (lf 2214846479)) (node (lf 17114325179) (lf 9298086853637220974644) (lf 17114325179) (lf 17114325179)) (node (lf 5839118367) (lf 1022435873809694758) (lf 5839118367) (lf 5839118367)) (node (lf 9445872513900345000124) (lf 7674692299359418548256) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1187973) (lf 3309881) (lf 8117540273311982485564) (lf 1187973)) (node (lf 12416524455) (lf 1144052852743716988) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 9298140911126400680014) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 140754334482524) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 8486529181489698734110) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1022401787338113038) (lf 5436465229) (lf 5436465229)) (node (lf 1153052362330144944) (lf 7010555459613533536270) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 972878685320454294) (lf 139646903238700) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622809) (lf 8043618181331607306286) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 140754333941786) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7010609507207108591638) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282391) (lf 1035940073407561804) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094107681) (lf 9298276004821570879540) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 1044959919931719728) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 1153035864554209312) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 1153018272770555942) (lf 1138823)) (node (lf 2617548835) (lf 1144027564110495822) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 8486484160886587736122) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1022435875286089788) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3227975) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 8486285987109820284958) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 9371981935014948159574) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6936768482219049484300) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 86870344433694) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 1026919677798285356) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 124806381305876) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 792721498568917012) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 837768495663366196) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 9371909855430677545006) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1022438072430329888) (lf 8389369933) (lf 8389369933)) (node (lf 141303956185273) (lf 1153025968546758682) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1155205) (lf 3244315) (lf 8560136023695180660784) (lf 1155205)) (node (lf 8412526037914533249156) (lf 1117012563415990362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 9371873843126332932172) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 1130517868833275972) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 8043618172535514284062) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 9372081021903331885156) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 1153042460281896972) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044682629126) (lf 1035914784640122910) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606359) (lf 1026933971449659436) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 1022407285433204758) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 990896377800671252) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282853200012) (lf 1135006071070359604) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 1040471) (lf 1022435873675477028) (lf 1040471) (lf 1040471)) (node (lf 2072701) (lf 7969786161343779700768) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3522861) (lf 1153025970560024632) (lf 204817)) (node (lf 2751782949) (lf 1117019160351539302) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9371981929517390020684) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1130524466708447312) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600770206283894702214) (lf 3391851) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 9371873817837565493278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 1022420478901846028) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248936145) (lf 6493974567954688507918) (lf 17248936145) (lf 17248936145))) (node (node (lf 2214797333) (lf 117656670355500) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 1135032458745249836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 1022413882771505178) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 7010483406417541988374) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 1116994971229945914) (lf 2080595991) (lf 2080595991)) (node (lf 12819226783) (lf 9150548929844295155764) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 140754334040102) (lf 761937) (lf 761937)) (node (lf 14093884496544902529086) (lf 1153024869437767712) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3473723) (lf 1153029269497610302) (lf 1253521)) (node (lf 15637749925) (lf 810734797835304990) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 9371972923417646891086) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1152999579327774732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 3557187603) (lf 9150620975343705309214) (lf 3557187603) (lf 3557187603)) (node (lf 14027448525) (lf 1022413881966198798) (lf 14027448525) (lf 14027448525)) (node (lf 1153051262549885104) (lf 8560117990604973473806) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10404368998033136959498) (lf 837765197128482862) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1531963) (lf 9371783754641110941742) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014032031887) (lf 1135019264605519879) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 7896125300132025040954) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 1022420481854636088) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 1153049058693939232) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 1153018272636338212) (lf 155659)) (node (lf 855771900802187406) (lf 981897974504865797) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4765294659) (lf 9298077849736501100602) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1130517868027969592) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646761) (lf 3408193) (lf 1153040265016705092) (lf 1646761)) (node (lf 1400875) (lf 981871586225520670) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9372062995410194464846) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1153006176397639692) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 9372080983420424912926) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 1022425976594284558) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 1153025967741452302) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 963865986829303854) (lf 12550660251) (lf 12550660251)) (node (lf 94905178115550791936065562) (lf 9371864819434403758126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510733373595) (lf 1130506871300915232) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956299961) (lf 6936696432321592819738) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1335435) (lf 3277077) (lf 1153042462026727462) (lf 1335435)) (node (lf 1351717) (lf 1117010363385823239) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 9371972912422530613306) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1130531062436134972) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 3490125) (lf 13624369291) (lf 13624369291)) (node (lf 90671650296583557193433100) (lf 7600869293167915466782) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140365) (lf 9150612001129799385178) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 7231952416195958210572) (lf 8389500973) (lf 8389500973))) (node (node (lf 945853788618670227) (lf 810734803271188510) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101716973740197) (lf 963872580610506796) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787653) (lf 138001863180308) (lf 14832787653) (lf 14832787653)) (node (lf 2056371) (lf 140748226035732) (lf 2056371) (lf 2056371))) (node (node (lf 14832378011) (lf 927840488345157684) (lf 14832378011) (lf 14832378011)) (node (lf 68723570860077) (lf 9371927869829187059758) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 140754333990944) (lf 14832853197) (lf 14832853197)) (node (lf 9445854497302812229816) (lf 6789140497428692369440) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 188423) (lf 3309861) (lf 1153029268558086192) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1144034161180262490) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 9298122895628379537484) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 140754334285892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370723237347941498886) (lf 3391845) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 9371783745845017919518) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 127558583541864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 6936651389728249266190) (lf 2089199) (lf 2089199))) (node (node (lf 14429659287) (lf 1144001175697211422) (lf 14429659287) (lf 14429659287)) (node (lf 16577405095) (lf 1026938369496236076) (lf 16577405095) (lf 16577405095)) (node (lf 103367511405016791359471638) (lf 1022425977131155478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 140752253059092) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 918836587625283642) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 9150503893848021368884) (lf 8523341855) (lf 8523341855)) (node (lf 6107619407) (lf 1022413883576811558) (lf 6107619407) (lf 6107619407)) (node (lf 114852565098911132447113276) (lf 7231952427191074488352) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598057) (lf 3309873) (lf 7969849227131725791292) (lf 598057)) (node (lf 3825541157) (lf 1144040757645852679) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 8412679181188222074958) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 1022438076188426328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140973581) (lf 3359091) (lf 1140973581) (lf 1140973581)) (node (lf 3288719405) (lf 9298122870339612098590) (lf 3288719405) (lf 3288719405)) (node (lf 936862535504150670) (lf 1130517865075179532) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248919729) (lf 8117288046444081840142) (lf 17248919729) (lf 17248919729))) (node (node (lf 5973155865) (lf 125353251864620) (lf 5973155865) (lf 5973155865)) (node (lf 8120639529) (lf 6862999539014284247086) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1130507970409906202) (lf 8120901705) (lf 8120901705)) (node (lf 2040055) (lf 1153009475603660822) (lf 2040055) (lf 2040055))) (node (node (lf 2080563215) (lf 1144016568994218042) (lf 2080563215) (lf 2080563215)) (node (lf 4228358201) (lf 9298140896832749518900) (lf 4228358201) (lf 4228358201)) (node (lf 6241853521) (lf 1022424879364341808) (lf 6241853521) (lf 6241853521)) (node (lf 141304359002361) (lf 7674728328156437577760) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 7674692301558441803812) (lf 548883)) (node (lf 270367) (lf 1035941173053407310) (lf 270367) (lf 270367)) (node (lf 13624729795) (lf 9150512904345811009594) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 140754334187576) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1812045835) (lf 3547567) (lf 8117540284307098763344) (lf 1812045835)) (node (lf 11745452195) (lf 1134993975837818910) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 9150566962934502342742) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466515) (lf 1135002771930857516) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 1044959917650018318) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 1153040261392826382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 1035923580867362862) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 9150512897748741242926) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820175514) (lf 1130511269347491872) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141303956283625) (lf 1153009475872096282) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597603) (lf 3211543) (lf 1153022671488221232) (lf 1597603)) (node (lf 55528894341157) (lf 1144031962022789206) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 9372062984415078187066) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1022431477373730878) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307602444) (lf 8486313008707584557086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 9298194960918998990938) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941709) (lf 7010609501709550452748) (lf 1941709) (lf 1941709))) (node (node (lf 1243022085866012676) (lf 918821194328277022) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 846777897163571364) (lf 1135009369000722476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16443482309) (lf 124809334456340) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056518695862450) (lf 140749299908628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894349) (lf 1026919680013271092) (lf 12684894349) (lf 12684894349)) (node (lf 68723570810925) (lf 9372062977818008420398) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072797) (lf 1022420480512458788) (lf 2072797) (lf 2072797)) (node (lf 1040507) (lf 1153011675298037792) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3260711) (lf 8560280138883256778800) (lf 1237127)) (node (lf 11745435815) (lf 1117018059967332359) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9150566957436944203852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 1022438074980466758) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113810124972175) (lf 3539301) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 9298077834343338311710) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465223) (lf 1022401787203895308) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 1153003977508569102) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429708439) (lf 98964972404780) (lf 14429708439) (lf 14429708439)) (node (lf 12819161239) (lf 1026940568519524396) (lf 12819161239) (lf 12819161239)) (node (lf 119311441649815) (lf 1022438071759241238) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 7010456384819777716246) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121431) (lf 981886982274367546) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 8412643138097551884340) (lf 69823216607263) (lf 69823216607263)) (node (lf 6107553823) (lf 1022425978204897318) (lf 6107553823) (lf 6107553823)) (node (lf 139104664395965) (lf 1153022670414479392) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1253511) (lf 3473717) (lf 1153030368875036732) (lf 1253511)) (node (lf 7046897705) (lf 1144050653250650119) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 9371909873022863589454) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 1044959922884509788) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 1071970524325265550) (lf 140754333827084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15638077617) (lf 1153011674090078222) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416458905) (lf 136348368306220) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 7527109347266800336942) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 1130517866014703642) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 8117360108436166410262) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615247) (lf 981896877879017548) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 9371972909123995729972) (lf 4228325409) (lf 4228325409)) (node (lf 1585317652275527712) (lf 1022435874480783408) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 141304291885304) (lf 7969930276531855818784) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1153040262869221412) (lf 1204357)) (node (lf 10805829777) (lf 1135020364855738446) (lf 10805829777) (lf 10805829777)) (node (lf 55530505183301) (lf 9150548933142830039098) (lf 55530505183301) (lf 55530505183301)) (node (lf 8707908163813707907236) (lf 1130512370738184252) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3342661) (lf 1153049062720471132) (lf 9597722763)) (node (lf 12550758539) (lf 7600842271570151194654) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 7010501415318493364236) (lf 2056363) (lf 2056363))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 927840484519739436) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 137999446966292) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 972859988789870612) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 1135002772669693998) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224218816401005428890) (lf 8486466139891008454702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 1130517866417356832) (lf 6241869901) (lf 6241869901)) (node (lf 136905641238713) (lf 1153022670011826202) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 172037) (lf 3326231) (lf 7674692308155511570480) (lf 172037)) (node (lf 125906229469349) (lf 1026940570868416602) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 8486430127586663841868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 140754334236734) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758472331) (lf 3359067) (lf 13758472331) (lf 13758472331)) (node (lf 26941189316623) (lf 7527109338470707314718) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 9372081016405773746266) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 981871589111578654) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574692) (lf 1026932871938015276) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134154915823812) (lf 1022401787874983958) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121131061) (lf 855787287454646292) (lf 8121131061) (lf 8121131061))) (node (node (lf 103364831690892) (lf 1116991672560844852) (lf 103364831690892) (lf 103364831690892)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 1040475) (lf 1022425978070679588) (lf 1040475) (lf 1040475)) (node (lf 2089211) (lf 6789194540624220913696) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204807) (lf 3391789) (lf 7674692312553558081592) (lf 204807)) (node (lf 15503581351) (lf 1144039658604183652) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 9298185946023162839116) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 1022435876628267088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 3309929) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 8486430102297896402974) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 1022408384273760268) (lf 5302181903) (lf 5302181903)) (node (lf 16040714415) (lf 1153006176531857422) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 102263641554988) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 1144034160575987756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1108004270019068102) (lf 1130491477735243802) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 1035930177802911802) (lf 4228128799) (lf 4228128799)) (node (lf 105015911243935) (lf 9371873829932193398836) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523538463) (lf 1022438072832983078) (lf 8523538463) (lf 8523538463)) (node (lf 9335178535360133824700) (lf 7969840204539308245024) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253509) (lf 3359035) (lf 1153040264479834172) (lf 1253509)) (node (lf 15637749927) (lf 1144052852273938439) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 9371927887421373104206) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 140753059471464) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 97318457376912) (lf 9150611968144450551838) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436448841) (lf 1022405085873045518) (lf 5436448841) (lf 5436448841)) (node (lf 1071986469257216176) (lf 8117360104038119899150) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1269787) (lf 139647037456428) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 8486340039101441851438) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885001) (lf 1022407286104293408) (lf 16711885001) (lf 16711885001)) (node (lf 66528440295481) (lf 1153024868766679062) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014166282383) (lf 1117004866700378188) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094042145) (lf 9372062981116543303732) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 140749300326448) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8117540257918819696672) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1153022670817132582) (lf 1204359)) (node (lf 11208532131) (lf 981902375571374166) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 9150566947541339553850) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 1130522266342981692) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3260743) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 9150368773764572102686) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9298276023513268551766) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 7010555458514021908492) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 86864371630087) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1116991671687872556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 124806918242324) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 828750296124751892) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 837768495797583924) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124077) (lf 8412697177994545545262) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 1130524463487221792) (lf 14832853197) (lf 14832853197)) (node (lf 141303956054201) (lf 1153035864151556122) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1351813) (lf 3277083) (lf 1153024870511509552) (lf 1351813)) (node (lf 1026919682161262724) (lf 1135026961791287386) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007486189767) (lf 8043744298613848326220) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 1022435875822960708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 8412553054010376405022) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 9372063008604333998182) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 140747017977870) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421443301523) (lf 1035914784774340638) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819308711) (lf 1117005965339246636) (lf 12819308711) (lf 12819308711)) (node (lf 5973401671) (lf 1022413882503069718) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 140750642249748) (lf 16980582645) (lf 16980582645))) (node (node (lf 120958896783500) (lf 1135006071204577332) (lf 120958896783500) (lf 120958896783500)) (node (lf 4228341791) (lf 9371783757939645825076) (lf 4228341791) (lf 4228341791)) (node (lf 712735) (lf 1022438072698765348) (lf 712735) (lf 712735)) (node (lf 14020088513050675347548) (lf 8117360113933724549152) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 335889) (lf 3359023) (lf 8560172056890246201400) (lf 335889)) (node (lf 3288670247) (lf 1117019160485757030) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9298276018015710412876) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 1044959922079203408) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 8043744273325080887326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1022421578413490188) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040730801) (lf 6789122473134578204686) (lf 16040730801) (lf 16040730801))) (node (node (lf 3825410069) (lf 119852807585797) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 1144039658134208556) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1108004270018969750) (lf 1022418280818081818) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798679) (lf 7305631311597431685142) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696870927) (lf 1135009369605242938) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 761889) (lf 1022418282294476848) (lf 761889) (lf 761889)) (node (lf 1153061709118619886) (lf 8117423164328507850784) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1384593) (lf 3506491) (lf 8117459209618201296958) (lf 1384593)) (node (lf 12416589993) (lf 837756396002181150) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 9150621001731984375886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958125) (lf 738667307118788620) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 9298194927933650157598) (lf 3959840803) (lf 3959840803)) (node (lf 114912858316945) (lf 1022418280012775438) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 1153022669206519822) (lf 974965) (lf 974965))) (node (node (lf 10404369013426501148690) (lf 837765197262700590) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638710399003) (lf 7600977388355065577518) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869907) (lf 1130500274231050272) (lf 6241869907) (lf 6241869907)) (node (lf 13872496543863466033208) (lf 1153040261929697302) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014031999119) (lf 1135019265344110668) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010400) (lf 8043699252721969889338) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1876069) (lf 1022421581366280248) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ac5e948a58d3a1a1433f88a517ee1ebc0cf8bbb22f62f9437286af0d5a1aac5e38b1f17ea2fac24283a70516166c2e685f3201e2f4c484890111ca244446f88770cfa1b045b591ad22e22ac28d6c3cd215d46ae224862ca353243c43b87dd8f5e1f743848380a2f7144c34286830b46162a452c8a50fd22fd2452c19f177622945f283a10f661a7434286830cfe426c1dd83df16d60a348d48877122224043e2859522f546a63d986850d060e140bb91a58a26164a87cd0ef120143ae341867f07c2426a33dc7b3077e05e48d383830cf643e2452c8a52345403e3d9869d0f8a0e9c58f48a5a3521fa45fa819f17761ecc34e86870cfe0e8437286e70d561f1458f83b91212240414588e51222229442d8877234e2ac48d582e716d60f8c16f82db01b20ce45e991a521d60a7c80751aba07640dc15584a5206614a42f09038a35316642cb8bf50d6a2f1a8d3c3bf215d469627a91a38d5e2f1a8d0c0ff01b9467e34887290b21467637b82e50801466e2108030a33309fc1bd51978d6e1ae48cac2e304ae2fc28c9c4fd09d146461d682e70801463e24484c0a31b11dc044518b891a144c2cf8590a3131eec850839721460c441899140a30f13f4260483991fa20e2888d11100d142863dd8699052a0a5c8504875917a21d28c2c6270ccd1fee3fd8854a3071abc379518191be19f28bfc6c70fbd45f636582daa2f7144c2c551798ed61f7a89fc7bb0e5a0c44189913f0b2545de3dd858d0e5a0e623fac7f5120545d61859128a2e70a4434d517181b213aa8b7c18722b145b612b862e916f244445b516b97ba45a6224909ca2cf1d242d787d4a2cb0ed43dd87490b5e1ab43eb51638f5a1a9c1d682e70f8a1004460c903120a221a3fbc7f711814586288855aa2bf061c89dc3d30f7644ea8aec7490a6944863dd830b2241456e2d884c6a2b31eec18583d30725446628a8517006126ee3dd83db0fc9067e0cf8297052a1a643dd89bb136e44645f28193213d446688c85b717ed455606782f6a23b0a0417b5119833e1a3c874c7bb07aa426a0cfc7bb22322fdc8aa8bdd22b243a45f2819f09260c445e985d515620f6c88e50e9a1d245545ee911917ee1eec8ad5159a1d245545ee911917ee1eec8ac8be522b7172c55883db0fca1c8488b51598f764574874911917ee1eec38f9158a1d345545ee911917ee1eec34686d317a6171c2ea8be5156206741ed90e9073145563dd915517ca14648ad868d22bb064c2c9515ba2322fdc3b587bb22b145568aa8ab122322fdc3b587bb0b9e2f4c369915987aa1f928aac30b22322fdc3dd83db222d44ce3b9814f06c1446689987bb06160e6488c8ab10ba2064c5f251198f7644cc88c455f8ee60d822acc55f0e3e1562899d1552265455e24a8491006145560c385c51561454e3d787bf22a3449c8a7c7af0eb61ae43ee51338f7644cc85dc5d90ba2175c5e98be521762f728a6c5f90d9e11243b78632833f124c5e9849709321a643dd89bb136e067c0188313073217042e18bf707b62ac28a5c3d90fc145261ef87e0a28f17e42fe8258a28b1fec46d867ca28719f4480891111b522ee3fb88ba9173241445c5141893244fa0cfc0a7033e44fe24b8030a27b123c2458030a2770c2c1cc51398bf617f401851358d6a1acc5fa913517d544de47288a4a26b1ce43e0513387a62ac2898c5110ab944be3d787dca25b0c2c3dd83d30522445a895c5f70e8e1ac430a51298ee6053c1ad5127a226243a892c72d0ac1448e47288dea2430f4c1c8511f8a321dcc0a78560a23b06741cc511b82e60dea88cc30b222f061c1cc5115916e444e488890090c72394431511191c6200a887c409089912d6020809d096a02ea19cc03f04e2087c11e432f865e1c6419c41818a3216320bfc181000e05fa886c3050721442e3b98150a13b1dc484e51098e9e0cca7f9c21f04753fb63a883329fd317dc2fd842a9fcf3f9c7f4845f1fe53f967f28fed08ae3fa27f2c45d08c63f927f3c46708c63f9a883c46b08da1302882c05104ea0222881c48d0d3544060298471011143fe2fc87b70ed21cba87ec1af066d210647f8840a1f705bc10c489991fa226287cc70d0b0543de23d80888cd719ac3e389010ff621dc47383810cf21c3a335c66b0ce21c3c1c090f591d623dc43d48e1914e19f43fb88e0a1e71b5c27750f18a321ee485d8593092e1132877c91110ed43b60a7820aa1d713d424184aea1d31cb42c9509fa13e164a873d0631d5e129483250bf8be61cf435190bea1cb053c2ad50e3860a0cda870c5f70c25437e41888ef103143763b9872ea1b7089c17282a8a1b3144c86bc7b9091a164286ac189217522361e090c28ff31fe444650d388ea1e8a868c7c50ce20e02867c7b90a32124c2c550cd8f7242ea865c5f70852186a864c73b0d4e0ebc3e050c78f760c2c1c850bd87061c0c85e50c5922621e64828878a1870bec1c050c18b5e1f4285fc22f0c1142f61c286710f8142ee24990b98a32164a85bc7af0d820a243ee88dd8cfa244c48288dca16b1ccc35287c0a16715943ac90b18e6e0d943bf50af8f6205e41c250ad85ce1b041e283fd0fba42ae44290a99222243a853c6a7075a1f12852c7490fad428e2c8872d072d42862c8909f8a3e1484018509d8bf21b4412b8632881f103c229509b8eda1f9284cc5a10b15) (ReplayFast.packedGroup 6 0x3a40738e889f4f1b143174dc5807e01047d38fcd0c063f1a1fdc7ab1b8a29d43b086c70f4a1bd43f082e507c2250c10783bb06c60f541ef837113be26544de87b3051a0bec1ce83fb0702474e8778884a1ab0a241604dc58f56371486a8a14a373144c2d18538a1ab17142db85bd128628fc86a8a2a9b8b13346e286cb0de627d603a807b13ea14226e2c07500f225c46e28a610d8a0bdc37a4dc5932a1d6c3b38dc50f4a0ea41b889bc9b8b1ebc3b387a506c642b24f7c5f713dd2836185835893eb13f42e08a1493df1d0432d861292af01d403c82f68f5728343d589571b8a00f40208695098a46e44fd49578f5600f40208a0d0ca2255c34a869f0e72474c262803d00821edc4f791b9140127be01e80410f721eec8dc89f5138a27bc1e0859922a5474e3d58dc5141947464ad89618b9a25826e2c6ef1b89473e2b785569b8b1ee43db8dc512ea16dc4b04dc5807a00fc6e251cd91ca232a6e2cdfb1b8a0a7c67751cb8b6e27ba8dcce651c8e12946774e558f6e1eec16683e4984b0f2c718480191de200403447ab8e261c6c8dc8a0d0cca1a2c3d586f9184a395470b51b380d246cc11851c98e721a7c2f983350666089c1cd86070f82471e46488f7120d47160b58088a37f0b2412c51bd86ea022272acddd18961e9a416c8fd1059312e0b78c4a984b1a2c34a804d00a613a48de87a1184a39548df48e9920a23a43874e559cca39542688d12a37f1c9402780530e3615745028e6d0a863952612c04f1aa51eae4ab8c25141a18d48dc91bf0e261ce434f85f30f561c9429b8535082a165430288c911ee241c3df4803900601a2411c8ff1045470e03480ad2383202c3ff51bf8dde1e848e0810b1c1f383c8df8dfaa3831e8437786651c1e37ec8de808902e246fe1fc8da6a37b0144027871b0e4e0d728ddc113026d46563db9195234716cc2da85b718dd46563dc87b71c4f31b46d8cc930b7631da636c5bd0b823192612ca0d0cca46e4393871b0d1636c437c8e27184a1c6c38987a718da140c2bc808898db1c6c38987a70ade31b273cc44f09dd389e3458db10df2283433291b90d2e389c1dd919506ea022408082df0f6e1eec73c8c31078a2dea73cc3c11cf146561dd87270e3638de027805106c1389e5068665237238dc1ba8e269c6f1a2c6d886f90a0628343d08e3706821c9438d855b18d9389e3d087b90f6e1c9438d80892202013c5208a790aba172451648eb91ee23ac387486b920a21aa40ac8fd102931b63dc87b718da32dc64485c7194531b67138c6d1921389e2e485d318e936c650689571c4e199438d87130f4e0dc42ff87bb077209048ca8b2f177a08bc1d48db0a32b1eec1dc91a316420e747154e79877a2ec2456c8ad101723fc4054e27941a1e84377866523721c9c38d8c251bba385e8dd8da69bbb05c4625c10901113096027805106b928364ab91b90e461c6c34587130dea1bcc3d28c4b04fe04346128ddd01124414029862f141a298a612cc251bbb00fc0208e791b8a180c7234dcb874e0e944a74c25821a1c4c38d87a504fe0b946258089220a1a2c391871b0c5e014c39c869f0e261e941b187b70f561eec50689d914d20e841e083fd11821f02506ce791bba187c72a4957a3721c8c38d868b0e2628348ca8c250cb61bd437986130f4a09fc0868041011244146e587bb1c560eb41d089569b971a2c391871b0c5e014c3dd8a6313c2372c1cf89729b97389c6e5861f1c2d46e638d868b0e26198c37991b188f21e8a8d6c10b0111309650687bb184a38ac1d683a11655309650687bb184a2d748d1c39f1c554656506871b0f761c4c6258e2b232a1e9c707817107ea369a8cac65b06f24654612839d17d946561bc865b17730eac1d08bb898971c6c38987a302e61e92506c71b0e2646b43d391b9141a05c46d34a0da3721c4c38d91ad0f4a198c33291952346369c5068c4b036639d2506c6950d161be473291b102120224880804d1caa13a468984d1141946e6389871b235a1e9470791b92377179473251b98dde0fe46fd51b78b6e322a625c7b90b3228d4283859d189528de2bc87a6946b28dc51a8088a36b17242e68c66a36721043ff4803900604ac4718826a363399434a8041007a13147238cef094a27ca421c8ef108546be52b8a5b011146563dd9195077146b63dd8371077146960808088a3471edc65e87b90b6e32a28cbc173011131b62e68c6ca32b1c8c38d87450cb61e941958614a2f70a2c1d38384a2d71b2c16f514b8f6a16bc852513586c20d6408e816b02a114ee13282308a6714cc38b853aa24710442048530a1d71edc36a914aa1831edc3b486cd0fc142ee3da8749218142660848218915f23dc45748a5914a067c5dd48a5914a1ab45fa500f8a2642625f8c17304fe04340444bc7911e2202452cb1f114a244448083a70f661a7480791350b3a2f1a46dc67d224621f2452c28b074e1ecc3418877114a2fdc46d8ab1079a0e140bb90ba91b7236c5f281890d0a1a0c8d248a5914a1a0c33f876d0fbd2fae17382c291b721dc14583a7114a1a0c33f88db156242bc8d683bb17ee1db43f048db91b643ac5fb48db85161ecc3438beb07760f2c5b588db0d7e465c06c8bd291b7236c1dd91a30d3a1a1c33f84850b9a19f45e985f501b246525f5c28b074e243c8a791a917e21b0435f85c916d6)) (q (ReplayFast.packedGroup 6 0xf04835876720f9438e035829b0f56479487150eb875a0e844aa50e38d9627043b09148a15747cc3b383fb0f5601ac14d90eb21560a4487187ad008227bc4d787390d3e1f044808911121e41f41858399222e064c49385d1135541f61dd914f136617e483e50eb8ec243aa481c59b1b7d0a6e18a83fb0756240c14d83b91c510a6e03583d100d6240c38e90eb0d221a4c39585f907f60eac39d804113de00f43d583910732445c0c981ad034a132414d89f314ae24ec52486a5078e1882481c3fb062a01ac3d5890307720eac365804113de1d9c8a4911322a2295c4e983c120d545461d5803f22a24044835822f078225528b6c86f10b7239442d511387561cec02089ef077641f488983ab0e7600fc34f91510c424044117896aa2a300fc8fb8974a227295c8fa8966a0fb1b2c328862f059247c27d7d0111e760c6c82c490380d60a441fd83ab0e761b2c02089ef0f561d9c8a4830b07a20e441cc9117032606940d6829b14ae259c49d86a7078e1884524865122d90a6e01f829b12060f1c48e8937045e166480c4903807e25d44a3822f041e3eba14dc69f07561cec01f804105361884809907d045e19444b5429b807e25d44a3822f041e3eaa035c3fb008227bc3d5829b00d6454438e85f900ee01d48f289af12f22674889869f0e720ef44e08fcd07c208644815151853601ac18a83fb07560ee434487290e2a01d4020807911be0bdc42c86f480d70a6c38e85f907f61eac0359150a1c70e6c1d690e3129d454602089ef23ca47844d789791366270434f8739078a478a46fc03f1a4236bc18d8dfc80d70fec1d5873b05361c74349872b0bf201044f787ab23c247e403583bb078a0e644c5898d0d3e4542035c03f1b8634cc18d8e0d075638a439d85f900ea00540358e3507a60e2c1a080db1ae6354468881d91276237c49e51f994ae266403a803f00f20bdc4ba822f1f6b0b9c6d5429b87f61eac14d8fb4a227476c3d689af12f2267434f87390d820e8488951f38762438a8f5c6c90de9438e01f874521c53ed603a807923ca3ed44d982f723e13ed67da91e512f20f1402089ef135e1ce434f91e38c42430e1d6894ea15700fc4e0874520113ed63b391e522fe2702481c99d0742005403a806b01b6249c4bc87ad003201e412c820f0f823bac4818905110e3ed415b8400a02b42ac1ff48df8d3e18823e1c7ad0f85236e14690c28cfb19443b18fa68537236c8f583fb0e7601044f7807500f20bdc8f8829b1316259c52483ab078a1a9c310429b8d3e47cc11783af0be601d403c82f70e761eb401e803f00821f0480890151d32401c484829b05ce23940d9898d11be406435c867d09521204264898091b71eac3b3917f008227bc52b831507f601d401f80790f5617cc34f91e305ee0ee48f888daa3c71d9c03a803f00f247844cc82f723c547ae3b383fb0e7601044f7807500f21eac8f5898b075645fc52b83c505ee259c8f891f58d4e188452451eb8ece0fec39d831500ea01e43d5869f05ee47c48f583b923ea1a7c2f9803f11b7236c1d791f7845e404246dc019002a0a643d6897512aa25344b586c707420a3417d83bd0d7a1a6c1c0848111b547ae03a807905ee1a7c39d91e123d647d68f983af045e00fc7d7900705ce0fc4310898ca3e71cec4a6896b07560f1431051f18ca247be36286f4a3d701d403c82f7007e26648f1c97505ce08bc80351e187aa3f328d4c7430f49444e14690838f82444c8d4507da106180c83e48a991ca22a28edc3c5078225f28a8c30b00f201ac00c861d04b218841e283c7124644cc0ce89850b922622468c90d111b1fe41fe46218f5a45443e045498a921cba1fdc3fb008227bc52987ab0c42478a42cc7a10a6d18864b8871d0d121a4c3958715007e45248ed8a75137a08bc1d48daf07720f446d98399078e061c4a14589845e47821fdc04113de294c8f186cb07f6194453087ab23d621644b886a30c6a17cc39e83a90c0e23143b391490b12244453a82e510ee234448787af0eb61ae4310824323de0b6c1438291111a277a8f7c3bb229d47b617d831ea3d725c402089ef14a608bc42cc9bd0e8a010442c803f23d60cbc19a872d036614e28f5c74510b20fec020803f0f4214dc299872d03660cda8f4c919229d475e01f9009860a0ec419b49f5863e232e46588e510dd21668eb91e30d960fec3288a61008227bc52987ab0ece162417286f9229229d442c829107a21a6c16f84dd13e921664b8803f13be0e7c42c91db0772404242cc7450f2e0ee47d483f9201116263b389710d4618d42f991e923b626f439e83a90c0e232447b885905520a1c145869b13be0c2c87583d107321cbc53a8589030e28fc2e88942a3d31d9c35186350be61c6439887450f2e181c4de88c511920ea448888f711a2216415486770516277c87583d114ea0d643ad82430c41478e8f191e7937a47963a291daa3c701044f78a5307f618d44ca91d712e2478639e85f30d460b9c14483a90c0e0aa48efc8c911ee216286ac2e721a9477634786f8a1eb43d438751d7808227bc529874323ae476e01f91d98606476242fc91110bd47661b88334a3af26f41178970a3ab09746ec51c1a38201a21fdc74307f53b6616382cd07313a26365829107a20b8a73dce89007a00fc73d80ef1db13a2601e803f1d113f3636387e09d13) (q (ReplayFast.packedGroup 6 0x4a06464887aa4ff14e40b884750af549f624685a70b2149ee182872ea4f30d9419052778d3e1ce43df5275852a49ce14b9118a4e305bc044526f88921392914c48d245149b63b486cd0fbd49ae35383ad0f8143fe1c68295052e446487f52698a2614c2893d1270f81499e1118238a4cb040416f52638812112a930c59f0a26497e2148538a3370c1c8cd8538a4bb1f0492dd0f9070549662888530a4af144439752558832220c03452538e6a1812330c5ad0981184e3308612a4a3027c06d524f8e8615dc3d3524d8fea23ca925c1730af5492639a86370ef9491e1d88396a48b1ffc4288244a4870a441c8524185f60e0a071c09f01c546fe35991bea47f3ff47fc87791f9d48f64248418a477124c91cc5130b46162a91bc745066548d609c9233905a1fca918c09f234148be04f80dca45b12342cf858aa457124c80752298b3e489e289858aa44b16a43e852238b3a488635287bea3931acc8e451e18d6a1d248f0521d820203828f4c6d322f147862d887d0a2b71ad48ad51c98e9a46fe21490e0a37703f404451538d4a16748a951818a32162a8bdc69f0f8d45262b2877aa26b1d84878c6d30fbd434607f80e0a17b0a2446b44e78d1a139a856c409089d429e31b877a9f9b1cf47e650a38f5a4722335c7ad0cd5427e3d690d0a0fb013490e4e79803a39e276cce372269312e3dc909e92231eb485e49058f5e42b2309c5f70c2523fe02990f091fb1eec85148f78e3e41f247ac7b923d123be3db91e091db1edc8a448e78f763b6246dc7b311b5239602391ba91c701448df48d984fe312a46ac7b322f514ee01c853a918f1eb485343858f660e12302c5f30c0908ce01c8232846300e4118441b8076106a20cc03b0831107601d841c816300d405840b3806a02ca056c035015902be01a80ae816b00d405a4139808e04e209bc047026d04f6023813c8277011c09d4135808e04d2096c0370259030e02280c2818f011406340c5808a0312065c0450195032602280c8848f0124123424980920922122c049048904c601b8130883f00ec20f424b8092092a097c037025d04ae01b812a8867012c2194435809610d2218c04b086110de025843690af241442b48c3920a231a402c91110091fc647187f0912b238c44a484f91c6213a422c8e31089203e471880e9037238c40d489f91c6227a44ec8ef11a9224e4778892909b23bc426483191de20c2412c8ef1049223e477889c90e3223c438485d911e2172453c8c3114d235e4729180919323dc47a486d91ee21b244bc8f71191220e4418896917b220c46c48b5910622d2451c8831145224645e88d690cf22f44334851917a2142423c8bd108d212647f8890907723fc41d480791fa2122387c8ed0e1d2016473870e80d3201c03447ff900a01a23fec7ff00d11fce3fe806880271fcc00947f18fe2004a1c0c7b307010e0e3d98382870f1ecc1c347bf8f5a1efa3e3c7ad0f8d1f163d687c4a16b1eb485a45838f62160a303c5f30c0d18262f9860885371edc14d51a1809a46827d3c5f91f4d47ce27e91f2a22f1abc88b47ab8f6a1eaa8bfc7b722fd45e63db9178a217013c88550a58f6a42928b3c7b522cd443e029910ea1731ee485c41818f720602886c7bb22193fce1388ff284b3014412c444f80a6113a229c05308a51136029844c8897014c225445180a61142207c053081d1f8e3db87e28fc31edc3f047df8f6e1f7a3f2c7b70fc9426e3db909a847700fc11d458f8f72163a2c6c7b90b190e663dd83988b271ee42c9458b8f72162a2c8c7b90b21403e3dc900e8fab1ed43ea42258bfa0892209c5fb0825037e02680de81c7013407146338bf218ca0a8c04f02a1038602680e081b7013406d40dd809a037205dc03d017518562fb86148c3317dc30c46318bf218c2317c5f90c5d18b62fc862c847300fc11c4241807e090211ec03f047908fe01f823e8857010421543918f760e421c9c7bb07250e563dd8394872f1eec1cb50c98f5a432230bc5f70c2d186e2fb861a8faf1ed43eb47d38f6a1f4a3e8c7b50fa1483e026920ea4031eb4900518b8f72462a4f7c6ab13dd467e3dc919ea28f01448a34fe980823fa290fc2a1053a3a6290ec0db0142028e051869a825301a409488230ffd486e22785fb08221cba90cc72f024e484a90bc693052e0a5439792158a36147401852138d261a440549138a4233f7482c83f9207d483e08084dd01460372906c29107a20b7a905c04d00a20b7233ec5f904ae19f2904c7410cb61e8a903c6a3045e0aa2902c30b07a644ca901c5c50b6e2bc2900c7b10f5e32da8d5c7650d9217e432891aaa3c7014c2ac4a378e8628da869c37523c5184e3a090d30c2547fe3b2855b0e2e1e9a8fec7650e8615bc3d34e798052125473c51fb8a2214da8fcc5c10b6e31d28fbc49501aa02a28fac16d02d61e9a8f9c6c9091213aa8f4c7430a261cba8f1c373011145463b3866506e61e9288bc6c909fa1be2889c7430aee1e8a871c6c90a061be2440c881111e47a2855c28d21070f2c36088778f5a420a3fdc7fb10ed41f638b854b0f4d3f362f988c510d2181c18f863506c61e92487c7390d3e1f063d687c087f717e433e429b8ec23f32035c29b008227bc03591e5135d01ae1fd90ab21d61eb434f87390f82240448891e5121e0fec871806b215643ac14d899d0772) (ReplayFast.packedGroup 6 0x230c47953cd82e24f2e0858218a79342a489753c78a26168c94853c58e760e943e053c38326462a956c7bb25594f06332806b01114efe08f81210f131e543c4872ea77b00ac012814325f54eee15e8244a7730c6c11853b78f421e341a2862ea76b048408f872e903f228c40f53b381da02bc406888f09a210c29d8d3a70fe54ebe0b6854f02a1132e089812c8987132c34284c2a75b0c4414a8396a6f3115c203812b26f21062123c61f048d4eae01380baa753187c12448538c3e091c21b88a310a54e9e4168807026a09140e182b101b54e9601a80f30fe54e8e312854d089d4e860778035008e044c40146db8dc21b6c34d539f8f3a0dea9cec7a108fa199c9cc861aa7372124411806700c604ac098800f045a10729ccc7a1272f1aac33353958e9e186a9c9c8a3106d13b6203841889cf139c27653918d9a1f92433c7ff10ce0bc2441c4191106204a9c7c0830af54e363b683e10fc54e2e03e857aa71304d40068244a70f4de409553858b6a4cd29c1c5130b4606242c653818e221c7c29a537f8cfe1a34263537d8a8a3dfa9bdc4b70a694de6441882aa6ef05c42bd537582c24d1a9b9c76d0fc54dc6877936f910a0ffa9b6c341205d4dae2f2904aa6d31174400536786064c62892c773029e449489953658ee21b4412b862e86bf1d2c3eb435786be1c841ab536382c2044c2a18138a6c31de41b5535f86d618dc119535d8af61d0c3b1872e8a4b1494296872ea66f055499b535b805202ea87fc0fb21fd4d66091872ea6af044c0955355844608f29a9c60f04794d46032806100ce08c4423882910224d3e096800701594d363128666a6970d2419e872ea6930d343975347822a04aa9a2c8e5268720bc9a0c82302554cfe4238828a6670234999533d9016205a99dc12d25b604da99cc07d0a114cde0f38113018a4c2e9858818a66703149998816a66b046c0be8137106220f2999c80b015d4cc604b80fb01b91f7685490ef0fb94cbe443888510f242a43ee532d8e561c741ae532b8f664ca446b887d122e1f72994c7050e164c9e8979325a18a0e02991c4930b254c8613c823ca63f1d4498ec333066e4c6e13d823aa6331d9c1ac5317821243ea98ac1cd02ae4c3408d9313903220c409b52ef843a08cc12485ff0c3a199a8c6c0412319349e01b803b1a4d4bb63dd92e90f761ed49768bbd977a0e7c59052ed8f761ed48b0c3a9073a2cba87fc097017519b636484fd0d5e4bb437b879d0cda1ed43db87ee8cdb1b2427e848909d61abc977869b05a2139497686f70f3a0a0c238866d0cce43fc1a180a122c2113c0178298a5f323243be50ff85a2122497c466d8d9213f424484eb0d5e4bbc34d84e525da1bdc141879d0c6a014c22486250c9a43fc3368660a0e316dc5c94ba9a0e217947eb48578ea2446429b466d81420b4407d80db03fa02ac14386af07760d8c20a84bf0b1e0f843f78749214a14d41cd83890a160edc5d49315262619b43ac8b9d10ae2d32336c7350be61df447c88f3239a181433686a311d22c8c17d8b30a62b4c5465585b3192d4c563aa85bd172a24145a353138e6a1d543be88f911e24734854860521eb19a48974ba9a62643d45d453138f621ebc65a4ba9992a2d6c65d8ba90eba241287ac5f32626215c5b18b4b165a2c7c3ae88db05f61cf487a5313975e16dc5d148578d46215a402c80511e1215e17382ab10ae0ff297ed1c70c0943fe16880a125ca131426385ab0a4e14bc3f7872f25fa43fc1838298a623178470d530f823604d2986c09301894c2e4188134a613145c39753078ee218ca977c48909fa1b242fc85f725de1e74141866708e21392982c6c1051a21da72ac0ff059a395483e53038ffe224432553018a82352a97fc27f05ed45861a09160a5fb0dec1f0807d01b54bee90a855aa5f3028434b833b0686014c97283d301b601f407d837b098a1d3c90b90ad88d642b297bc8c912294bd610e8230a5db09fc27e86c925d94bce698831d1b814bc639d8be0a5df13f436486af0dee09fc97651b7a36e325a976c48909d64bae16680ff05ed4ba61d683a107562c4a973c5ad0a694b96020803d0989418683083ed20994b8e35387c4a5c31eec18590dca5a30c2c96851bba3760b7a96fc6cf04aa18ca96ec12d25b7208c41752d990da0c8242bc857110d4b5e14892b0a5ab1ccc3e152d3901e209a1c1c2fb073a0e0a968c3d105220e62459d111116615aa967d21707214ade3b392b6a59b0c2c1e892aaa597095c1b048ad915a02c2964c6a50f894b1e08e8150a2c70f0c8b152ab85224aac921523786e248da962c68f073124461d08910a5870c2c39752b78e8a4ada960c7510e5d4afe367876f089218b295ec22f0e7a181a95dc3a511b548de181923691db1db436a88eca5731d5c47552b786e21e9a95ac74f0e5d4ace117831ea5630ec488652af87620e4a956c305242e4432955c1ad07314aa68ab869aa54f485c1cb526f8d9e49ba952c74f21c14a7639d86a725394a8e1cc81ad07214a8604b8030a53f1d8c319529d875e1f1a1c9c305072542f636190bca5371d4429b42c381821b0c1615299900a240294bc80110314a563999222a527020410c52918ea214d2947c5350a661d34215528d8a2214d2945c4210a614a262228030a50f0c14199518983264622942c19324f94a0e1cf828b0709)))) (q (q (ReplayFast.packedGroup 6 0xdc4015499806e05842328802a92f101c30f8432a92b07f4928549382da4b1aa48c5110ac1523e01e8103011122b622f80ed094a023445684faa91b1374270869aa9171064424889aa9131b4c3f25487873a0ef446d54858e661f023eec3c105161f72167c2c7059e1a6aa41c11526f15206410812aa8ff150c09b547d822a0abe18d812c854f0a9c33882aea8f7183c19c5479843a2144423823105ce0912a3bc04908ba187c3ff885104914a4e0b8929326ed51d612c802701b551ce12e821d046551c6141827b0c2951be288856f28db1d0c29b546b82aa044c0ee9344a8d31424a33c6af099143de08690f6a8cb00ec2309110a8c7024c0615461a8c237841fc8dfca8c30fd41fb8ddea8bf178c734545d813e44e2a2dc3711a25516602780512659510ea218dad1bfa0c7468f545781d23422a2ac31902be04b2a29c15528a3044c09a4a4b9496453c52d544f8e3a1cac1b08e37289b0524909543f8e3a1cac0fb81f306c150eea1d8e4308be397a8ead43f23aa370297ac31d25e9512e413812aa89303ec04b80daa88f03bca22c08f01594c862fb85fd264116ae2d5842aa887510c69083171a31510e18c831b1b5d510670c85ed1c3950fe13482631b5150f601d80391b6950ee23384631c7546ce10e91b2a86b50d43fe543981de03dc672543790021ff4406934f90464d3aa1ac823026150ce04b80de9bb350cc6fa825f1bb150ce13682631b8d395e2f285e31cad50c64198136a85f01fc03e837aa85b0214043837aa857039c88854298bee17e41418667010a0dea689c5f70bfa344aa13d0ef10d1509626f844ca847180c6c6542182ae04daa0fc04b008e351aa0ec16b28371c74394855aa833033c27553b786ca2f12733d3b70bda17ac73353b79cb617a472b4eff8e3a1cac77f51e18bee17f413e823c9fd347847f45361a6c235ea9d0c8910ffd4d8630f8d90a693041c37c524f896e47f6239842aa3631c7439585f90bfa0d6c1ae83dd04b134c66e08d310636382a8c2c1f306b5430670583f91be93c4e6d686031c013c266ce8e0907f237c277fc14d06b93bc608385089ddf1c7439585f90bfa020c0b9825906b9066e38e871508f646c20cbc19b032e44e2689c27b047929be0ae82632741293e39e8603063d26e66c08d77063634524c9cda51c1a0fe46fc48b58fd245fa415c7470fad18ae0c8818d006118a6369909a8aab474c200434d8b7a304a02dc4712309015e02380571d9d016633f868705bd015e02580491e163bc441586270c5218ac2aa80570f464edc3d240579a22344c0248ef100963c2c415862b0aaa189c02b805900b63c3c1a682510a4a505c30c405b80923bc41a28eff10560d3c78390c11325016602b80491de20d1477f804b1e1620ac3138f1306723bbc02c805b1e1d01660248ef100ae0ce47778d111a26012c785882b0c56189c789834d00b115560258f0b00923bc441586271e2618ac02b8d131a221c643a6834506723bfc77785551e1e016629280591e1120ae02b80491de2012c785804f1a2634441aa834d068a3bfc45a854f0aa647f4787874d067220ac77785551e2522d677f80491de2012c78590ad1e1222d43a1874d06723bbc4158f1300b3180c02c89b0905709dc41548b580963c2c8568eff00923bc4689921b010e11bc238924f1e1e505c7898f091dde1864527482b88e2199a2aac74300b71de44dc805986363afa02bc0491de2012c7858d131a221d4402b834d0aa5015e3a880491de2012c7858d131a22016c02b816b02da4d2477f8f0f0c4e1de4789405780b6015c02c875100923bc40258f0b009e344c1aa834d068a486c77f86271e261de42bd8f0e80b7015c02c875100923bc40258f0b009e344c1a78355069a3c1c90d82572182155202bc0590ea20c540248ef100963c2c00180571a261dd475f812d105622d4537804b1e16015c02d853d0a9e15ac787405980963c2c2388f1308de3c3c18a80491de2000c02b80591d7e04b44148875068a4d8477f518584ee4612527c7790c06293a537c04f06aa0d341a287a50c4e486a4c9c0491de2012c785862704ae3c4c3bc855594de0f144c945538aa615543975349810a113c20883552691442e8859348a82f087c11c541586220a541c854138c3609f48705411820a0434262540f8f0e1e4c397540d8a0e040c263540b81fa4942a04c6e90dbe1a6aa03c04f009a082aa02c19d227e0674a018398a27f1cb489f54038d320a5414b8c4aa73f0a0c0b7939ea3e30fec8f8940304e64fa2a01c6c50ca21bcaa00c5f90ede1bf29ffc537097e14d2960c81b107d1bf628892c08df71bf433f86faa7fb05a40a85115a22a160a9fdc7bf249a1dea961c76d25854fe6926877ea27f164c24c913ea7ef11243b78556a7eb1d9c96153f38b564292961c7bb2585432e3a690caa7e31fa43e953d18d460d9411793d0a7df09e417b53ed829e15629f5c3030ee60d6a9f4c10d05ed4f9e8978677070147b61b291eca7cb193436286f2a2f31b1c8bc52f7a5ee44ba466c36505f623a4479877c914f181425688a711994f8e13e8240a7c30f041459326a7bf474c1fe53dd8f6e1db49edc3030e5d4f661458380a7af10a44f753d58ee21cba939c72d275a49cc1cb53d38842104a9e8c60711861df28dfc5ad085246fc299853908fa4f3e288857a9187) (q (ReplayFast.packedGroup 6 0x1f4072947b206e545c2f69038aa2f3cb411e8f6b02ba48d403181111bc2378c9df88030af6012c2a79034a8f703940ae806302220404779935d808a200a91ac23d1ed6047c090802d1bc2378c22a947b206a4d348198461207205b43a7c54f26ba113a11ecf2d1bc2378c3a79035269a40cc11e815508c240e400b811108be40dc23891091f7248d488093432a2948d60e8845f206e01840aa8101020e3bcc74e808d2682205c41780c50b76529a884c171021652e211ecf2d02aa00dc015823d246a08e411d8309221154560b88fb92a1704440e88134847b00ac81c823d0471541e07288028c1f01f4a47810b1d3a129481b423d847a183c2ff8f2d1bc637843a79035269a40cc0aa8047006e018c0128017062a0c242658333104e2254888841f01ca127488080bb02de3a740778fb8847b3cb40aa8111005608f418a84cb104220b4a854857804a007c00b802b10ad4d362388025003e005c0158611223208f418487511fda1cbc3c5934ca8ff03cc81b40bf8a86011c0318111004a20844138899105a4444218947f01ca133405f81c32a0d1d3e3a7947b88b6115c81c947b20651d3e7968155006e1d3c81c854508fa011c0318111003e005c09c88332222039404481711f7203dca86d0370dd640fa91ac47d008e018c08881730f4252e4a8880e50a7a48d29c9d393086951ee23e8025003e005c0158de11bc6184488c823d061214943c487710ccd1d3e0aa811100564d8c417882328f640cc308874f047951ee9b1882f10460554a3d84cb0bfe0c5411e547b880e51ec9b1550982e2523a031c0632a120c247f655098056018c81482672002096c11c53d58056096418793d4a6130c3c39752b5a96a40e2458c7750ad715ac9a088b086ab1844333406782e65302031d50d2002097480d802d04d240f403386272a2604441aa8f6b00c614f4a84813880cf5434800825d20360d1c134903d061e37846f180670f2e4c22033d0352a1a400412e901b068e09a481e830f06aa3dac033806304b60444012801f002e00ac6f08de32a2a05cc23e95110a7a485409c872f106614b444f9033080e10d430e8667256a5302a8ad03506aa3dac03181112072150c09c9505905e208ca82550d86aa3dac0318111005a54343b883470ece1dcc80d8263207a544481c9513206a150c09c882f10462124a8a8315025a3cb2a8ac06704b600ac11e85ff0c2240cc203841caa2711c4227551182e6543e23e857aaa1b378c6f0830f0a2e1cbc015825b065a08f43a083551ed6018c088911b20725424a85c54102715426417882300c60444a82c12b1e5951ee417884908391d3e18a812c86ab096c6f08de306aa40a41a283492036098c12e903d26a640021aac74f1bc2378c130826704de406c800903d06aa51ec9da54e38f324ed23a7c74f023e3fb23a7d4e3207a1d3c12d8de11bc60d143b8901b26a60974800474f8e9e40f4a71c26304de538a3a7c3151e5a019c031825b022237846f19505276a1d3c3a2866708e211ec23e8477206a40dc81c9033025a209c44a84ed0946129481d8e9d036217b47dc550781ba3bcaa82c11f2a071c441a48332a6a7048401593b5065a4d4aa80c1cd038e3dac08e8f92a56b0c0c95a54ff8226055429e9344a9fb12e428454fb904a04aaa7cc1a31f2553de07984a5015d53d604780aea9d31daca4454e788b210c2a6dc283011152d6a5d817129b63e4ca5a8f6b29d2539c0ec94ef1de553ce2d1858ea9e305c4a77c0fd043153b625384a5207614a481954eb82e20862a74c1c329cf536c7c994b51ed6046c796945182aa5142a5ad4db1f2652ec0b88f2d296a3a7408181b12076086408a81c303e607d477990310b02024c0be883d107e209440d812b00ba057ca5094e3a05253861a2901aa96b536c7c98f2d022a52ec6f08de3015606fc294852b0b5a148c81994e1038607cc77980e729c640dc23c94af099a4c3440c8825296a04ac397815f067a40a2a72c68509dd538e07384a509a64ccaa70c1711bc2378c0a893b5296a0d2423c846f205240dc81a815f094a4de2a6dd4bb02e2068c0d38e9d29b63daca6ec1ed258d536e81d94db0bba40daa6dcf2d02aa044c81d817108f252f43a194d929ba40cc29c84a90a2a4de481a94db089553760aa81130256208441688e508f25372a6fc08d01ce0312a6ec545206a498ca6dc4cd09be3bcc04680e7266d53660b8810b03860862a6bc65b298f1aac37a54bb9f72531ca5d54d5a76a0542a5dd4bb206e534e2f28fb8a9773ee4a6a8f2d0a4614aca5d847929a637846f1816d06a615ec3b390310e5e0cf41f79028a9ab3ee42ef903a86a70d2c1a9872ea9a73dac0899451825620844169450a9a31fac14d54cf8f421e6c90854cd88de112aa65c545086153261a1833b0e5d531e0e181cb03a23daca498f92a98b144c2c654c39296251c04454c185060deaa5fc825026152f623c857aa9770574796536980964da2a5cc017003e0222a5bc015003a0222196c32d064e1cba9a7c80b269d52d63b3877326ed52ce03e8081279d52c60238155100552be23c810b0a1152b63b28763089d52ae025840724a952a61418666a94f0744a1054a58d9e18ba04ec15d268d026e04d809d0d35528e308842aa9430af4061541784e2505aa4fc4d1018952760ec82b70185526e0ec930c9007) (ReplayFast.packedGroup 6 0x3cc7dc8e9d0362179c81d414381ca4c2401293790286052ca5c846d087a40dc06e860ea6f3050481c802d26f23ee42f680e9206e3bcc23684df08954de698480e5028240e40b494b908da178481b5309828240e411e8f2d02223dac2a0812b104220b409c5235a0521de42b5460f81da3bca0a0c60f206e0504a69460f8c1e40d42378141017e009400f8017005a48d408084df0112112c22680dd01be05b42a686d10c5e0b4c0c18204a46b3cb40a08fb90c1e40d4237823d003e005c779923501123ee477995011e5a05b47b5811128a148d66f18de1246a3dac0838e9d011a03a4016846f02224cdc266844b0a7a4a5e9a194a6a46b01f4237802d0e9f048408f874e8c1f08f405f903d1e5a018c088804b08ba48d481b84790c1e3dac0b695072971183e79681411f7248d481b8479047a044400f80170056074430780e5011204d40b9882f2052208c0968315063608e4800460f82823ee40e88f2d017e40f422e804b047a00dc031860ea46b02fc81e845d009605047dc823d1e5a018c08880f710051e4681f87910f0a4ed2307c7f3105a044409a4141847a02fc81e8f2d00c6007c00b8171110640dc23381411ed6011c3079035246a02240728111296148d608884752066547c23380630222200a884c8190189183e0a08f6b008e02fc81e8883206e119c0b8823d00c6007c00b846f291e022474e80e501fa4e947798815011a079c26980c4828305c40168de11bc6048408f8141206a11bc3a74141817e40f4441903708ce05c411e8f2d00c6044400f80170096050481984752a0e02220a0c04b023a3e4c233803700c6050474e84ed811e03cc8e094f6828304747c98141290508f6796815300ca05740aa816102be3ee47b59039205204747c9823d1d3a023c30790330c4a40d420384ed206e220e23c91088c4b37846f1846f0a9e1834a71857a8c1f047c6f08de308ea1494306c78d0aa215ea276c4a5110653da11ecf2d02aa3dac0af902902c240e40ae8fb900ca054c05f903d003e523c237847508f240d48199037080e133c0a0948b292e53820a0c4a32a3502fe796801f017e05040ae81611f7208f481c4141817e48d40a090011e5a00dc0318111003e005c30684ed207211f411e8fb90c1e02242bd80e501f6041c29e8ef3206e54049a188e51ed604742a78f93206a024c22c9297293d183e00f823d02da05cc7b59029063604440968821105a04e429e94ba89db183405f8f2d00c604440958821104e201c44a8625093a183c819846109da107c20c90350bfe0044238805b0cce406c30e82488c4b02fc79692350c4a009405d462580c604440728107293240da307c4bf097240ec2f390368c1b02fc00f860d207208f4a67460d8c1e40cc23b80bf246a3cb40318111005a1834a4c90370972196c215460d8c1a02fa307cf2d022204ac41380bf246a018ca32860d8c1a40ec10981b11f7118362f3950c817f3cb491a8e9d017e183c81c8161277a044409588270e22018c016937927661894401949928ca116c81b9033206a183422584fd08551896a5c903901de03cc0738fb9206e3bcc0b48625261240d29dec0630222115423d947f10054ece29e8e9d02223cb405f860f207205840958821105a4de4a5c814302723daa9bcc11102c204ac413923500c600b4072949928ca40dc819860d0f2b141c215460fa46a018c088801f002e11f43ca852d2066183c7b58155025620844169379011215ec072853d1006117c81b9109294e3ee29bcc1552a29183e23e923500c6044400f801702da0224072860f1006115c81a934d8a9e15ea307c11d1f26023c00b847d003e05b4044806502ba057c7dc90292212183c07e9511206e3bcc29e854f206a101c9d940bf9e5a37846f180bf02aa05840af8f6b207240a49df9519276902fe74e8f2d0222007c00b802d025602fc07280ef01e6039c7dc90371de611ec8848089207205a4984903509be4d3431253099ed6208441693628c4b007c00b802d09be4ef422540bf9d3a0444796923500c6009400f8017005600b46f08de31006115405f949908b640dc81a9119261237846f187210c4a113c2268553099a137c7b58ef3011a4cda05fcf2d0282400474e80bf246a0444031880308aa04ac410882d20724de481994ed0a5240dc88481c0a6f311540168de11bc6115c22f9035206e4e8c88493b51f72542c7b55353893a11542ff8417085640ca05fd2350222018c40184550256209c422880f004a007c00b802d1bc2378c05780090016023c0468f931de6047409281231ed61cbc05f9039274640d49bc8459206640dc88481011f7202240b9902906360fbc11990310bfe07f421584fd01b902fe0888063100611540958037005a526405f9037206a137c9a6c625089948d602395171ed508f623e9508817f116c05f41419e5a08f47b593532a2e05047dc8169246a018c088801f002e4d34401903301ca0224880847b206a40dca8fd37901e654762518e9d2a3706c481d53539bc2378c0b0815f207240a49df93532a331544a885517805a012c0249035203605342388627089d4d3611e8f6b02823ee40b492351e5a018c088801f1bc2378c9a6918d206a0394a3dc04b1005050611e8f6b003e005ca3d9517206e11ec0a08088aa2f08f47b580f70bda40e40b6847d2a2d51ee79692350102))) (q (ReplayFast.packedGroup 6 0x521aa67cbc7121a1f0a9bcc76126f1532e10b8215011152ee87783808cd319a43389326a32f09fc8cb535ba6b610aaa5ac279047118663a6861891a72124469435588ee0d52a58c09726621b5c06d549f83f248ba952c239254a08eaa47c7410c290b5614982d50145522e36486f711271a1427544198dae13a20b3c1671001001601d88931002001420c548181fe4942a3fc68f0d3213baa3dc31b026151960e39462a8a3010408384b90112008c21550f7850243da053c0a7014a1a6aa25c74d10a550961838030a77f026c05d53bd805e08ea9d9c1010a114ea63648489274b1abc34d538b8d4a12142cd84aca35b05a48d653798fd645fa93dc7bb24f54d7e1d58365121e49349245357831e062c89c5353859e03fc83e534d890612b29a0c7170e3e1e9a95ac46d089948d691a8ae915ba171c5795235a46a31bc2e78c92a46b17542e58c76a31b526c08d930aa07b205441680c5000e04d2170c08127150b66170868f05b1151e0ee8546a0770f4c95750358c9e4d9280dcb7d213a30b2415c6b110553e4e48491cd0c113cb61859242916303f491747918e320d6a3c4c6af05021bbc8c684c08e9f1b14316462582fa14be41c8820855f044ca28413f83e2163a05fc45f080e133ca65406582aa4d5a031cde11bc602fc0438083055e3dac031853d00ca40e43c8857a80cb018c9bc8063005a04fc05f80870a7a113c12880bf010e00b4031853d089e1dc49ac406380c640d4032903d027f189481c85e12a19047e40594f480cb018c81a811f00ca3cb405f8111027e40e43c4874f206604fc81c8635017e021c01685e10bb640dc81d84b7085614bc429c6ab0c291e2613d92348e9f0abc7b5814d027e0abc7b584150c6a018c81a8121017e021c016874f0f124d6438885368f1304fc81c8f2d017e09d4138902920020cbc3bc831b17b91d3e0319035027e40e408f80651e5a0444458413f80c640d41578f6b017e020c043802d1bc2378c3a7411f855e3dac08f80bf0106021c0168de11bc604fc81e846908c640e4819854f0af652b4292413f805a0abc7b58121023e04fc81b806100ca3cb408e8f93017e01fc088802504ee09f4141901b200240a418d8625207204b4413880f108a51cc9a994f508c23a7495a90328c4b0abc7b5811f024202fc04180871bc2378c3c4934c80c70abc7b5811f024202fc04180871bc2378c031845b08ae117481c9033207a1e24296857b0aa24ed2031c2af1ed63cb405f8625203609d4814827120020c6c13b903d00ca04747c9806328fa208441388291132211443a8853017e01fc01284cd09ae3bcc9d280dc90a710dc218801126bd092e450885104951896429902900ca0abc7b58f2d023a3e4c05f862504fa4004a3e80bf0c4a09f4800821d26823bcc03f8025274a036c15880631042201c1224625a6823bcc05f807f004a4e9406e84cd207a187c312843690a74d047798025017e01fc9d280db05620374266806304f60a0c800903d043a214a9d2c2af1ed6052c0f98fb9296a178c81c534189ae4d029d1c08300fe08629c2c60d08614d060258065055e3dac7968037023a3e4c05f80630c4a10dc218861f080e40f4819827d0506400481493412222209ca3e5341817e01fc01280ed01ce40dc74e92b5897202ea312c0651e5a0444306d341113501961578f6b1e5a04747c980bf010601fc0438063004a37846f1806500ba05840af9039205209d4312860d04f60a0c80d9035276a400481e861f043a1e642bd853d02964ad477981e10126135c062881f086d4ad606e80db099a0ac442942af855e14f49c292b4a6b3112ca52844e824b04949ac53858a820aba98ac4a72197023498a48958d66432a157c2af2072056c44a42af855e40a40ac8895912a3ee405f808300fe044410c81c32a0a04da98ac0e7015d0abe44a8fb9026602fc03f82af206243ec0f880250056005c00f94b5242a4c261878126855f02fc13a901b04f6400410e8283207a0abc0438063005a4c2441a885104924ea49dd861d206a5094779530982224c2409c42afa06e0abc984c1551e590abe1578f2ca52f101ca7342af806e011c05f806302224c2498a9297222220bc2338823207a09f41419001055e40a298ac8951f7203cc74e94f903ba04449a253098222512a94bc11102712256796815702224a5a2b5c21d048908f604980e902ae07149c29314828711bc04441418126527a09fc45508ce116481e90351bc2378c22f8465206640e429693a30e5d02fe0318111003e005c79680bf207a08f40a0903908d24c240a1813f02d215ac81b810b011211b4a3d90348c1f077ca4f456ba61204fc0b48143017e40f40a0903908d208f479680630222007c00b88030256012c0228001000a209c81a8ef3101e225407e808908d640cca7b951d083104fe0a090391f7204fc2f69036827f4c2408e81b71e5a4c240a180bf207a050481c8469047a018c0888025003e005c08388030096011481a8ef308da137c044813f01b9050e0a1903501ca4c2405f903d028240e4234823d1e5a044400f80170c1e02240b590290ef214fc2b5460f8282183c0428143206a039498480bf207a050481c8469047a3cb4088802508e640cc203948111324e9421884cd0292037477980e904323ee29d2c1412072050c9bcc53f2069183e81c903701ee) (q (ReplayFast.packedGroup 6 0x559424b8592a1eb43d43df551baa2e546c2c5562ba15243bc9f35629832212642c9562784a654baab3c5f52acd589631b92bca1070e9c14586a72105588e2469180a99f0e94a6756218eda584a1e4c3c92575587e07e80dcac3b1dcc28c90e4aacb0c34ab2561b83120602b0cc76b0e5d585e35687e90fa157b61b287552bd95836354960cac2b162c0d68592ac271b1c3f2561183264332b07c03f066d583635f84832655582e3eb86852301582687793d8ac0f1dac3f24f6d878a57d277acfbb1eda073477a56058d5a1f5ab01c64d257d43b61ee90ecac03036416c55ff86ca572aafec6a5257557ee36484fd0ded19ce3d78672abf30ed48b755f781b247caafac6c1225d147e8cf851f0b2157ce27e9170abe31dc47d355ef83264b42af6c3a912091c3e38c82f90fae0e6c1c0467990f619e2339c6730e1e23ac5e38679922a4f9a339c6790ce557ae1d88f2ca99f533c46d51738d9645ca81dc187207557a60c18126abcf11c42ac55e58ab6156428d844cabc709cc17b55e18bea121cab355df836638aaaeec193255d576e24685a7230157660c990a0abaf3c0c0f38f76a0ab0f6c0ce9054abab193437b49bb8ed626eaab9c2e72ae5574e0c4918aaaf30efc1c2451f8a3e1484abc869aaaa31abc27e955087b30c141d883d8aba313f424484c4ab9f0f8484d55cd8da643a296ec11302aa4b72919d233026d572e17394d2ab9308340dc5243876a3cb21ecc3d92485571e181836f06655716366862c91c323849a655c3877a0e741b29371290d57063b583e2ab7f1d1c358861aab7b010401f861aab770f6cad255b9841a06da1f1c6d507c61f92adbc06d006156d61df83bd154556ce0c98291248d5566353926b05ce0a24aac8908ab6317d435d848711ad56be0a6851d024d56b63b88358ab5743fc0db52b98c9a4d9286dc5f52571185635586f721b61852ad4c63718b9066638e830b07a644ec0cc8e37032a44e290bc773242d569e0b59198ab4b061c95755a396760b9c5c355a1a4d643e49ec470ba1de1c2a8a0d1412b3f1a4439747458eca1d141829217248d45061839140ab3b2e9c12b8cb0ab371b3c3165599a84a1cba8ecc74523b11c2e33c870b0701565e249858eab2718d4ac955958ece1d141b887a8ab270d8c3d45591a08240b2ac7c03d0371491e1829246ab1b1d8c316558b8906235aac4c6c311ad561e31a9364ab0b01440298632909f09144278832aae70f0c1fe42c387860b0a820d5732081560e85684e4ab03087c12c557f87da0fe47ef52dda5ba04d2abec11502594b1618583d5258a43a2a96c3d52a5955ee1dd909aaaab17d4aaa5523861a548aabcc293051e00c2abbc49322e155d61ee92caaae70fbc7df5571877a0a341c2556f828a05d2ab6c4150156130aab5c36f028e05d2ab4c5190e5d559e35d9144aacb0c3c01851ed85160e74154916d23d918c63b88630aac74d9465855618dae124c34d555f873a47b2aaec25706b1556e1dd83fcaab3216c15553df873e4f7c9ec555784ea0b62aaac75f11d5554e36a83df2135554624484c6aa97552c56283bd1541553e01681a0aa9b2b141cf8a8eaa970efc1e18b7aaa930f5c96b51038d5e440aaa3c76f1f4d5516041807d05ed3d8e08280ba89373b840f38f5a8817102c24d4ee79dce079c7b14ec783a207547634f919f221604816554385220e5282ac3990d1e1a643f2871f0b2540ae82a902b07ee3f12aa0c64f2a7f1d8c3174f2d87a23cb2a9ec4810d3554ee5828365156954e60298447006154de1859129240a09d412c55358d1a164aa99c16d02a14b2e3b892caaa63013c0268208a2ef45dc34c858eaa5f0b6c8d082e2aa5b431c347909a9f7b40e41f58fbca80743a4347915ea27f500c89f8398a827186ca098238a2e31b5c8b8552b85220f5c1cc552982d60542a93c2570ee24d941ac863506c61df2a92c2912219548e147825304495486487890121de42a439c869f24ba0e143848677225d547e34f87390c0d450639683092282164aa8ec7550e66221c44287f5215243d43e0458daa2e18ac2c6858f0a42546e24c8030aa33095411255178a3e125c2c55515873a08bc9ec942723d954461d482e70512481aa5dc9010cee52eaa86d09d26ca542e238844aaa0f0c2c1cb485d90ba2432893d127225d4aee9e290f925754f6617d83a327b14bbe12e92eea783198c9e052a78f764a9a967c7bb259d23763d788dca8f3099ca3c54ab88ae52aaa3bc26328ed4f4639e93d0a37f1d348df52178f76485a90dc0532435534e1ce94d2a31b07648c647dd873e1f72307c0ed0c1d4f568a393d4a93b024ca4e539d8b6e0d32994c283273919ce3399328a4c31d34930547b82be51eaa28c47328a146b602791aca8fb057ca3e414181da0502a4bc463292d4bd612e92f4aa0b0574095533381ce4cca123c263048d4ee613393b8a73311f49cc52498eae49221aac27d06a954060b894bca94711dca5154f98926162a777c16d1ddd4d9e1b89366a7cb1aac9f252df8ee24b7aa76c279047523960aa88e491c709cc47148ef8eda23baa58c0fb2961015e0228056a86703eca1954e387c218a29c8c76927214fce35a93f2a4c711ac93147ab8d061eaa887c46b221d3fce01f8ff2a9c31b5c06c82e291bb17d446e914ea84b0c24a1251ed8e6e47b2a69c3bd27be) (ReplayFast.packedGroup 6 0x23d2b8cc4a709a64ccab8bc3f707e241aa0a1c05302855c56b8a8aef0b8a32d2b8ac5b70b722c1285cd0b90d1a581a891c49329e51fee1e093d88cef4274891950c858b521c3fd9510857f0b1433b82beae270e9c145971187965c3e360887691bb1ae414586a911b95c362cd9220ae170d640fd835cae131b4c27757078b82171456c467990da19e2b82c46d089d56663a887b90d221264acc559f8f72567c2c951418ea21ee428c876b228242e225ac4b503715c0e12a93068fab0edc3ea5701829e5952b7fc49501aa13bab0bc7492c2d1c2e3d987c11212240438596d0a28717cc34f9143121d5bf62fc85f70ccd58161db9604adf72424b7cd1cd25794c9614583a7078221de43b96f90e064c92b7cd12f0dfe21da9f3c2fb27cd5bde211874d2deb1aaca0956f384fa08eab78c311052a0e629e4c6c12322230444286ff27915bbe2118538addb0a7c668564f813200c2ab4c7b92ad152ee145839f07011c1e38687070e020e84334c3c10b4b19a4b2794bb0f8104fe24685a5027d5bae3a8803f066913fe27f9418add3061c9234db1a34636c2b43c4892d0d54d6a9a87e4adcf18dc8a450f9874e235487c890e918349ac4609190a2931d648a456e588e21132b22c7b32c895b8e26081b509895b86143913aadbf411c3019006adbb03fc16595e2916307bc45856db8b8631da47fd61d223e11bc47f56d98b82302a1e7c6c1079d5b5e15680f10551110e22184e4adab460caa89117020a44721e6c1ab09810e1614583cd07094b7eb2a844924de4b7c0a69156ada71a6427182e2ada30a34ac456cf8102021410c527d831249f2977c851108e4bbaa90c3c12a414a26367825509d6139406a9288ad9b083c8b1530587960e8498256cb874255c487c9484ad931b2c881555d8e321c44aae56c78b8a2baab62c4430ac11556941839f05ce1552b61c0fd01b55b060428150ad7f1d0436387610c254e869d08648a413139460ec46f089d303614782da95831d943d449d7a41230744eb8ac12d7e124c2e18c0cad7f482491c8c1ca9af1d2429c520993ae16e45604bf18fda2dda309c6ab0cb6535c90486130de62fc43d256bda5a60192b5dc11d2d73027c0d054db88f6536ab5bc3650e6e1df2b5ac4932d01489635687ed0e7e4892b59c6ad0fd242eab57c565216159062d08c2d8312531260ac7670f51275e6018c2d13ae30542d985d3183a3034ab0c513245706249914c298fd64e324ebc9d7185a300e36395ce93af275c2e6965d183919863558489085213f43304b778d5a42ea4ecc28f2ac1275e60689d713b2538c3b9814f185a4fb45bb96411852300a615c189219930a6288855b0ade30a43aa8f6d12261fd494a8c2b0b6e48ac60e5641981a538c61685ad219e16dc60e53ed829e1dcc36b80d907ba43b410496412d5e094c12796b125f64fb42ad80a5087a1cb416f88d906b55ac60b8808908de11e427356af87ba449489994e108860a4cab2564181b21b5c08581092c815ab621e84e6ad5714442b7855aad531bdc37d86ad0fdd46ce12e91b2a71320c44269388ad4f023406156a58e7e1f42b51c4750082013407f9196a0bb0fc482e412982c2045409456a18d5e57663f786f48c2f18d430b51878912461a47ec8fd0b525762b4fc751066d592694e83af045e5924483569d87624a1e3a89286a30713f43649182ad37547c8e39276ad3318d489551c1a382511ab4bc11310055a5624288d6ad270edcb395691a256505c317568f8b5e20aab3fd24d121d58963519624abc31ec4af051738f7645caab0c7b92ac1440e3dc91028c1f024c307549d81d652728adc69122b5575635595d4aba31abcae841998d260662a8cc30d2a314af635192bc91fb16a41da8193072e1c64b3f88fca76301249d8519b8e32466ab3ac6372cea49224fac6a3257a08bc4fa568d8d5e1bd2461c6a30c6e4af44619248ad170574401568988f21422ae2c7692b895a1e27e84e4ac9705dc0db560bac9623caadec6b12b791d2e3a585a9076e582ab42c64d0c2d5a0e3fd8380ad03036487948e1890623829a6c4f5269959fe34287d6acfb170c63e566b812659aa99dc113267559ee1468380a4b70e8492d87c2acab1dbcb2a56738e9259cab3cd00f0d0a4292b3bc5a92c3559d6461965e8f7f471c3df56738b5e5812b38c39d063d59be204842aacdb033c087566b83b24cd2aeac6c52ba959a62cc859d166943d647988f10fea42a487a52a98d924aa2b33c5a32989562e352958aaccb10ac29c47d58e961f52b31c8c90cf1598623a8538a7330a0c9cc565f8e6a1a8430356598dae596225ac2e1096959762d1961aacb71b2c16e565981b20b72b2bc5a12989595622485608c5b1a1434686f488831104316565395724afc5605651816e123c263564f8cd2449ab26c38121f21f1ab1bc6c52c6d592e2f988e8ac9321b418f49bb8d5e59221cac3950d1e26ea94cc5f3253249dab24c041007a132296cd2d9120d591e0c49596ac6f1aacb1b5645851a58d2b21cff306b9477e8ef9206ab371dc4acd43cf879e44ba993c3cb0d820a34993435f876e0d7ab20d1710d320b7ab1fd0ef118958f63a583b70fa558eeb03868d230158e614982e29e03075478056378c9a1bd2b1ac6c309064512ac4c4872b1158ce86781a7219958c635590e0ac5f094c1ac562d8e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec38a97531b86180c722804108e610ac8cb937a9aa318d434086891cce1bcc31c827f05ca0bbc2fb85f90bfa295452c8cb9197618f431f8733230a394c30f8ddb067e0d1412c82cb1c6a35446888b5f03ca49ac48687f9075a0d8c699811302aa04d4419911101d2100a8c2c5f714b6295c086827f0e3a1cac39185f90e2a11b48d79197283a486a733c6390fdd29c6534863714e118e6172836305de1ca4340871506e2234431c804100d629de3cf853691a31c7439585f71386296c71b83ab0776220e468890e8c730dc431a82ef03361e7c378863901020b941b192ff11061ce453b926b121e0eac5914a778e5624343fc8e6716460eb453b4e67921a1fe439583ab14ef0ff420183bb2882399c539d2ab0771220e2fb8bef16be0eac39d926b121a1fe420197652f16510231cc63503361bc41b882e506c60bbc2fb90d311b20bd431c8bef16be2eac1d5873b24d6572c4868c270ff20664bb284028cdb49ac42e95108c731e7c1b882ef0d261cac31c866d10e74d5c1cb466da5d25e6231cc2ef0e721a7c1b883630d261cac1cd83b90f8224343fc93572ab60e620cdc6890d021bcc0cd810d21a50bbe31a871d0d1217dc34085f90e2a32f453c8a75198218dc66182ef0de61bd48a887a5033604348de42ef8e2a18d42fb8cbd0bf2330431b8cc30c7618e453a8a790e3a1a2434886930e561a043368bf906e25654ba0979d0dee0cd4439913911060bbc1078b072f1e06147f981b506b20d740ff80a891071a443499185035e0694054487397f2330c1b8872b0e2a0cd438e887305de05c40858883043209c40a4835c90e717dc1078b0702925d3a177ca7714e635f46c08d1502be0dac439911105de2d92bcec5f7197a17e4660863719861c543368bf906e21cacba98334af371c7439585f90bfa0d6c471932ca847508c6bb574186e21cac38a83328cdb17dc65e85f9198218dc6618635062a19b4ba08d132f0e2d941d48daeaf3351046c25741862a1c5438e87a92e824c84a21574194ea29e42fb8cbd0d121a0437b84792eaa05c48c2810b01120864ba08199176230c41628b649f6b5d441ae466d8bee32f418a85f9198218dc66187150c6a1c742fe866d0f5208fc7da578f94ea29e4bb38f09196e165c631856f09fa468a7dad78f062a3ed41dc57978b2e32dabc9c14903fe484a7daca750bee06641e897932f0e2d945d88eef21323ed2bc7c3150e3a1a4c39585f706b20ce41dc8399034a5e4a336c3151a2619b4bc797932f215e560da8534af2729d42fb8199160e5e1c1078d76af230c541dc578f862a1a4c39581a52f1b0e641dc466d8bee32f42fc8cc10c6e330c3cf8375062a344c38a8a7514f21c74394872b0e460d0419f978d0cda06bc0d2921903ee53babc6c31514ea083c583978b83320ee2336c5f70bf217ec6bb8d7b0c06187c6c68d9108d6443c336842aaf130e8c6d75787997a08bc5b257858b2a1664bc1d76719555e062cc859d18a55dfe2cc8cb0aecf17f42fd97668f7f1efc302577d85f60e9418f577b8f9a37c2bbcc6810e2a06bc0d887d6aeef01ec039871d0e521cac3918715034e4862bbac22f1b815dce0d884c0aee3370c6fc829f19d95dbe6e18e0d063634cabb6c277228d5dae38e87290e561c8c38a81f503e24862bb4c5db1b315b962fc85fb2dc95d9e315919eaecb083c57d57638f9a162a8c2c17101fa1c74395821903ee4612bb0d1b104315d7e086810b21823682baec5b319555d6e3958715066a17dc2fc8e771b863834699831b2e715d66395871d06b20e2c04f970b2e820f92babc71d0e560b341658358aeab51846c28d8107e635f2ba9c5f70bfa53b28d8c6890d260f748d881f305bd5d460fa8218ad070a2c17d83f907de5a0c903574f9fe64cb2ba6c5f70bfa5bcaba5c2fb0e7a0a2c117920722da0c7aba4cdbf0c063902ba3c7290e2a5d1623a8534a38336346708d6901de05748e0574382ba03bc4009111101a209c056945d800e54128ddc11d28b937fe34486932376451a6f2cdff1bca0fe46c457418d121a4c12782dca5c317dc97044418ca61102b9fc47b2df95ce65fb8bef0c6e2fca97cc6870d1e1bd2956c7512c1e4ab2906c6cb24190806b9c917504014b86288874d25c1469608492fe9f7f11e48d24fada5f2241a749cfad1f7e0a7c749573d8d4e5212b9dcffb0bca424ab9cd175033254d2b9bcffb212a17b48495537805e095422648938cfe224aa9ac5112a6948162f585e9212145d603b8041240a0f4c8ba8275207651bc1bd515d8a224572100d20507a645d413a8773061638dc0a7903b030e50b4a17952b073254dca65829701be080296cd2d90f8d5cd61d087c4a1bb559486e57338cc6199404454e58cfe5392845cf0d09ae422ab98c6352c615cb6029804f2e4f1444b9649e780a6013cb9389d113ce5cbe28c972d8ee615824f3d72913ce16f44e6572b8ed61464b91570989265c22b94c06f00e64de4b92857aae4f16cc2db89cd13ce5c963b585112e45464e3648053009a12248c950a78eae429a8aad17122a95bc6237847909c95a068b897052d015636328958caa6f053c1e9913b2de20a5ca9b92152ca92fae1448beaae47013c0298560ae430674891571f8ee60c34397571d8b46433aa9ac74325c141560ce90550e421cb4a9a44ab8956128446b571b8ece) (q (ReplayFast.packedGroup 6 0x394e1408d319b4234c41078ab49c07516438e872b07164d5c1ac80752bc5237ea2c87290e2a4b449669357008214e218bc2ef0bf217f418b88df04e609647018e53034a4b42729c72b0e2a4612701c31711be5e6c1a782ef050a1a4c39587150662431c3ca92e91bff38943768e288f2b17dc5b2879517f1237e39583170e3a0d64bcd8169283922fe974863996ca0e7c6184317a8b2380c18b88bf25550c5e14282ef1c060c5c2fc85fd0fde4aac46f86650c710c5e18b8df491bf380c95594590e3a1cac46f835b02d20864040807f00ea37fa46fce0325560bbc34987150e560cc4a2c83bb069e4d841cb83e505a6394c53a89c121d6237a729c7150e560cc438e87290e46510c093921916462fe489c80b703620eb47298e20a6c31c5439583310bee05dca218b2317de27045fc90f926ae2efa955d4590e3a1a24349872b06b20d740b481f52ea201d407e82dd10e60f928d8c2dd07c9380e1778e030d261cac38a91b1034a0cd4bc651b18e561c5419a83b92e820f449d191469c07380c38e86890e521cac340871506b20d740b481f52362086408581b30dee1e6c29a51b18fde380ea2c871d0d121cac34086f90216380c45f835d218305a4ba848bf8d021a2437a86f908f61c742fb85f90e2a22fc13b81710f4e199a701d4590e3a1cac1ad835902d222fe34485f70d0217e437c86f508f6042c13b93c10ccd22f66ef8dad053e336a3cacc312f0e5e2218bc7150e560cc47058dc11c4a0c5c14e8b2285df0bbc34485f70d0217f4ba996f32bb118e68d8825885df0bbc34486812e9a5d4c37b42ef88324aac17744198e3a1c543d486eb0f4d0bbe14284190e3a1c5417787a50de2430220ccda105df1bbc3758992850b1c7434887290bf21c5431a82ef0c721e543d487a50ac622fc20c84f10de20a1445e8e03255636046be83f3121e242c3fb85ef0b2a162cbbf52ab807e11e4a2c871d0e56042c0b8808904e23ed67da83589c071c5431a871d0f5222f423c871d0e5617dc2fe823b1fe601fc041835906ba5104ba89360917b17dc2fe823f044e1c7431a87150f5211e43d286f10e721a7c3ba872b06660e6c4878909239a182401d84630e3a1cac2fb85f90bfa08ec7f9825b06ba51047018a670c9222f4109821100d1380e70183f91bd2187c6e34e039b92187c7014eef8e3a1cac1ae94590bfa17ecbac811d00610a1631c87150e560cd438e87150c6a18e43ca87a508321bc43d48eef050a4aac08581712ec10a161278284a8c32d5c2cc8f089ddf1c7431a86390e2a1e543d48eef08320bbc45f87390d265184106810b04325d04a21912116da2c8c5df83bd1181518638e87150c6a18e43ca87a508321bc4ba780ab117e1ea4395978b28c25e141dc914706b20e2cb3e578b9afa35dc4dc829f16455e1638e87150c6a18e43ca87a508321bc403c80ab117e1ea4a2c946107724d5cb3ec1b90a5259f4789574fa5561c7431a86390e2a1e543d48eef08320bbc45f87390d26042c10c9741288644845b68b2325d25562ba0c693034a44ec1dc52ab8e3a1c5431a86390f2a1e9420c86f1117e1ea495585291e26508cb3ec3f92b5336ac3018de6a5571c7431a86390e2a1e543d284190de24aacbaa5477897210aa9d0c7290e2a14e2955c71d0e2a18d431c87950f52106423c94590e520ee429c85f70bf6010421584b926ae06e220cc2ef117e1e5438e87150c6a18e43d4877528b21a24348872b0bee1a042fd86f72f3605b49d094412ea61064020842b0a520cd426380ab020a0224179827306b2507495594771646510c4dc83b92ab7083c0cc8a90a8ef1ce41178b6d25cb0eb4aac52ab9b7236fc2f58d7688331a2434086350dee5164348872b0bf217f4955827304b20bd4bab808908325bac4e092e512ea286c1178a0109ea36e2955cf130c6a50ecbcd871d0e560d64a0e92aaa88317e42fd854f089d50760849750a7431c7431a86390e2a1e542bb87a8a55709bca1e942302c6295402492ab1b7236dc07b861f27414aae301821d1c7638e407b947694ab36a43018dcc917f1e5438e87150c6a18e43d4857705de18e4a2c85f70f2a1c7438a8635283a296452a87a90eea1a243958681117e1bdc172979b02da2d7c1d688c7121a1fe4955846728820d641dd840107fa03dc108826f260551062fb85f90bfa09cc8d782f504b14aae31a8e051cb609bc294943b1c3206cc6ca821304224c0a45fc2ef0c7251642fb87950e3a1c5431a87a5283a295c3d4856309e21bc49558199184e0e84a2085ef117e1fd43e286a50ade316464b84fd0b7631f2a20c5f70d221ca4a309615195616cc2b78c96a83b17dc52b9784a5571e5431c92aaa6f716743e252ab8e3a18d438a87a90f4a17dc3788afb0af21a4439492ab04325d542dc961519554aae281967ca4174d5c1cc51bd866a5ce23cac6350c721e54ba987ef2eb5461619a83b894cb299431b8a6c9ccf56a46304e35853e33823cac6350d021a24aec46398c6a1a2434086390dea1e543f748d196c618dc5b047958c6a1a04344863906e20bbc37b836311a238d4020879491a31a24349920b11a2266c17389769c6b18d434086890c7238d2729c5952ece5e0271ac6f50f3e35423cac5f70bf611cc3ca90d29aa31ca438a85368c7318e47338d510bf229c431a86810d121bcc08687290bee) (ReplayFast.packedGroup 6 0x237e0a385710ab90e2e2fb85fb18b247f42fb8b5f071636ac66a8db5054212a46d787cd1b7d0e2e2fb8b5f14b6295c1c58cd9053a33743e68ce90b2e5e0a1c5c29f0546379c6f084a92ef50bbe14286890bee1a042fc85fd0bf6020403f80e50476199c177838b0dee041c283810b0a0610aca1e88df14b232e45af8cbb18fa357c31e863f041e0844bb29111106616ec64b813b029e333469f829f1a79237e2fb85fb010210ac2fe807f047617e446894232b520fdc1fc8f13285e237c1db8dae91bf180c71a438b810217e42fb807f0cce17f4142823b0d121a443408105021a1bcc1c588d10956504473388592e921f34445860319c20a8c709488b9b7233542528db490b316ac30184a31b7116ae67084a71c7512ae34885f70d0217ec2d584c708550e2e04085f90bee01fc33386810d12043437982f5228e03fc082810905ca17f4142823b0be232e45af8bab05121af41c58cc51aee334467b8d7b05460af46c284010f9a456c4458d9d095631621c5c5f7050a17e417a8bab19760b9403a97650332309c1c597390f2b0d94a69438b8e5617dc2fe83b7263d0bbe04085f90bee01fc3338285071604240868da1010217e42fb807f0cce397c2f582ee871702042fc85f700fe199c14286890d021bdcbaf9693285d0bbe2d78e6e850b0e2c3f782ef050a39da177c38b05de0a0c2fc85f70cce11f46ae89bb28510e2e3ca8a7907160bbc344868110b21e748758105269121663ca82ef06e22fe41ba837328b60e2c14286890e5217dc340871525e6389442c86f70dea514453b479587160bbc34485f70bf61e544e18d5d11be4614215912104fe5a828c2c7290e2a11d4bca512185de1e544e18d5d11be0e6c1c5803d06c61c7434487290e5617dc2fd871508564ffcb50817305ca04148cb91af11060eec71b4d5d8bee17e41418d5c93871e541c582ef0e5217dc2fd871506e60dc41ba94511386216446f84770f42394e9ff842a93871a2434086f70f3a1be242cc105035221641dc47958f2a237c1c587290e2a06d429c48df85de0a14344872b0bee1a042fe87151c4a0eac1d68b2306e20cdca7695d890b34b4497f479585de0a0c39485f70bf21c543ca82ef0e521c5442c4795a242199a1c5c5fd0bee0bbc1c588df0f2a0db411d89c29bcb337470984a51c31270e17788df050a270c3f785f90e2a37949948e769bcb17dc2fc8475295239da4e1c38b05de237c3ca836d050a17dc2fc89c30fde39dc6aec4770ccd270e1c588df0f2a26ee394929a92071c74394872b0e461c5490c82cb059a0d823cac2ef050a344ca1483b912061e5246fc28505de0e2ca2d837111bd240e9748e2491bf240c1dc8b6525d2237a481c3b90f2a0eb446fce250f3a38a21c5c2ef050a1a4c395838b00ea01b446f945b12064d5c1cb8399068226ecbb882ef06e2516c14285f70f3a37946e0829f1be926ee03680750e3a1ca439587230e2a03fc90c48df810217dc2fc942f295233ac4dd869311be491a4ddc07f0bee17f411d8dc105460ec4712438b871635741778363050a17dc2fc890325fe26ec72982e713862eaa729c5f70bf217f46fa8cd905065db4b79866708e211dc23e803501de371c6d5845508f637a46f38def009209746f5840702ca1ff4252923c93871a8c5d88bad175e0eb472949bb85de4bfc14285f728b60dc41ba89bb1332266c5d58b6d2e665dd24ddc2ef06ea0dcc14285f705ce26ec6fa8663235d26ee1778371050a1a042c482e7138643ac6fa490392ea556c6ae438b8e3a1cac1e892d11c6e0e2c38e872b07a238dc96882ef0d221a4c2fb92cd2562064c9ab89bb1a26270453a8a571486280411789029ca7521492692489abb0bbc142871d0e5635741e892d11e5a38dc72981a505de0a1439485f70d0217e438a8da1050643ac3338477224311f429b50eb86ea1e749e04e538d1217dc34085f901020bd490680fd0202368437c879d2951357e6688d7d053e35da6aecd5d05de1a4c3958d5f22420e5c0c5818f1ca643ac97f8cd11b0a0a846be50eb8316063c72990fb05dd394e2fe85fb00ea56da6afc2ef0d261cac72981a5073244ec1a090fb00ea01b46af4e5385de0ec41428da128521e746d24d5d85de0a1434486930e561a046ae83b112ee25d446f819907322a441a08d5f1b4234e46aa942903b20dd43ce973319ee040407f86f89abf1c74394872b0e461c5490c80fd21f535763958693072e237e4bb838b92ea4d5a18bcd5d1abe0fe46aa42ef8bee0a14177831711be5d54395871528b20cd41c580ab0352379401e81b52ece394a6ffc75726bd37961cd83b925a237946ff8cbd0b122ec26ffd0c90e762424aac91cd257a2eaa6f2cbef17f22db439c955887170bbc3958715062e237c19a9755073617dc2fc83b921d622f47058d7d1b5634741f7831b1bca2fbc5f98bf907a60e2c1e8890f156a37fc5b68909038e1af44318beaa1d71cac38a833512ea2c8c0cc89b9041e2a42729d46116c9382e1fc96ed1aed380e69b8cf5039a35526ffcd591aba0a7c66748df862e0a1446f8dff1b421bb46d24dff9bfe0fd470586ed1c19237e177872b0e2a237c8c24d3184e6451a46fc8df12ae5e6c18b82ef28b20a1434486910d261cac2fc85fb0762380c1cc913b1ca60bdc9758105021a484c0a68d310372544c27485a32469))) (q (ReplayFast.packedGroup 6 0x1a243498e13063a4c6c04c8d69022a04b40ae81551b1a35148d2834105c54c6e34886811ec613040d581b11ad2363471ac1151c694aae18e812c9e271a4434081b5098243fa733c3391b9a456c9558b891cce36340ae8f12a5ff16ac979c1ad1c813c4e6da825d01fe09fc17b82b11e254aae13f924f8bee17f411d4e6784c6210419c8dcd1b6a399c670920da41a384c15192f4a41b3384131915b101606940d98d691c8216aca7a515b9c7603b407980f71a0a33847338d8c86732e2471d8275228e0ce407c80ed1bce0b2c6824b8988aa2e2219cc339068a35140aa8275228e0cfc7168fb5006e1a2434991111066456ca29920d05be070c0e794ef1b190ce613a914705620cfc71683451a8a17dc2fe924f1066206c19c8de7059634140f280c9099a1344a768e391b6a5b941348e4286730cfc71685f704ca36d419c832b07d2384a927c33f1c5a0d146a281e928a5098e3948715105e098c1a2833f1a8a38b4a2981cf03b636346b49245834e14e28dec2830f425cfa719c4550e3a1cac39185f90e2a38fc22d941b1c652e262fb85f91c761194a1d8e3f0f4252a2425c1f30431098e6e6884b0bee17f48de83411712390c131924f248a0912927ce2d0e3a1a243f283c505092e26716871d0d1239146e686910e521a4c2fb85f90f3a1baca5486ed1c7611c423e8de705b638e427285571c7e0ad429f84cf1711491610e9243a63636d291acdb52ea6379a8dec82f1a8a055408991bd027148360aa8113027214f438e872b0e4617e438a808502e6486c71f93631c7146f629e85f90bf615042a28e3f183a38e28c2c27f230a4bac68251858386073498b8d8ca2b709fc19f9147068a0b2c7168d451a0a0794a2951218092098c3fe4fb58092011c6e683451a893e4e1218f9302120d8c38e872b1f693e4e1b1816926593c4e0248db5287a0874922487388aa21cc22e8effa88238e2777c455085e50ea734c1af1c25399e34886812ee643fa71ac15d025938ce90d8e389c1709841224df1830a44e26e0c73d0e762d726d6c0e901ea33f265dccbb038a071c6794d3d809a01441714cc7add6270265dcd3903b233da53cd6fb121d29de145964c94e307fc0934a658e5617dc2fe871529da0cc252dc9771c9122f645e8d9093871e7c3f749bb8bee17ec92749779cbe187c6e848bd9af6187c6d0488b8d3e1ce47c9927690e7118c2348e3e8be338e43018db68aff39dc72286031b8512aea118da087171a4c3958872862f07dc87d42efa57a58fc9ec4285850a2fc414286810e2a12ac17787d30fa206cc44542ef89560e2c2bf86eb050a1ca438a85af0a6a0a14b49942928b21a048a583b50b5e17dc2fe96f309560bbc38e86890d261cac2fd847d2dfa01e404182772ece15ec1ac835d1dde3bfc0a79751062e00c41f28f0905ba025c2f88b3116ae05e454845f1917a357c70585eb1bd515fe14286890e5217dc34085fd0bf61c5437b8df50b5e452cb4983b5047e370448184790afe0a7c67594770a7115fe2b18e6f198e17c42fb85f912ea25dc5b18b5f16c22c8c59897670e6a1d5c17d8b570ef623cc2bf88e892071ca446fc7150a6912ae1c588df0dda1bc414285af1cde397c39487150bd6179c6d08e692ef214e423a84aa91bf2ddc14248d188fa10ba445c6890d021bd437c899310b30a0cb9f442f85025bf21c5c28507161ca439585f70d0217f42fd8715085e00f42d787d706be06a442c94592f3614e429a847502da15ec21595af016e00c242cc7290e2a46640b98534885f0a141c5975305de1a0438a842f0de21f4c3e8963d035a21648cc816b00de01dc48192fe90b318d4bad442f850a1ca438a842f095611d42d78534885f1a442fb86810bf213142178e6718b110be14286350d021a24379838b2ea60bbc2fb85f9111610bc17b924310b21f346f288df11a2180c1518ce091bf2d7c1cf8c2690b317dc42c8a5714b65d9c655859719d2396c2528e4090b32164ba4442f8d020a141c5871d0e561c54038807904fe0bcc139979b06b216bc3eb83b507ca5c2cbc9438b8c6a0a1434486810dee0e2c21788df0b5e17e465f828511a21a8c5388a650d2217dc34085fd0e2a1f5c1af9767076a5ce411f8cb5185e1cf4117828b1b7e165c73384fd0992321c20a95e1118a182246fc2850b5e0e2c31b85f9050a1a04344842f11a229c453286930bee17f438a87d7076a0edc4eb9739047e0b14a8a822f06ca2eb41dd83bf1b5622f416d8b0107e250b412794cb1abd10be34082850e2a0e2c2d787d70bf223442fb85fd035e0edcb9c823f045e36ac6bb8d19041e0fe41f88dad1b660d041578d3c87170a142d782ef085e0e2c2fb82850c6a1a043448cbb16be1bdc2fc87150fae0ed40d783b7184e5ce41b295cb1756237c6f88d9d2eca0fc41ee8e3291bf17dc52d8a572ece32ac394859718b212e4a6b442f8bee0a14177871d0e5617f411d8ff3047e020c13d835906ba5d441db9754871717dc34486810c6a1bdc14286f5071613f463e85f90a0a17ec2268cbb1972295c3958715138626ec6f4861f085e371c64b88df220a377c1b291bc91bf1c7439488de937717dc5af85f91972296c52b871d0e520b9c14f8bab19c6187c21789bb19ad270e2fb8b5f0bf232e452d8a570e3a1ca46d58db705ce187c2178bab1b5226ee64b824f0112) (q (ReplayFast.packedGroup 6 0x2f427884e901da011402086930e5617dc2fe85fb17aa379c29481a7036602a41cb8dbf085616bc039808708ee5ddc0188111162f1cac2fb85fd04764c7c5a08d191b5e36f458b949928860d148ea4d19976a3874712826929312d066658d211a320a8c58b8b41074a2c926dfc5ad1bcd2f56349872b0bee17f438a81a303625de40d783971c4234bc98e85f70bfa08fc6df8bb5863a2c5e5da8bd5074e2c5a700c7290bee17ec38a97450855379e34885f70d0217ec26397470855373634f87390c4136d62fb85fb08e651da636c2850e3a1ca42fc910f0ac2468c63647bf8e721a7c3df4d8d9cc617847354d4d9a9a14fc2a08d469a9b39342a28d4c9ad305a4a6e4d45809e04746e64d258e5217dc2fd871508ee394a682c4d309ae3922670d33d01592e26237944094e3013c029855c92a359a459c45ab947216645314333809a4a8212ec25d1a490b2e2fc85fb2e090976165825d1c0209ac13392348597254471d825d1c02057c1658d45022616ac096833301f25e6c6f345ab84ba38042fb85fd062a3902199c113008e38ec12e8e0102be00dc2fc85fb1042209c416911108aa116471c844f0a7a04e2165c9511c760974700815f006e013c5388b89104e0b2c6c68d05008a1ff44058841066636d418d947d025a35a4088800d0462373467090cb054616ac9798e129b9b17f42fd803d2c9d0cce4a88e3b059600dc538825d1c02057c6c68d05008a1ff44058b89104e013c39585fd0bf61c5401f8e69062a0ccc0968111022a00c46b4809919c24bfc8654d8d9712209c027825d1c02057c2fb85fd1b1a36d401f91bb1ad204540968315047d36365c488271b1a379c4a88e3b059629c4027825d1c02057c01b831b28fa04b46b48003001a46ec3fe803d1082338414f82309b1b097470097531b6a51f46b481f92eae5202165c25d1c02039407c80ed01e603dc6f38d0519c236347c9809703e6373416580da971325448ad8b889c5b09cc16591469713254471d8a7104ba38040af80370d121a04888804b0092011471c8dcd1a0a2e240438471228e0b2c37b4b89806e254471d8a7104ba38040af9111009638e4a2085e11c7d29c622a846508b23bfc71f495184ba38040af80370e561c544a88b891ad204545388315066a04b4ba98821104e379c40a8e431a0a011407591110bee0fe41f68d8d1c5a042c71997511a8a52747f98dcc9c6705c40b48e329c870974395871514e20cd4ba98de71c0217dc2fe810107f20fb46c68e2d03ee0864041823a94e309747008e4314e23632721cb891ad2045412e8e0102be390c096882110721a2434885f90bfa17ec0858e451f263734139979b04b205a4bab82191a0a070c0a795cf012605f4b4091a29c8b39a46da8b891ad2045412e8e0102be390c0968827101e379c7338ce1053e3912733cde704ba38040d78e669cd317dc2fe823e9ccf0fcc7094e45811e03c40564e4384ba38042fb85fd1c830c6c11f8db497132e247208d8c971309747008a7187f239a24a8c26f04d6390c3778de690e700dc14f80ad269e254400493510ff9098e479877a84bb391439487150a6e29c46c6815d006e2e246f380f504ba1bac721826d1f6a48346a2887300d2228c0b582631016399c41187290e2a11e43cf94410af638e429c85ad0a7a04ac284800f099a10c2906c26310460192733c107020233846828e67238302340564a7194e23906394871524892e26720825c94e30974131880b1ad22e24670920d1bce47043778a711c8547061318d69022a208c0974a7184c6202c6b48b8919c248346f38a711b1a05bc12e8693238201740b0815529ea38fc6a2849d295e0d141a091a529c24262906c0f11cce51128e0ca711b1a0c546898db5238205bc6b48b8919c23ed4131880b006e46643ba920d01ce34140b796dd287e4262906c269288a08bc98151c184ba35a45c48ce104c6202c03094451cce39a66f38e418de239125c4cd69171239046f391c11cd204541318823025a0c5418e8d131b6947060b7825d020e00f4131884102c2055471f8d4508f244148d68dcd04f636d40d78e13053a4bd2720c25d007a0454131882304fe3904096816102aa38fc6a28479235939062fe85f729da36d418e8e6897133634538cd6904c60ce6411809c84bb00dc394872b0bfa17ec19c8dcd0092456c12e8de704be39046c6815d07e238b490682b1056e34140269243171200f407d8097006229c406d4b89a486390419c8dcd04ba379c12f8049171200dc6708e672381490e12e8de70672373401b804904c6456c12f8e411b1a05741f88e2d241a0adc682804d0562208c2fe85fb292a027c03a803102225412906cb891002206443383f71cce384c67086910d025b8c0d490ff1ad251946824e4184ba379c131915b10161ca438a8e4119c246160d885389c8302ac7339445016a35a42d581a71c81399e2fb85fd053e490a12ec26310820ce46e6931b19c209746c69753241a36d212ece671a0a4c6c670808d04c60ce46e6915b00922e2471d880b006e0574ba98db5219609744008819265a074c8c28e2ca65b13d40625185a30a0d046a2531b9cce341413f83391b9a456c0248b89006e17dc2fe94ed020a36d412e931b03520bdc6b482b1012606bc6c6815d038e200440c80c2a63717f42fb94ed1b6a399c19c82631046) (ReplayFast.packedGroup 6 0x1a0458b84c6979f25dc0184b1782061a2434887290e5617f42fd8d11009a025c018897701ba068c093944109c925de394872b03e607bc0934873809a1ca43958219141e07cc093442f88ea1a2434885f910e610bc4bb856f2b0521ce8de85291c0211d43778db5021605c438e87290e5617dc2fc8715179e5404333835509fa096c19a8873221e2c5a5e7d1bd08ea042c7f481710d0251649e048df91be36325c6c7290bee17ec38a92e70855237e12e87291376237a439ccf1199233fc67e8cf902be51ec18d80f125a621ca5a0ccf3055e33c22d5c17102161c7434486910e521a0438a86f50b1616ac8cb87a52a022d0468845ab8bf201340288d071a1e343467d861f0b552d0638e8729162f08640f9856092ef11d421786810a52380434884c7020605c4020871d0d125ccc3ef9229009e31b2217c6890d0210bc37c40698b46467a007c25d001e01a412e89770bf213348878d0492ef097434887291376162c39489bb0e2a14d44bb8473099a05c42fc910f0e3a31b42b093790af5296e0aa933a941f031c10c497788e6042c0b88db512ee07b410c4977809e05c405e8041242625dc0a5821892ef05c42bd937911571704142488b89ae338a034c5f9099a443c26b8d90801f09742fb85fb001e01a46c8846b0856127444589bb1b6a3674668933303ce34e4a209768911717e488780bd09f71a2434884ea80d309742fb85fb00d211cc6da842b093a13ec67193330386042c4458d4702d20862445d0cb101a20940328d2889f711cc6da810b137602f402084fb103b014c38e87290e561c8c38a85352882486227dc0531682031e0c18df080d302f412e86890d2217e4034825d018e02f4348868909d217dc349872b0bfa1c545ea8de71a525bcc0d181af2ef236dc87e8e15072e2ed2063c0c7017a0324728881d0362380424e81a31ad6119c07684fb115620540f0930c903b02f406486910d1213a406380ed008a01042fb85fb1b7e10ac7008073010e11d4bbb81a70366484c1c581110b5e2c5a2aec80f0159032634486910bf201a2063c0bd0d121a442fc8e4900d313ac887400f84ba003c03480c9018e1a442168689017a13a434985f91a561574717881d1116296c6e882e3057a2e32445c3451a920794157481d9c5e1a442168689017a13a4702881d07da37aa40ece051a56397c020871d0e5617dc2fc87152ea636e419a831b17a22f3c4d389770c6e09cc5e987a908ea37722aecd2b0d221a2405e84e90e5617e42fe871502ce238c52d855d1c0a5d4c6dc833506362f422aec5f9141e042402088d908ea1ca438a853503625dac87d41678d121a0437b40c78e5217dc2fd871508e626ec085842b093a031c99981c31115031e6da804519d611740b38cd901d609b4063855d02d207b49e5455d9b6a3334665854382aa5a5a063c0eb08e636d40208ccf018e3334a4d8819104a1572063cccf012609b4075845d0216011405e804f235a05a490981111996200c0af8cdb220a09ec66b8cd5056e08740638247066f214440e41679b6a11cc05e804102ce333c04983370a8601740628819104a1574666804f11b2336c0af8cca8a8736d44dd8ce90216150c1588d3119ae0af466f90c1199e0cdc0498ccd18d316042a2933482cf26ec216871d0d121a4439481670b1607b40f884ef18cf1f9463645439b6a02f40208ccf066e024c0658819104a1574666804f242604440958cca866f042c0ef81d919be430466641679376042c5a040c9885a032407380eb066e36d43778cd8819317dc2fd8477085612742168167101a206486583371376042c6da86ef19b2150c06481c316831ca438a888b843218ee0b885348a870ac415b976d19ad0cde05e854282cf17dc2fd84770856127421680bd0d121a440b381c326660cdc6da86eb19d915760328cca82cf20942fb842d017a1ca42fe871502ce001c04680930a8626ec6da8ccf034a14d466591bd025e5bcca214167817a10b40b385f70bf611dc215849d0e3a17e40638817101602bc2a1810b0dd643ec10c8083146e199a2a1c6890d220cde2748ce50d261cac2fb85fd0e2a068cbbc81af2de60e5c19b8e191a562ed46dc41678bee17ec23b842b05625db40b38dd1056e37ac1408bd50d221a04263810305ed059e158976d1b6a1bbc0b3803519ae0adc66c416782ce042c158976d008a371c2198dc904d6045ca758dd48867042c87d41678216011415b86ef02ce43ec6ef416784c2045ca758dee822f116c0b340698bee17ec6ca84731b6a10ac668849d006a023407380af101a202440a80c7056201a4bb68d7b056e1bbc6be4069904a01146d0845d1a2a019469c80691b02057c137880080d30d146bd82bd06823622007c42d008a02f412e871d0d121a4439485f70bf213c4076845909d217745a08d9d0a5236645ea8da1001e345469c855d02c2150cb4b8c670c7631a2007cb4104ba17746ce84f10d2210b434480bd09d22f546d085291b321c742fb85f90e2a003c63c88bd068a36043d4877918f5003e12e84f10d2210b434480bd09d217745a08d9d1a2a16bc2948bd51b42366466280ed008a1c742fc8715001e320445e8637190a0d143d4400f82c200dc22c873924ee222c4838269293201a40078119022e228c219955529cd2f562fb85fb08ee16b42154b418bba0974348842d0d12)))) (q (q (ReplayFast.packedGroup 6 0x17dca768097009a00f489c84cd09be1cac38a871d0e52567c716805f01ca003c20a8689137226ec3f288df050a036c1588a0f14aa17c4a4b861f0495283e2fb85b715d526ee0ff82cd01b526e6394872b024d237e04b804d007a44e41068149040904ce04b804d007a44e4394872b0266049a263c4c7026d213e2038430908b213c09a44c79066227c21840c981ea03dc6d680c9098e37aa31dc00f082a4e82263c00f082a1ca438a853904bb12ec87f400f84ba003c4dc84c7019236d453744c7801e26ec0ae80371372097431d85291c0211d410680410d221a0446f84c7108a20bc58b8b8d1cde283c7848e7302e610bc3cf857b1bae14f489088e508ba353ca208e4e941f2c5c12e863b0a52003c700849d1376237c6748a0f1ae201045e78d4f009e46ec0ea8d0c979f07440074b8d962e097431d85291c02237c3408691098e1bac739484584ba18ec4dd800f104602742948e01093a21140328b8d1b6a2f3c6a28d490bd6353a5e7c25d0c7614a40078d6d0bd635c25c6c25d0c7614a400785df19d121164058823108929be4dc800f01ee03d46f549bb84ba18ec00785290bbe34ba4dcc8df04ba18ec2948e01093a003c4dc8b1719d203bc5c68e4f14de26ec6b84b8d84ba18ec29488df19d21a047008691098e127423a85f9221e2f44a2084cd1a1a353c0f3933294df003c12e863b0a52237c58b8ce901de1a047008691098e1bbc73789b902ba00dc24e845d14de3434865880d101620949b4912100ca09bc6eb8d4f068a3822537c25d0c7614a43408e010d22237c26386ef162e39bc67489b9001e01040268e2d2376375c5378d4e962f177c0074a0f81de26ee04e92d329e926e6340825d0c7614a4700869111be131c3788d3291bf003c2f2800f04ba36d431d85290bbe396a439c45d2221047e08f87fc908b5174057482981660d14a0f481d822a200a31dc00f04ba240c4dd8e568b570024122442f8d121a4c2fc85fd04ea0964882833f021a4992064c0f501de3362059c04b0092373a058c25b228e4752034c0f728ad003e12e80b1001e01a405940c7a87e0862059c90301fa05c410c804d00825d9c38e86890d2617f42fd81f703e607bc2d589770fca00c48fb8c6c80d302c412e8529001e069c0d88069171a021407e804d00821c7434486930bfa17ec4398219006207dc0f991f718cd003e058800f04ba010438e86890d221a4c39580b30a5226ec68481a7036206cc0348b8d019233d40548d01072e01cc04080852eee341c2749139043207d40a58d030fca0dfc8d1842e816718ec06380b3008220a4029846b0192283c6da881c8c771ca438a863a905302cc6788219038620a402782af19e520a6059821900821c74394872b0e461c545078829035e513490c482999ea341c6868e0100821a2434887290d261cac6808397037e36d405b8d0909d244e409381f51a060dfc2c0842f899e302a063c6910e52162a059c5f70bf6020446f40b1885e003c12e87290e2a33dc05986ed018e02c44dd8bcf0a69031e3ce8d5c81630974217800f19ee34546c0815f1b2a00dc2fb85fb016611dc215849d0c6a1ca438a8d7d01f209ac06396fd0f361fb46cc8d250a6a11946688b170b2a20a46bb91e1062a21146bd80490ffa202c41180b1000e04b2422cd811afa5db416983ed1b1120a639585f70e2a089c18d833516421efc58e40c79b0235f46ca8d1502be17ec2fb84770856013402086910d0217f413b827d1af635dc4dc80c71b3214a426380970062044409694791051031e0248d7d01f2345401b856308ca349458b91b28167031c37884731b6a26ec4228d770e521c546af80b30a69059e1e089d6818f36846ca84671a2a031c66880f302ce2f540af81611b025a8c6cc4bd5908a35dc7168d7b043a01246d08269007201043fe882317aa4d1c6aa4bd59c5a35ec07f804d0bfa17ec04f91bb006234e408893b0818f34546ca80c702c2366429485dd1b39031e02685fb0bfa010404b8031022234546ca8da1108a35dc13487290e561c545ea80f91afa38b46bd821d018e0ac463c91bb11ce32040968821100e091c6c8846b28824ffc87f4c819a2a35dc18a831d1372361413f816b06f61fb41dc4c799aee38b46bd821d0222025c07d8d150e521cac69c812703524e9c6c288212555031e02685fb0bfa010404b803101f61ca4395943301b631e4063812698f31a2434885f90296560a5eacda1108a35dc1348d9508ce2f5402685fb0bfa010404b80310222200c68a4bd58e5217dc2fd87150096011c6c88d3908d6510472948459b422114ba98166908b0134020872908e626ec080884504f6344c0448173252121162fc8bd11b2211746da8cd1006a17dc2fe8d812ea608fc7f98d7d062a35ec0788d1502be04c44119120885f003c2178da4816734542fb85fb08561274668804117aa209c4078845016a02cc07880091afa4ee4b518d8097ab345402680651a7246ec0dc4bcf9b6a11cc3778b1719a235f407885f70bf610ac24e91bd1a2a36040af80b5101a2094098831523c226e258bc5f70bfa5bcc6af48df88561a44340940c8b5717f42fd804d012e2f3a217c25d008217e446f84750a523fa42178b1717aa15bc85685aa97ab2c5c08581712a020864688871d0e5217e40f9856117a3137c8874b1788ea14a470080410d22) (q (ReplayFast.packedGroup 6 0x120424482df23960b9437786f10c3222ac35085f112ee228411787db075226e4145915f273926e62f9914510aa481a3edc7db202525de020830323ca5bac229857b068a14cc0d98208926f03641ee801b29c20b6434c968122e2239e37793648be317c44ae48ab8b7a28822eac0d907ba006cabb96b5089e4d9412b85d491030ccc3f880d907ba092c044814f21da08243b9814f008206940d384530a2251bc29c837b0f211fc61258089126e239c125808900360ccc1ee8977029e22ac3f8911f089a17e49b288810bae53024bbc937049602244a3c5c10b7a280a49bc24b0112554c50d89370b7628ba49bc24b0112554c50d83330b6a597452148e78b6e170450448dfa49a1e0a455c77306b60d5c3968257089a1582450c9c10b6e26aa445c7ed2d4922069b282570f420d5a3f8c773029e156caf2872d2ae917c62de89748bb34af41d191de8bab1bbc16c433384960224aa983330baa530c91d85c11261175e3b98751060655a22eac33304960224aa9923b0b8a170c50d45d38e8e56f22e3c3b708a5131e44093d88667092c04495530666290c2e2893688a71d44181960e8667092c04485b72aa616e44a3424baaa601340298333049628748798493083e291c1ee85b92985092e02995530666014412594c307ba44942dd8a32883f014402686990d1a0b8a199c333083e114c1ee94070b8228142e481891415114e22989350ba624ca229c5d70bb2281220fc05300a2013c3b985610e5a14641b083dd079b0f342e885d914150f3649985cd12710cce0298051009a013c36b90f3092651fc17183dd2e4e0ccc2eb85d1143d0cce49a85c91271092e029804f0b9e1754523972f1465059e235966e8267021c21f8258818f00d4022942a8117077ca314069878e0efc5be40618026003c20a87290e2a018403491851a7101a6030800f082a1ca438a8069035614e2034c05500c200f4009805d01ca003c20a87290e5617dc2fe812700d2022c68a8cf7022603b40758d951afa11e4a7686ef02ce35dc2558d7b0c7606d46c2831d025a4cfca39408b8e52018400784150e2a4612034c03d0bfa17ec199406180aa018403480f301e237ac0738d091c5a004c6ca80e50e3a1cac045831706c1022e03480f301e25e6c6f5406181ca003c20a869108f2022c03094af0b5a51a2030c00f018e01a407880e719fa052c6f484071a7e018426685450862226c41180651a39031e03480e701ca022c063814b0dde343c23c8053059617e42fd844d2f3605c4072800f0d1217dc13f9197043200fcb198cf90c0628d42db95cf0509031e0b881330432070c0638e2d1681031e37780c71a1e341c30f8cfa82671bbc23c824b001e17dc2fc8e2d02ce343c01f813284971bc40638d10826729243018cf8818f05c4063408b80d203c40098d7d0de23692034c08b00d2338c0098cd10e3a1a2434887290bf217ec099855b08de11341258cc909d603ac66c86f119d9092e029801319a21c7434486930e5617f42fd81f703de25dc06a80d919be0e643f2803123b60a12099c71d0d121a4439587230bf217ec38a82cb08a6486c2759171010e451ca1f408b80d2338c0098cd101ca1c74394808b019353ac2ad408b801e105438e87290e561c8c2fc8715243611bc29b4069999a003c38e8729085a101c66581130a8a1584034808b019233240f384d7048d03262a2800f080e017403080e5245e133421888a3106e04e2045c0690a8a003c203871d0e521cac38a8ccf2b3e077412385b515bd01a62a2800f080e10b40098cd10e3a1a240e18247111633240fb87e51155015600784151aa1004e03080ef01d20324034943919921bbc7168ceb19ae052c671861f00263334007814b19c6101c66581d10a8a4e4c472401381de01a406494390dde33ac0748cc91c5a335c0a58ce30c3e015402691bb0025015600785f70bf200fc524860319a9004e0778069199e03240748cc91c5a335ca1c86ef19d6052c671861f009a039400785f70bf25d4c66a8603002629244dd913919be07240a48af4802701a407780c901d233247168cd719aa087400794390dde33ac66581150296338c30f840700aa018401d808b0266337c0e480130fe2228c41f9497086a171c0be4133801e1bbc6758cd50c06332c39585f70e2a07fc1a08cdb066a072c18d8aac80d3032407b80e5001e105409980691e26025c70c83cd083e26ec12543cd801e10543488681079a02ea20fc13300d2013401e8097137244e2125c3eb1c5d059e0288166848f017403084c68267032407481330de234420b3d1972f35052e26f824a826704cc38a81ab001e105439485388267013401e80972272032471685fd0bee53b4072871d0e5617e409991a101be0b344738247049626e40a583e31b5236dc6d982850c3e059a125c5f90bf64ad20a5c00f048e180c04b80e50266037c06491a1009a00f489c8e2d0e3a1ca439585f70bf21c540a5959f07c60b2c142824b1a3634a48da861f1949092e0078603009a00f404b91390222017403080e5017612749c3841f001d091e06486ef048d04ce06486ef0266091e3788e76826717f406485f729da025c09984cd09be039412381cb0495091e716800f0e3a1a24349872b0bf2356c6ac8d371ad6525c10e89bb0c3e22843f283991aca275c42882850796091a125c5fd0192) (ReplayFast.packedGroup 6 0x4aca2e3c7491485167e04a85d314ae25d42f8859f045e171c4e045f1812a25d42e98a57146a26641db83b513820b144f1459f812a28d44cc897505ce255c01f90010752114c4e044c98f9a3f2a250c6ad0d8e1bd21d9c5f30bea294c63c8a60854b0bec9934095927a235c2cf85f1054a1d5404a89bd08a60e6c2ea8904812b17c42e980950b8e26ba04ac6ad012a0e6c8a5409591ae0f14360893d054a1d547b6891710c62fac2f986a3216e0254356828905ce0b0448c87f910b61dd42f88a3512ae00f4020840105560aa410680e9076640cc229849f134216c40e043b3807e010403c807b0766411cb6f849f20a602bc97788108767120401e80410f9a13241d984a1093e2f3a1d9c3b713410a962f8859f10be0a942e389b6854b167c46b85f1078a24f436082e707663db448b886310be2fac51a8957007a00fc020892f0fda0e6c8038f2f208e3a946fb8905054a039c046815f216e127c05794bf10190ece2f8859f0766217e8f38a6a87671d6c2f88a350d5a0ecc3f691f123ca26ca1d9c6ad0ba61ed42f888d7078a24f414486c1146a005400c8a4d14ba26dc35185f90d8a114c1d9839b13b60a64a9e932a8be324f451a895711ae0b9c1e282890d82167c3d7803f075257b42f8875b10be1ed42e986ad12ba293452e86a3058a08bc2fc86c51372276c800900309020e2434d495d8d5a174c51a8957007e1fb48f89007045e292242fca6b14c22c5c1fd95110486215442f90d48be3235c49e95ed07520f142cf8f6d122e244c42d88792a22236c2f8895d162e29aa4aec5d3149a0ed4497493d927a167c46b896112e2114c020894f12de1d547b68915119242c42b1856514aa25724b0c93d0b3e25c4497c6ad0e7e24ba49ec59f12e20edc4a786ad0736235c51a83c512c225bc3f691f112d624f48a7496191ae0f141db894f07361d547b6893d922621e446d83b512a924be3f687d291af167c51a8995140616dc4c448a1874a173243bc3a10b9b0f2c450459f945e21dc51a80410b3e25e44a6898b125e432448491cd257a18d446b89890b9a17244c1898528de4afc4c896251319235e51a894d12f2432448388c9146a01044dd85a30e8614cc4c888ab8ac642c22cfc877127a235c2cf8967129e0eac4878901215222ac2de895c91570104a37917512de24743aa83ce8b3f21dc49e88d70082167c64090c9120242a445587550eba2934a378a2091570f3c49d91751155167e1d682890d82167c3d7890f228624242428483239a556424f800f217e26ac4d2830b0b465c6c50d48d78b3e1a944b089e912aa235c4e949e99b9642aa46bc5f30d821a943d7828914ee420c484899d239a216c46b83af045e42fc24f82ac92c31ebc51a8979129a262c4be892f219217cc17d89070e0e23aa43bca35145e319c43b894d131625f44978739074e243c483890d23ca0c0c46487f913225bac8ed836307fe251e2f1877e90ef167c5178c670d4a1b044a3896713a60a241d38876928f167c63386a50e72251c9828954928f251c39c908305121b043a887af228612144dd89ce92b71d543bf49478736114a49ec7390e763202497ca3500821d543ae899128de26122cfca350b3e251c4ad898113420f1451789f30d3e1cec51a89810d824aec4e283ab121e449c48087550eba42a4497893d13d5256e01e80412ba2256c556896092b31b14ac649478b3e25643a8803d008257444dd91d091430a34b87459f8b3e1d4401f9009007a01044a389c52ba226ec45049478d4e0e9c1459711128d21de1e58876928f28d401e80411302476cae888770d7e260a498c3a710ed22864e485cd139d167e3ec859f114226822cfca35007a01042cf89812ba217044c1459f8e7628bc2cf866d13e5167e39d803d008257442cf946f128d24be01e8041142227da2cfd0c9120242a451a859f13ee26043aa9083079e17044e2892f13d25c848e5459f807a0104ae8859f0b821d548648901215228d44c19083079e27244988946990328bc4d74c798d5631e249ec93d0eb63db249ed1750b8a24f48d585c1126131e601f80412d0931b6357895898cf1d448eb4bd586c6220a5e8c03f00821acc30d488b8d5a222a5e7c03d007e01048028ea1208a0a8c3e69032971b4a748e390be9683090c1fd4b17808227bc5294543808e150a556c03d008212342d3946694ef43243e083a7133917561b185d494df08bcb4d4a558e9247ea498d175126128ee14892d1061645a412b877129c23b62508d5d10b3f01d401e804100f628442e68a3b0b3e1234a3484c2914348a44504a4380ee010403d8533279e14e251ac07700ea01e403d801a945f00fc020874d141d280e28980410e92280a50dc077008201ec29990cf0af5283e355861a941315943ac877e9407168429c49bb808246e24bbc1dd1d8524de396853891cf1c4438f853891031fac47647f193820c0c66345f193a6174c4ef45d586065baa199c69f0d4e259a125c6a714ed082604680e719c25a9a00dc24b0112010419983dd0fe203642ea801b029e43b4288946f041206940d384530a720dec38c91288037006c3ed85f12aee5ad4473844e8be3554c51785b314851756125808906661fc444085d50be11f6e06c86d707ba0b7c16c869904ae5a022f8c7af01b21b5c1ee801b007e0104aa9893704ae113cb4084e728fe))) (q (ReplayFast.packedGroup 6 0x1ee1e886cb05220b6a03ac8b721de19ea035c0030112465c14087a48083000c08690f7232e1e9201fc6ab0cb6523a01ec44b26b2113c31184ea80670af49dd800901950066001804f2389005601d84a508be4952001c03d002a01ac51a803312fa0e8403a800306065bac1b18a2f1316243c441890d0ff20ffc601820f003100f651a8033000600fc020803d00f6262a01ec015006628d4001806b12fa47944c883032dd60d8c03a83bf12460e844878907119249244c686cd2b9d00ce019806b01822552019c0c1000600cc8f2896e806700f4060891b006500f600a8003007e010434e9395066500ce00a8733077a0e8414680c100060c5401e8033007e5214b6589071202243404a88c921de1fe417582e907020be438482ff06025bac1b183ff0efa1dfc234816522221ffc3fe8827108e202c0968231288e39fa060c289002a0eb4353807500d61eb451780c107860ef449589d329c617cc48789c912122404b1a9589138a2ab44e740c1945e0b9c00a83ad00d6000c06089d30baa220a060ca2f05120b9c00a83ad0d4e000c04a9485121e479452640958006240448690ef0ff20e041fe82f906c65baa03dc6ab272901d604a8a35133225d41738075145e295a03ac095146a266403589e3077a00541d08003062a2f543f8406b98ce000a00cca3512460b9c48e40179dba0af47d8401580061d4401f9009002e277c00b8a35132a000c18184532dd60e6c1de8363002a01ec1fe4015802e000c8f28a6b002a28d44ca83bd145e294c39a89fb0d420ecc18196eb06c6114c1cd828d1112221c44288c910f259149248381142a2984384877d0efe18d42b292bf1455005651a8957002e000c3a88bd114a6025453a86af058601d406086c70dee114c3db8a35002a0064035869b07620a62060c03f008256a46fa406b802e000c3a8809514ea1abc03584b3148501d600b80750d5e00f402095d1142a1bac262848d0b6a28fa03ac017012a29d4161803d0082574450a801500ea28d406f899505fa3be4060938d12850bf651a895680d7005c3f5806a8587005c51a899500f70b9c4b84079835a414203bc1d303ca3d5a001c077002e000c4de87ad146a25e404a89c1008201e44db89ef0fd619444d7806b13661ce435786e30d7a26844a7828905ce0eb4aac9143093e411a03cc003146a25e403c899d077a005c4de8733007a253c1dc86a711825b2c106964a80f3005c00189bd0e6601e404a89c10d8e28d44bc807b1212241c43188c907aa45244a789a905120b9cae794e9124e0b0c4d2407b8006005c4de926b129d01de00b8003137a0bf44db807b135e1a7c03c809513821b1c51a897900ee01d400a95cf01b6249c10c83c3041e3f8477483d5133a0784b6542fd800601e451a8979012a27043f58957129e0b9c8294079812a000c4e08a3512f200fc020863500f626bc03c89b70fd6255c4a782e72dbd01e600b8003137a18d403d89af0d3e02544e086c7146a25e431b89b32b8a300c216892707860bf44878079120e24043bb8779115e43bc874899d2d9659ec386854713524afc2e189a485fb000c00b90c3137901e60018a3512f20f0c03d89af002e26f444182e7129d000e03b80790b3e0dec001809514da0bf452b8c7911ae01ea17ec09506ca28d44cc87e112e901ee01f80410c31000e01f804100f618642cf807900ee0dec42f800305fa006451a82591322293434f832113b60ef495d43218eda0f5450642fd946a26441d58c79149a243c484885b2a2225ba03dc59f146a01e403b837b10be000c4c88635145e29342c4896e80070eac39d807900f60d9445685ff0d3e243c4848907121a473443688c90ff20bf431a86670efa4af4a8f86050f061c241168461064249b4375800307fe0eec9c840038066000c01e85ed1d51000e07797430002000c05692d32a090bf61b288ad0756243c48388c910da24248e6873b146a01dc03a803d0066005401f80411806036c10c8dc505fa402c755905f1e663bf495e8783045a0114230974285fb0d9401e80330082190c32082fd217e3cc47538efb02ba03bc022808d23850bf6320864306ca00fc3018a4f1e523bb473d82fd02ba4d72456c03f008222b430c836507561b1cae78a35131601dc03a821912760f0c1078fc507fe221c43c948707aa274a456ca35115a28bc4c548ad8e760d9436395cf146a01dc03a803d002a010406d821911ae31e449d83c3041e3f1c7e78e8d11823b7c37580c1115a3f2246bc07900f628bc333485f802e217c5178a5290bf167c00b8a6b06ca28d44ca807900ee0dec3f0897090230beca4394272ce11f8651a803f05ce08bc4ab8ffe8b3f005c04a8a35008227bc2cf8a75132a294ca688971058a0f544ef459f808227bc00b8a350b3e1f843f594d100d61abc63689f313020b141ea89c48fc30104a378095007a2804ae88aad1b61167e3528743008227bc04a8a350ece167c4cc898b0fd653441d588ef077625f44a682fb0cdb4f6411790ef1f99167e9bc804113de025403b807500f201ec8d780950b3e25d22f8c3fb0ca21d9c3f594d1067e1e922cfc73b0cd9005e35680170b3e1d243e945c7a07e3a9415190068b3f1fa42cf40178b5e171c1da859f0ec21f9c39f801707c21f8433f85af0fa1005e03b80750432005c00a8a03034216bcac745d38e7a) (q (ReplayFast.packedGroup 6 0xac40ca84450d9e561442b803101aa13ac28182f690af1dc413982b102920bdc067888c84e70a041398fa689c7065421f87710d9e561427188571f4e095412889a90292060c5158202914f10048e988da911b04240c1820290af1dc43679585032a111424a89f5050a1b6c624843f0c4e19443268c9702ce229c2bd8ca10c6a1a6434a84850b2e0a1442b814913520894113969b2cbe328c4628749116e43bc397850b0b0605dc89d8c19290e5a4c5ef4857994218d434c836106ba0eec1e983632982306442b89a9044a089c5a6965f05ce0e7c44688ce914f05141b0835d07a60dbc60c8bdf058a2d320cac28505621b6c3b886cf2b0a566cb8193072dfe09dc4ba86510c9a194c6508c972d0e31242cb84850d42229c34a849113524f544fa81490e92049c6518177032a5b2c60c48a7ad0e312435087350c6a5bfc27784e5019e13c404488a7028a1054209803113ea57a24bac6cf2dfe5c0c3b8958513411b6e3b886cf2b0a453422492bf04aa25ac39289bb092a49bc27780a10db525ae95f914d04ee095422487710d9e561450a85572caa05340b689a9149a13ba3edc5b50b7216dc2d989750ee2260c36795850fb62e74551914d0892053c12a96ff137615823edc6cf26ca427412b9169088a2ba41ee87db01b225ac37784ea930716d42dc85b723462b7450e8b9107ba053c84e82570da24b2c22389f501a658e24bacbad193a29a45808a0d19051cf639e822f130625d449383f12c1221a2155cb4d091213f48b88b9d14d6328c15595d3192529ae8f980d514661b2424484fd09ca11144fa8771087e45c45ce84ff050a1ed49d495f918320a641de825507f63e9c650864d0caa325c044951514c305145ef836f06b90aae8f980d50d92122427e84e5051229845198285075a1a9c2cc88c71212243442d88630ff20aac05595512ba242b4204877113ea0afc1de8c190f7629ac9d4829500610afe05e83fd057e0d8c121835d03fe0d62535c19507a605248ac81b30409298624482e72be62e7252ec7b12d29295e32d86f294ab0e841e0912f122621e43fa87c314a71c0c84f4a4f87560e845d9442f8236076c0bd4003800610ba526c0031f7d292600193569487000cbb5438b80060e2a0cdc003033528fe00197669477000cb994a3580064502517c0032b3128ae00194ca8287000c0a14a218006437250dc0032311285600192de9423000cb5f4a0d80064fb2501c0032511184e00186129403000cb5848fd800623f24fdc003255127de001940493eb000cab249f38006546a4f5c0032c59147e001851e93d3000c90b474580061d120ccc0030331278e00195388b1b000c2c649df800650924edc003232d18ae001862a832f000c0cb49d38006513a4e7c00324e927260019272938b000c95349c180064bea4dec003259d26ee00192149373000c8cd49b7800648624d9c00321a526be0018ddc91b3000c46c49ab800642824d4c00322ad2696001913c9343000c88c499d800644e24ccc0031895265600191049323000c8804031800600c2044c003011126365c082e71665262e758829f2021262639c917a87b71edcb0c4395830e0f6c1ca413582b204d22ecc16f0bb1045e0258116930b0c149564983873e5a0a2aac3bd0aa926062d894d692fb1ec4b6849798e76592249dc739127525d61d1974a92e31cecbbe431781fa0c5a4b7c5fd2e3d13fe24484fe92d71b5cb6944cb82aa132a4b3c11528a9113e080844e909f115c42740c1892a03024b0c3ad2e7925761e88a3a89431fa425044418d8a11024abc3db20a9255607396a6929f0c3cad7494d8ea2571a4a5c75124f5250e3a893dc86631d44198493d83de502a49dc7ad253124ae3a890a2924f0becb3849238f5a562a48ec73d13e9246e39d94ce91af1ec4ac44015aafe4102005c03b29550016001847d05023772000c4a5000a203405780010016005224fc1e702aa044c2a2849f286122beaa683a1075a29fa456c8ad1fc607ac77548ad83ae075478348838fea21e417d93c50ce20e0243fc75d0cd1217e3498398908f0d841ac81212a5120ae0018193227d1fc60018693241519ee026805309ce19ea3f0c20f05851dde1da882a8e1b14442b782fc8dc7014c02787650ade44c2274c67f0d0a13a233dc67b143a170c4a5469d8b82285a33dc5c10b8a24ca337c6b106bd190e0b281630efd188e037806d04310cd63a883348c33024c07481cb1042205441c930d0b6a05f22ecd42f0431175655b859d158912ce18184b28b3f19548f740dda41e038406e850901421b2c9d2456b8b8216d457945478006536a167c0ff24a2037424482ce89671dcc37e411f806a047a24fc81b113e03140058430891b099415a856a883b101c22b841c88c3117c01d80f702c61ff2229c03501ce1fca227c4df01b90ece1b99318866714443b291ce86471eec182940086431dcc2ab430180061c7c3d19341050649c217ec7430a690bbe07794f485d70e8c14582fb045e1cf43518909120e24048e6885b10da43bc85f82a92dae5df4191838708c609ac0af881c85d31cf41d1828b0bb227d41f682ee85870e7c9ec836526e108c61188fe307da3f3a118c3f920b9035e0d381a5023a07b46b4940b013e03f479680dd219e0682065c15b026d030614980d70151025643f8bc7117624342c1866f0f89) (ReplayFast.packedGroup 6 0x240445b8583234616e401e817715d218742fa88b5131230645ce86bd051a45123afc511118e2d32382c75f0a220f3c28585170a2a22342d68c490b46324c2d78ca30d4a28cc38286ff2446105c8d185b9007a2424480817715d21874877898912ea2e724c4d68107ba1a644d4825329c125d635e948714ba5b8460c475f879e168c3ac875f0b6632d23afc3cf0b5e168c3af85b3196d1d7e44683cf0a4e16b42d1875f0dfe27bc2d98c53196232ac91183fb1212567442d951116ad22361e785230a2216bc2d18989111a324c5f487590ebe32d44ba8cb09313328c5fc87590ebe330c4ba8cc0911b0f3c29185270a2216cc5ef888d1942236e3ab803c911b22344f78c96911b1cb443ad59506e218d449543cf879e223428885a30fb716dc2de8bd8879f1f6c2d1851111b6168c2938511079e16f42db89ef19150f3e43a85950b46148c288871f0e5a142c38b83cf0e121d744c486510f520d8c4bc85b7168926263ae875b0b6e32321e7c59524ee240485485b712760bec2de83cf182525ae35c8a54911b1f6c29185110b4625ac446875b0eba16dc64689758ca25652446c8750b6e14442d1859512ea14442d185bd0b8a4e7450f888d15bd25d652a86b90d7e1b042e285bd143e319456f8b93088a32324b5c5110b46236e2db85bd191d21d62d785a310e922d61d889c8911b273cb7448838c9a58c23edc5a30b5e1f6c43ac511108b16f42db8c908fb71d542d185110e5a16b439985b70b7a30fc50f86a5252a240485485c1079e31946098f6d07420f045c986210b8a32342228ade8f5f5cc48a4444584ae11121e7c7af15be0f3c9668b928f5f061ca958f6d17251d16b3085348e030f0489790c507051b6e3b9877121591b36047817a8c8b00d4078911089ab0e9444144418a3225aa15fc11b03b205f2114c051043e1632048c75d0eb6024410082292bf2326a114c75b0eba024410083d304521b3418587530dfe2d249358909121a218c3fc844125a22e5c46082e7041a0afc1034441830e0242114c3ad16910246185875d0eb61d4c49f8ae30db61c0457f809107560e6c3228751138902463ad870115fe1b6c9688a9d0d821d74571893f0d9a1d5422087050dfe1ebc3a28a8b0c8a1a9c935828911820b9c972890912024514077809110b6218c15490d517d608ac114824909aa213488447018eb61b6c3ae8ae3127e1d54220830b0ea61cfc1da89c48db71d743ad8ae3127e1d542208a492a691b363ae875b0d9a08041e2912d172d1b363aa875d0eb611041e28a9d25a23cb43ae875b15c606b43864645955e08045ed400784be4e2440c80c3000e002442244458d9e4c1c22280d907ba0b8c149828f13ea00c40a495748c4f09e4198459b88da137c9d944e38d5a4292220cafd0402326221fd1f32892554220bc4852e1a166c88a40958a2225aa01ec5b30b7216d401e87b72aa602542fc86cd2722573c87483bb082e2b4454b8ab92d662b6c2cc891b09662a9a20bc6cd2b9e17e43b685b90b661b6c20b88b515cd105e2dc85b32aa61b34ae785f90db62a648748abb051a4e441dd926d0b320e8448d8aa906061fac5728733150a1f0c48687f91212216c20b4095807a554c3b685b50b72025436990f12912538c87483bb153a275c14687eb0fd22bf457f859907421ccc3e1891b12122434557885b0ff20c0c545841785ce1a9c15483fd044e0dae1b18334812b300c56b403d807a16cc2db8c9d0b722c0410089d70fb60ef404a8cc10b32246c5f982730fde2c040a7828509660aae6a982af1a6909ce0a781458ee65aaa04ac7db007a16cc2db8c9d0b722c0410089d7029e1dcc2da8c8314d20ac43a480950d921fb43098cb9028a2fcc1628b60828b0c0c1b883b704e60d7204ac5b70fb600f42d98c9d0b722c0410089d7197e05143a48773012909ce198819584e256020a2c30317e657fc5b040958b6e1ed42d98c9d050a495a01ec7db007a16dc2da91a30b722b741588095032a08046088b43190e1ed414295ff0289065635687ed23e105162598bd6812b080460883bd029e28743b88c890b32246c5eb84410caa02540bb8a2b0406051404485712ad502561d09571178e025448687010f8505161de891b17ae0c0c1d08771020203fcaea8c7d1312242448688630ff20afc1738b42807b1f6c2db85b50b7216cc01e4063a9be0234670403d850a1b6c57482ab050a1b6c5748655032a10fc3b886cf2b0a138c4ba8089028a054c624859704e62d3417380631be641447b7888d007a04ec3ba89b30fda413c41a902d194621d4448826f06d6191432484171719018e14286db15d22d3431382e70caa10fc3b886cf2b0a25d40448145088a236c6f1903f00c622341fd8255140600c426f86e51456029c10148db95d21954044814511b61f343f789b3145615e40ba48db8caa236a4bac5032831236e5748089028a3dc4467c2af1e5d223614286db15d22d3431382e70caa10fc3b886cf2b0a1fbc356803d0dee137c281808902a605149df888d0f9a3bcc7b588571d39223677b8f6f1d46215e09d90df29bd189e1d4839f17be40ec60c403d8caa111421f87710d9e561431a86270c9a1bac01e8c97019e03542c4808913ea298232ac2510caa57c2139c77104e60a1436d84e3032a111421f885704aa57c437791550079215e3b8827309c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa34997919c930711bc0b8872701fa035c10c42598f721c9c34a868b0f76302c55e84eb01af07dc07e9129132a44ca064c7b90f6e1c9c38d86950d161eec06b8adf184616e42da8ac71822053c27284eb019210f41ad836101fa319a06bc0d71c6203248ca853d0266260c0fa81f103ee352c6b78d0b023604f4419881b04b216d42c094df1cba06c4673425981ae38c40648133130607d46a591950a7a07c46b7811b027a20bc41d81f71a16024c0be41338f721edc5ed40c98f721edc34a868b09d607dc07e8a6b21821c9438d80c881af1edc393871b0d2a1a2c34187130776096427284eb01fa035c8b881f306b60d840b78275132a050c4c8813308d610f472c8e61043e38f487093011b76180c64b40d78d2a1a2c12c84eb189603f427283bb0f721edc393871b0f6a29ac21e8b0715e6166472e80d706b60d84633c16f1329035e3dc87b714d6153c72c80d7036635bc1bf9310989707a40f18d4b01ae35ba12cc7b90f6e09644c18bdb8b725b6a4c1c7b90f6e2f6a12cd1950e361c9c1dd8e370f721edc39286970d1644a40a7913302de15842ad827508de050c4d7953701fa37b416f82591a160ae430e89832b392f6e2b58adc89db117c2764bd58d021a44262481f8bc2366a268c4d10282207c42740af81e61fcc4008815101a537c27a80ae97a3407c12f902e979f07d49fe49e9861627a246fc73307560d9446f9484800f0adc0034b97839625de5cb81e112ed2e5e76881e71e95127e22c84cf093d200e87d821902e21e9a056d6bd015912a60af8802894712a45cb8ebd09463ada5cbc4a5094e4222254d0851d7212a4849498b89a6133c78547d18fce1cfc3b085af0fa219fc3ef45c78b8e487c4c54b8d8da6110a309c7410c2528463f58a1096bf1d442fc877127b52d7639d91528a8f05bc085854692630a2c4984b5b87da481a380c6b90e012d663539712949b01345264b4f844208e25a4c0250292036a5a3c037286d2cf630893bd29452cde083847329f9204e4518812965718447f94b1d823a54a258bc113294d1b569da93fc85b74b44185829107be1db436a836105b60b8c07f9489293d21fe17d839d0e7621fa453c3bd073a229a586c6d709c92ba657485b70b7a2d12574cb570b662d3256fcc190b66308a557c0ff01112ab6027805106ad2aa602882770111088e111823e8cdb0bec1d1866c95132fa42d98bde9197174c46590be94ef0a8c53ac6030e9529ae53585c50b7e16e46494a6b94d629b657985b315d129ae2de85b715bd294e3b28a5294d30a8c1044a618bca178c8484a53abce1e8a524c6870cfe34f251ac5c30b7e31ba517ca0315ba16ec5744a038b8a17042de8ad09393468c71349698b8216dc2e28ad29237180c231930285a30b44907869a9223064cb3348eb8c6a220e3aa96b68f8f4d9c7f991d88e971f1c5ae888316561d2c2ce8599166e48a45a7474b8e962d7c1d083c10b7a2d1c475891310f21fd4529891091d71d2c5af85b7229e2d3c5ac85c108822cf2441c74b11062d7a45dc4d512251f1e3a58b5f0f8e1d2c5af85bd168e16a4b0d85c5151122de24b849900610c1e183823a8e97280c3f4874b165622ec45b8b1d060a4ac41d88295263d22de5ae83ab116e2c344758a890786083c5ae8a031b82244444383ff06ca2922475c74b1656061c3a592c5165522ee3a589c8916f1d2c59586d521d11d2e45d874b140622dc5a79383145e2a2245dc3bd11751d2e601874a916f22dc501474b94062a243a588b7169d1d2e3a585bf168d1d2e47589692aa62c34146874b2d662d7439987c31236240458e90ef146a05dcabc474b873a0e8458e874b16b928be51787e916b928fe9b88382945f0efc107859511d625a439983a10b3228bc4888b4f110e28fc1ff836512862c72524c7eb16b528be2cc8513169d244643c87f512221f0a50ac75106e21e92501c76d22fd27261ea8b2a92eb0ed49d649118b3a166459b8b4f23164f0c0bb89111655257617d839d070124ee24b8a2e91d74de45ad48bbaaa62c3245bc7e926f22d745ad859907421ccc3e1890100ea300c544488d86e25a72441c9690b8a2a241e985b713ee2d3a43ac3d529a11f1e2db8b4e8f5f42c4940838285d30bec174475f844e0d8c198470592025cd2335c6d105220f4412b92d112ba54bc04f82e280230044124452784fa0a0c19a44e989d21be21e7c7c70b460f3c2ca85af24021c143af8cb7111a308c2d68c530d4a5cd4483890121de19ac5f488c90a46149c3968717110632c443a8cab0f5e32d432d95948f5f1ccc3d748758e7221d4b738cb49107168c1e785950b5e4804382875f196e223461185ad18a61a94b9a8907120243bc3358be91192148c29385110e3e1cb438b888319561ce443a87ef196a36c42b291490d9e421c31a86030c5e3fcc80b466b91920e84396850b0e760beca43893b0cd655545d38cab077632c4a939035196922d60d981a7139122363e392cd079e16bc2d18cb7148e2e9c4e7915f0b2a2bccb668b568f8f16cc3afc705079e168c2d792010a22142c2d685951892324c6518a330d4a1d7c5ef873b0f8e30644e7888d1176242cb86488d890a160c2dc817722762ba23e3c73b05f60e943e3890711d617d401e475f8a220f3c2d18c930b5a312424285af19461a9451992010a2a145c28585950ebe) (ReplayFast.packedGroup 6 0x148c2948bd50e5d130e31d84c286530ca49334cf78a2653e267ac0990175123e24780a899e71a0434884c0865f0fb47dc43079fda0c1c19743e38e561ca41f14cf1ab2200541f8905a99df021c9c744a99fca36042548d1499bf05cc66f4ceb856a0ae476d4ce98a26545c914966499c7250ca1748e99342338a131c73711d2098a673c46f08a1130e29284c28f0711d421547818f021bfc3c14ce58be617d465c4ce38e9a5bbc0184ce1a97252dc0d043a594fe0e945474cdfa85a15ea66dc0311342104a66cc5990b3a313a66bd0e9077120760ae881c99ab09ec1bd499d804e2672669c6b12825331611c93551989333e014954e895712ac6af874a999b003c66c8de11bea29dc6d549378e3224da4cec02b03410f8e093899c81f7554c3b68ccd01f6025c1f19330848f151408d8246999b538ca244ccb83aa3b02664cadb15ae2b645538dff15a9331e0538030998b17f43974cbf823604d2425c0fd02d2212a64dd4df261a3a12642c81529bd08f62a0823c990700dca1a461b813e07f40d0432d8ea219fc345832d0c35082615e8208990337ec6fc872e98f30c0cb4f4aaf809a2aba636c051011131a67e0903f07ea40ba633c1dd18d1312e7c78eeb03b23d9a50ac76714292ed62ef90508bd717ac8284a8984f209fc19a4a75a05e3f041f790428c9f11dc20481670c9e113250cc90f0e724bf2068c0d1021d270e17289c2940f1b44ac249c3a42226be1fb83f31f9d260e02680a104422682230c15d08c1028e14980a305b92246181833490e70a7c53a4139822604e240fc2b90411112e931844b0823104429c43e387c6037a3ffc2a1168d1c4e15091c088c305840aa8f6084b3055c0b28f1682673ff41fb907a81af012c43940cf90461182064c6af230d000600080c90bca34b2064c00101ae032470b80cf0bc6179472c846f0f3e05cc2728d4b03a21c6a067c001019e179470340cf8002032470b87b90f6e1a5434582590bca04cc8ca8a6b09d645c406787ff036a06b438947ff8f721edc3938e1b1fda0c643ed47138bca178c72c87270f761ed40db8c4b18da0bda12cc00101ae14f40ae85e30bca39642a78d4b162e044c9a1400181ae032470b87b90f6e1c9c3da8d97103e17746cf82590e2600040798cd3035606d44e18d571a2e361c7f68d8312ce0c64410882d0fb614f42a788e51a751f6e3ed8a888e271c4c69d84e50f3e319a389c1551a2d09660648d970bba367c40f80d70f721edc3da81c30b8a16e45358259196e153c69d81dd1aae06b46c383a716ad00066cb86950d161ffc3898d3b0a9e13948ca879b09d616b42948fe71b1e000487f8cd28e271ffc6cb889108be1c4a448c5431a2d1ffe2378a071a2e139469d871b02e6360c135826f1afe1bb46d1471ba9fe15ea324c8e525b60192272c46f0a9e10f60b6857a81af032406b81331b2e17746cf41338bca177c72e40d78d2a1a2c27280d70e361c943dc87b7139215840b697230266032470b87b5087a365c7258983135e1ffc44886491432270c7034a1984d609bc6f686ed1cc122463db87270f6a039407a80ef011237b46738279138606d419892ed1c351ffe0ae8d2c8c93012c3db87b50ffe22443f787750f361e7c7308e070c920fbc30f8e31069e374a4d7c0371a59260e22b85291c7910f606b871b0e4a1a5434584e50f721edc4e4856102da5c8c29e81330192385c2f28d93099e10f44d78a1913062ed4633cd8302be345a5dac7b70f6a270a50cc7b70f6a1fbc503c79b0f3e368c1378d829307133c2f28982935f1c9c3dd87b501ca03cc07c808919a635fc13f8279036a35e41988d17176a361a4c1c45900961fcc44c92970e2714a46c7443d8f721edc50385b7143104ce0648e17087a035e34a868b09ca1c9438d85572329032639286950d161c4c06b8133019214dc23584e52329032606b80c90266260c3dc87b70e4a1a5434586830e261ed43f786f70ca2272427290ad0a6d260e3db871b0d2a1a2c38987b50fde1bb43d488d9009a13ac8ca443d8f6e1ed42bb87ee8267032406b87b90f6e1c9c38d86950d1629ac4e484eb2de207dc0f993770f3e0d6a064c0c9087a035c3dc87b70d2a1a2c2f08a6b139239b427284eb2de205c4294805301fa07bc0f98d351c8e349c0448d751aa6096c023815509da06c467740d78192035c4c187b70f6a1fbc38680d703664c442b78e1e81af26bc06b87bb0f6a04ca4d7c14f135e0e6c38d87250ac2156c23780d72e461c9c3dd87b518ce4bb4b4f827b145604ce45781330f7225a2633c39b0e4e3fb49764c4b8f6e1a2c34187b50fde30963cd86f6935f1c6c39285610ab611bcb9180c90f6e1c9c34586830f761ed46128c4b18ce1fbc3cf879b0dee26bc636c279066a0ee2633c5dd1c45312e29e81b3034e348c6a1946b1ac530960648983abbe10f62ee8e7481af1a5434584e5087a13ac61289830e4e035a612c7250e3605a40b8855a93071a543458c2484b31ee43db87bb184616e456340c98f721a5434580c90b7a16dc4c1825902d2053c4b48c25a9de13aa4c1c7b90f6e1a5434587bb14d627249ce917109d62e4c0fb8c2484b303242e085b70b8a08343dc87250e361a5434585610ab605c42378259130613ac4b48e6518960f047184c4b8f6a1ee48fc87b70d161a0c1dd83dd0fde2e2c1d0879b0d82)) (q (ReplayFast.packedGroup 6 0x1a2416584ee84a30944a5246858d0a1a343794e038b4259e266dc9a919b5374e6e9916a8823307485684109c033e1c0ee8f5a9bef373c7c481e91e9525a655689689beb039c8c641c7838e4cca6f9c25908c23c92135c26104d640726f8c0352222209cbc8957c9bdf1d0c9fa830b1bdd2f56007841517a937be4e783989bdb09ec1ab4de984f608e2530ca611bd137ae74a85ed1d7129865308dd09bd329847fc4de7873e51126efc65f0cba02226eec22129d91ba604780931cf90e369d6838d052e049c01846dfa41e1ba436f93529baf178c7c74d138d0a1a3437b43a38746344a129c0972892094c018448f8526123a6c1c6af1b05375627e86c9298e47f2696c7671a5a1e9a554c47715511e5e1818fec8f171e5c3c5872e9ba71a1c34786f69ba317847fa412d82c204b26e7c1dd03c63d72312c1150c4a55f26e5cf63004e52d26dccf8f1dd6077c7f1432f9b723f441978fc29b931e1c3c9816b29a90e96b8b903f07d6410a15fc2bf2582526a1d1c3a507460ebc5624dc7863a4b7256fd39d15bd31a6a0b8b4f29c12546b348c6912a1371638f853085fb144c17e4dbf84ae0d5a6b8c75127b5240e3538d7085bb1a1c16e41bd920606f26decd491b7d16460c485909b6b2b1c1cf8a909b670a7c7d444e387522cc20dec4e30379201640296ae8bcf179cb9b4db19b6236ca609c74324d122fe35c87078d4e4c921bcc28f2d9106f63838a1b03790dde1bc8376837b36d43838db30fde304c6df8db3037a36f445785c5117d370638b871f0f4536fe6df85e30bca423a6dfcff70bc23fc26dec6eb2b2936d66a487071b6206f491d8a2e8a0b141c2828088946b021499c41bd8f7206240de90d912371b746da426984d2246a517ca35145d36ee9a58c149b7336e41f483e71f6d36e681583f31f75179e9028ff90bce3fd26dbc743251535262ed85df0bba3fba383cd490e0d36d63728107277d35268b78a6a908b089c01f47078e0e211465185b31a9136c62ed85df1ff11c1e3838c131b620eb49ce8b309b673fec2f190949b631c1c1d08c13a0ea178c7ec47078b321c1c60985bd184534f61d68b288e0f16742cc870718a60e846d887ef27ae32ac4878d3d246e2fa269eca4511430bac5ab47079b6634f438383c1074216742cc85bd17b230fc17d873b27ae19cc645875b0d3e3234450867d172536ce3f783a11b6341dc2f48fdc9a7b29ac0dd929102ee06143968d6713425a7c11a8d3c8d371b7434d44d989ea13626c7cd8f070536b6342868d0df136ae00784151b86376cbb7857f28e536a61e290151ed933c618d829f1629005600a8cf11f95368e35994129b3f4edc62a47e1877e1f826cec3dd06ad345e3aa83c105f6598c85840dd82020372667c17323311a6e372869a998f2674667811d198d2e0e68b8b829b3711f423c86f69b33359487f8d978d9213ba6c9c47d08f21bea6c8c00f08c6115c7284d8f90f621b4aaf496b8eb625aa46ec48511b9363617982f50111362e1e083c51529362688b879b1b01360e9bf86f69b031abcafd4d7ba1de35e61de967a86ef0ddc0444d718d3e1d2a336c6a30cd90bae48482eb2df101ae026806a9ab705c484c4a738e321d445394d579ab63b9a665c1e11dc52e5e0a58d1083b72e5c0ed81df1d9d2e5e76b81e51ea507360e68ee51ebe07647c541cd972e3b540e68f50972f071c0e28eca92ef2e5c4bb81d1199527aeb1489ea9a632af42da8ab8839f073c6ab81e31b15349e6988d269adf146486b496993ea0d6a2b5c56b12d22b72423c72d108d290e0fb8a4289373b1c24d4b9782ee2e5a6b6c7b12b61286634f8a18946b171451a4453808a114a6b5c3c52791359e1d09520971b07e4b5d413982aa04e2033c7a100cd12462488b8c84b3057412c4b3d84fa2cf26b2c6c92d0d1fc639587f0808311e40204129806e04a24dcc72d1371047e077811e9ac71cec96c451f8f72147a6afd04303c63e526aecf111ff6071c7d141cf8396075c6b340779dea01dc76281cf1db9356e0e881d51d990826104904297b725a45ed424d849a0d72034c3c300d1356669a8a5b1aa53546b9d85dd0bbe3fd234ac68b0d2a13ba6a7c1fb14eb08c453a4d4b9a9617042db8b8a9a972e9c2da8b90857f024c15f4d49908a32da6a3c699044a26a2684cd091e213516a56840911cd350e02980311342102429c4d3f8e9a497a69ed1b70b7a5d7269dc5fb0bf21a443449208916f22dc2c74d39956a29f45598aa516b22a4a183c3070481346e68d8f8f03ba3d9a69bc10124a1346e0e58d1a817743fc73c80ba9a6307540e88ece9a5f040ca75498b9316422a696c71906b903b607680f91df134ae3d089c28c8b11743224d279ece079c7754d259df207ac8214d2385a241f268ec1ad138503ce07880f32095038e0fe80e29a3707447a94d1993be5a7a68bc59d0b2e2e92192c3250771344e5598a7d074e2a92686cd0d20a5344638a872b0e5226da65dccbb1c05343e0ab81631ee5343680e861f2091001e07580069a173ba47c681d91ec934269998ebc9a0b27fc2cb8a4098d3165c5aa4b83970a16645c142cd859a43424e1c9c318d1340e039806f0af533fe0e38f069897312c67f8ed7039a3d4a680d6df20a533fe0e381c51d9d01ae07f806a99fb3c9c1fc8f3499f720747974cf98cb20222261c4c30a56) (q (ReplayFast.packedGroup 6 0x18ec02a80b100061e7ca2c40038162000ca2c4043874e092a001c043000606c40cb8055237a02c403885f70bfa08ec03541978d021c5402187d300860154349872b0006069c1cb82cb0162279c0d88bd5001e10540cb8fed2ea6510c4d189bf12a60e9c6f2419780aa1a2434087a10de502c631d8003032e1c7438a841902e202c43788040816312ac00180b10bfa1cac7f685f7036208fc1c5841907c61e6c6668873125e2ef21f1c4ab01621cac7f6838b0d021c543e983e2883312ac20c81968957000c0cb810b01621a0438a805508f21e7c1bb87d30955065e31d80b10716000c02a81710e3a1a24395871503620b2c2628fed2ea6510c84c8a43032e1f942b787da898b000c2bb88d885971a243408c25000606c416585fd0d0217dc3958fed047e033c38a87d317790b2e3cf87a11b2a01aa067c72b1fda2f5400784151bc234846d78cdd1bca33c46fe40b18c76010e0d98003800651640214061801e36bc3018e2480870b2c02186f100c224bc02a80430f36003c20a943b00060b2c030946f0aee15e41c585f90bf63074683975328861cac19a8d8d177a361469080b1002613b46414043800601843958fed05964c8438e871500061e943778593009a13ec030800f082a510c4d38829134633cc00784150d221a042628043019d20a6165871d0e2a000c3d286ef09ea398a2c9c2cb0e2a000c03086810fa62994255c38b07c5066e1c58bbc80070dc4001863a80d7003c2fb8e291cee33b453b8dc280070b2c13f80550f4205cc3cf80610e3a1a2439586810e2a12ac2bb806b0b26168c0db86f3033604340018e3705ee0f747448ce089570b2c02a817326420184340879f04fe1e8400784150d22504441484c508f2000c52682f71d1212aa414c68100aa1e7c3d0868909761bca2c9cf63003a066a255c6810e2a1f4c00784150bee38a46998dc30afe2ee418e8bec819f06ac06743e3977a38a2165c055059601843cf9754859701846be8da480c318ec38e871500c212ac16586ef0de21e92165c5930fd61a440d68055095615bc414924f00e201fc2d6968905961a4439496150bfa17ec53580d501b20f8c5a480309053164c3e6805509561a443949615035a15bc03086930e560cd41dc8399139229ac71182cb01aa36822c9c061132512ae030871d0e2a12ac3d287eb00aa15bc3488729035a164c69d89c88953003c20a8115103a12a2276c15d02c6347a255c0550f3613b40d684aa89db1a2434097530df112ae03080550f3612ac2fc85fb0ade307468380cf801e36947318dc31a6635cc7068267019e51f2255c06100aa1e6c4c94061835a018207cc00f082a17dc728406180aa1e8466281730f3e1c742fc85fb0e2a03e423c80030ade475460e88291b2206d42558041009e0184134c2691b4912ae8ea800f082a17dc66884ab04d334cc40e8d7281f301543d08cc50f3e17e42fd856f183a20a40da80f91cae4754007803b1b4a398c6998d7319da057427640f9905201543d0879f0eea003c01d84150bee03e42558dc31cee08441344d079a0e38b40594d77999a21cc1fb800f0bee35da662c71d0e521c8c2fb871504f60cac6624873801e17dc66e8daf10e638926becdf907ee38a2668c0131afa03c46684d95801e105434085fd04f64a9207cc0131b2a03e46be4bbda5d245845de4d07809601146834e578e3a1c8c0288e2d068a34426d0c1ff07c535de6bb8d8519a229dc6d04e538d5a4fc2728c57f2ee21d2a726c6890d02393437a4e4f80e601c4b7e427784ee0d72726c8590df136e6289927f1c752f464d0853483a709ac5e841c99b72074c0e48ed69c9712ec7784e498df64e5c37c4e478df21bec362866694a74a3c23b8532940f1dcc1ae45598e22281a180c7650ab215d42ad805314a60c02722c75525ee1dfa721c03700763cfa4bec97d10f939062e085b718e51346268904a90cb21344324deb9bd63aea268d0491df2411c2688f949c7b1a1c8ee4e1f8d92224c37c4ba9996a16d4643451d8eca15bc70f44618a2214e2189ce3d1751096612c8460824f147418981269be700c44dd96c49383156402989c08aeb1c4438b855a8a9315342a4446188c237cc0ad8f148ae715d42b9808899f32c8c2db8b1a8caf195c67c4e3f9c7e3c840b08fd69c7f05940ae8f389b673a3c6d98fb89c7b178c2f08fd49c77144c29a4d499c7a352471d4e3d89e236f43e685e11fad38ee7f887cd1fa913262648fc29c7330bc1de8bae9c671d541b282fb078258ac9b74aad80e201bc1bd8aac9c6321e44ae4e2f85161eccab34e2782924c2252bc6ab14ad388e02680531b2d38862fa86bd14b9090e1219540882f05dc20b4e1f8e861ea270ec6a71c370b9c14482a88ec71a9c85e46598e8626849fa447189ce11c434242518ec619641284a078e3e14da222c771140e111252ac6c114a9386635f8a549c2f1d54afa4451a20e114270ac2352a45098e17d8262919b1cdc4664def8e9a58c2359c6b31bdd384e28585348d9f1b3ca9f4def88521d34a09419987a60c2c0cc8def0ece38da4fbc499092e107c018419d833a501c4fb4e09a0ee15047bb4989888a2622703c90f0f821a9c3a54b5f8f72144c5af4e058c6a1e0242fc29105ed130634284c0832f1ca438e819686230a54188822489df37bc395885e832f1cac0cb959e8597) (ReplayFast.packedGroup 6 0x2ff41e58c45131a08cc3ca8bc28467311c62287330bfe2ff41d083bd051a0c5459989610d4e4b94460890912022434b6582ef10b643bc3fc880d055235e41fe884304ce0bfc11943cb970227141e58c4893a71b0443e8bc710c624648a782c11682310a4e2c9ed142127061df83c317fa3cb45c049b9860613ea4dbd4e3189227b40c49323081e565c29089890b522e0462383cb8d820f2c0078b3293631d943a189998a2213b23afc90d0ff2242442d82a90ebe0ff219bc6c50c9a5a42122c2b7048a0cdc4aa49938d4e1f024a5d58713ad1b6e1b28e448a4b119422c845f209a412482386db0a49005e67580169287056c089934492631ccc9fd491b88fa1a14b7848f5a99a41ba471c6c909d509a65c38bcb18b2544459d40bb84d202ea468c19506b9110e4d48443006122f635386a5166921cea9681ad2589105e1d88751060a1a244e2850b082d216642f863a85af487416b82d0908f34dc6934549820248ba001c0030a91196600186588f17000c3c546df80061b7a420c0031b9120a600189d886f3000c1bc469b80061a6a40ec0031ae11fc6001940e8fbf000c48d47d38006331a3d2c00329a91cbe0018d228e57000c671432d80060cb2051c00301450b4600182d08dab000c36a472980064efa167c003059d12ce00184b281bb000c06e472380064d2a1edc00307b5175e00185d68e3b000cb8d471580062882382c0032ad11bf600189fa8def000c8b940a78006029a349c00322050b5600182d48d23000c9d446898006252a04dc00301351a06001948c824b000c092463f8006532231dc0032811154e00185528bfb000c37e45fb8006442a2fcc003128517de00193f48a4b000c2924593800639522bfc00320f913ee00188f489db000c39743d787ae2eba26cc0032a69131635386a5167512ae0a689c089531d4411a8a0e80eb0e8403a448380064b0a228c6870d1e1bca20cc4230475103e014802f092e26621f9c6ab0ded0d9e3ab83670c7e1df21f1c30306b90e2e39d8739178901d603a870486a70f0455e4331800636ea184ce01039607447a640bb817637dc0e88f4e850b1d547d6426983ae37da129c25303c6075c0f58ed084a7094c6658f8884a7072c0ea8ed28497000c1a941c98776072211fc39d1c65066e2078450832f0134129414b9baa1bea07cc48309b1033e39689ea807716b401d40bb8396373a031c0e700c502ce28a8db6815f0e7468b406b8e3e211a030c045015d015601796f680770c244dc40138e8e334a007c6a71261000e31d800f00261ca438e8055000601ccb9193768027003c0018e4f00a60144027871d0e5217dc2fc97231a0635345148a23144a18dca2f88bc801f16bc01d800f00c201ac0d981a7071602ccba980bb002502ce98b8e57148650fc4e9406b87c600ee2d7803b0e5617dc030806b032e3334b4f819b10e501ae01d8061001e1cac2fb85fd2de65a7c03586eb273e066c067406b80761cac03085fd0bee5bccb4f8003001e1c7439487151c9a069cacf84c480c306c4007403b8366003e2d78061001e02cc1f1838b007601acba980bb8de22f54198406b8166003c20c403b87c6004eba9806a801f02cc1f1800f082a1c7434486910e521cac2fb975301760cd4b0a80130f9a1f7c142857f2ede16dc5f0401381665d4c39580bb066a0f8c00186890bf217f41dc87f111c6004c87487ee8027003c01d8da51cee376c6d5801309da118c4209120817702ccba9806107c6000c38e872b035a092c72b91d501760edcad3836081771c7434487e50006003c3f78da51cee376c0098463009209a2030c0b30e3a1a24348872b0bee1a042fc85fd0e2a53b408281b52d3e0e2c0d580f92886018437884bb0fbe1f4c87f805508f25a246cc80bb171215c465d82031b1a34e2030c5af016617dc2fe94ed036a0f8c0d58003001e105477780f907161cacb4f8bbd28861cacb4f85f71b0a36bc6908d6100c237f400982671362207207cc0b3036a1062059c5f707e602cc07c81971aed03e6059975501660fcc0cb868101661a241f986f7097643fc083872b2d3e06ac1c580030d2217e4a168e4b1b3202ec02a914b0ae22e245de8cbb1a421c6c6a040b381f2052c0da8cd1035a1a0434483f30dee000c2fb85fd1fe6493c11f8dd9010e01fc18a80550b5a33bc284853d099a12ac6c880b309f613b425444ab8e3a1c8c25544fb801e00ec6c880b30fe6320c44c884f1a5103e607c87cd00061fbc0a586890e560cd466b44ab97122e5a254cd55095234520a5c0f90f9a000c38e87ef2c260d040d681b50d021a241f986f700061c7439487231a22052c2b0805508f2492a1f9c0030bee17e41f9827d0cce11f402a43f387e65d54395969f000650a21f9c0f90bf2003c20a872b0e2a1f34ba6805526520cd4001868919ae1fba07cc6890d0212ac07c86f50e2a000c38e87290e5621646408e2907e6383207cc4fb036a03e44c944fb8956000c34887290e562164b9f852704fa58540da84c58d121c743ef976f2ee233e2255ce630bca3692198c003001e105439585f706622ef40308de51b3e37f220cd75300061cacb4f8ccf00a90f8e00188d100a90b2e086847913b5065e39585f70bfa065c11f424b84fe1c74394872b0e461c541a092eb136d03e666280f8832f36547f640b19a0a16642ce89f08007)))) (q (q (ReplayFast.packedGroup 6 0x3f040198f7102963a9424e9049038612dc8238457080e08247ca811b026a48f44174209807200cc7b8815904b6070c0f78ef901ce114c26b903c8017052c752849d209200e412d816301de179482584b70016411a0a5c49d209200e425d84bf2096411c0a582091f81052e82484070072070c0198f7102b208740a580ed03de091c7ca421d899e4122104c16301ee052e12d800a807340bc1048fc10072412c07b8283043a052c03f80870106265480e804904b617ac0d58cfb1f2900e68178283043a052c1048fc104f6401c01c807f010e020c4ca901d0092096c1f390471a0210247788e4b093a12f4b4690510b3e1b2ca198ef901d2118c95a819b080a106c2f48849209a1ff42a781571ee1118e82990491a1a101c32388d308351026817821d07ce08247e081c3099a09ec1418d01208e052c803803900fe021c0418995203a0124829825b222e33d450790ff1f2a3be49868819111e227440094970c96055c0b290490eea3dc4272904c87cf2cdc36484b88297414c233846308ba412c8239049166e10240a5421da05e08247e0828320a6178c82683e708c6411c10e85290371087610e82091f8207ec4f88f7087cf070c12d902f00fe021c0418995203a012413d9007007208247e08ea501de08741f383bb22221ff4413883f1016129c7ca81fb0a4b3dc42a18f2e894f3a9404794471e5e045471a93df02f50f9e7e0815706823dc210ec2091f823a9413d9007007201fc0438083132a407410e828320a6096c0e1904307ce3be42368f7103f23e542f1904d0a4a27ac253452588ce118c22e904b208e412426f84090a9e5332253c3e71df203bc80e80490fe6047c403849d0bca0924825859b1a1911b60e188ce87cf03bc80e808d2942206442693ba841301fc0438083132a407413d81c307ce07bc0d181f1034a3be475285c704110f9e0e980331ee2070c7ca83e7035e06cc7978ea520a20554047858102fa20f4418930e87cf00cc7b8827b200e070c81f8dc71e5d074e0198f7102263cba02fcf2f08aa11e4239846d209a411c8248161080e135c29f938480af3e546af858102f900ce797803702d237ec42580571df200cc0fa90c127960394081834120963a94817815f00be3e540d39051069e0d2c98a81d3101a1494400405f90963be40f0805e83db40fc0d9905080bf05a4425803303ea43049e5904b00be3cbc0818ea501ca3be498693331032129c412905114ca288202fc4d31df100ce4258ef920863cbc05e8809038607b40a78f95022a024c560903f06fe0f9c53b817b205e017c41e883f068a213440d901d05b200cc15e91590b762dca560cf95012604540e18217035e06cc752905101ce5c642c0904b02fa20f441f88251036203c9ba8c9b21964134266849d2d1120268218f2f02d208649e580e50206412c752808d10123e5408a81df14ee40fc0d9971920a129de0ef837f07ce05ec817883f068a206ca50901c9013023405e9043034e0694828903f262a0f9c404902f102a0d1480e8d252941035e13780d694cb259c9b649ed9f2a045481f8ea514ca2094abe8967062a40bc1d193ad13d92996406883d0d99283e07780e9141d290e3a88002944706ac7ca4a21836640fa507cea521fe3be24fdc1a31d49250e7b88541128527c6797820f055d27b681f8315063a37a480349eb82ba3cba25ccdfb020e12e423989db8e521aac9ad4991850626424ecc28104fa401c141902f02c6024c797831b0b2e18924e9c1470ee615c42ad44718a0211c22b5cbdb0ad5270674a85e31d7526de4db85bd188926de2db85c10b8a313c61c8c2b1599041608293ee8b5715bc560452d8a5a18fa061c815100e16ac061442f86fe10ba366cde70d990186046803500c126ae8fa87a486d3190c1b483fe8ec71eb43b143af875e174a42ec6a713262174154498d809e478a460c6c721d11f461d4951122da174a3cac237007d1c16234968a8ce71d9438242ff87820bfa1ecc64d1f4e505c42943cb876a5a3a17fc0af0ac60bec1ce87371c2619ca160c5bd012108ce634941704f25802048c2c1189202442e28aca81230b04624809104665a4c623423384660bfc62287552a922ff42db8c3f185a26dc2ca8e19186508ce3de903b04650bfe2db8c3f06061c72160cc0301221d441608c47076e394a160c2c10f7a08cc44082c117fa02445658b3305160e841df8c4512c224042fc90ef215e0bfa160c0912b760ec43ca83d9159627045c096b30796311c3e88c448123274c623809118920b046018aca8583083c5e1873b1666554c5c0824387862302048cbc313a6311c39d83ab01222ff411982fb078216943ad8755188619f4622409193a6311c5e185c5159626ac5658b3321922404854890910c6216c966915f17022634143868f078a385c7b686c12a22311404882c1048631024d5c9ed030e457c4d585b7187d274e5e18bf113a65acc62449d393a645945fe49d3988a271611f88438bc602ba3e8c73311822cca1e5c2b110ea0f2c5fe4795841e56ec56543cb86fa08cc4c68b81077a0a3449787d11892274ca4383b7178508ce5fe8b81077a311c1d0823318821a7c1e58c45131a243c2e6890d18921fe4200820f18522b2a1e5c69f07420ef414694850b9a4aec4808c49178643bc2fc86c72b9e2b2c8d382ff8a2630fa119cc471702) (q (ReplayFast.packedGroup 6 0x40bc0ac812b00bf208441685bf027100e60be852f0255002e797800b209a009c7e080331285002e0138fc102e2002c9e5803920a2009c7e081b11d4a069c7ca8f2f036640fc02f902f12ce209c40788211072074c07986cc80bf009c7e0803920a206c40d981a700663dc40058f2f02aa43ec07285af13d900e60138fc102e2002c9e585dd2095009e9b585e3209a009c7ca8bb51e5e11e401c8ea501de00d400589eb041e083402f8ef9009a027c080844f209201847b881130a8a50844198117011205cc68e40618016009c7ca805f1df2027c2f1904d0202036c5da847902da006c127807b0b462e3202fcbb500723a940138f950bc64134005820f00be3dc4a49811d275e14f482484d729be2064447884f0811017e01c8ea5011a3cbc077820f00ca192441088150b76031201ccbb51446009e00589eb004e03dc07780e920963a9477c933107ce137c8238f2f21fe412424e9482804f178c826800b13d6083c6fd8f2f006e045404e8821104e20e42ef90510c32179477c904b009a040423c80dd09be412412e8ea5011e05f42d981170c9202240b68f70801700e47e0800b0bc64132005c0391f824dac01c805f1df2002c5268173205e29d4797805f1df200e47e081fd1f2a177c82880270b36127425d8ea505de0184406402780be3be408080791ee2002c0e18dfb209215144728a5b106a0c5418d8851200e505c1208239169e40741358027043609247058d0d0562182c34080de80f3017c77c80391f8207fc0058a750bc617940b5904d149a412a02fc05f1f2a00e47e08079035a2ed203cc0391f82017c7ca807903f63dc40c4818701d240fc04381ab1e5e3a940469167266e02b41cf83ad0b6a3082043c039029501e601c8fc100be3e542ef80790749017e01c8fc11e5e045430c805e81072064412809c80c3209402fc03902c63f0202bc157261d00e60198f710016070c01c904d02e2015c77c804d01fa29340a180892096412423a8545208e02fc451883711ca3cba02bc039209a00cc7b8800b00ae1514824805308de28aa02bc0bd00ae00e482681c300be11e423a846f09a1017e0058a2b00ae00cc7b88f950236070c029904909ae017c419813c80bf206c44f94df0282213c752904b07ce411a02bcf2f03de3be402b904b09a603b401c904d00663dc400581c302aa044c24f904900a611bca848ea52616537a02bc1f1208607bc77c8039209a05c40198f710016042c23c814318da0224824901d05b2151415e9125130d00e602b8f95042a00e202bc0331ee215040e1811b01960184417403983e2410c0f78ef900663dc42a0856300163cbc08985e12096042c02f808918da263480e82d9057a261a005c00b08da3dc2005c00b02763e52005c00b0072070c02b80c7010e3f0401980831ee1021e02b85ad1769020e1b1808300fe01c40438f2f0e3616b43a1856f1a8a104432b91a8826b112c1288410818f41340638f710066178c7e040c7a09a018401c811b038620bc09a406190464dd47974057801601fc04381c300ae3f040308ea5018e166c9b54163813a3cba063cfc11df217948258509099a537c40b83391e5d018601c80571f82101c5da40578072070c01981d31ee2018477c81f7026a20bc411883b00ae3a940d7903f12ce3cba02bd04300663dc40e98177011e015c21781ec80c300e40198f7102b2074c12d807f010e070c0308ea5026a37d44178833099a202c0638509219613cc825406180663dc40e181af207e3cbc18c92dc8017070c82482091f2a002c7e0803900663dc408d806102c63a940d89051105e20ec2c0821d03ee410c0d7817f06fe40fa0b1c0392092002c7e082091f2a00cc7b88159038e058c82841c7811e319a0b1c2091f2a023c01a80392092002c7e080331ee2046c0308833105e20ec0ac811701ce3be40fb9043085e288208bc04b04b6114c888406180663dc40e181348017070c043807f04b600e4824800b04123e542318ea5038e018477c80ef0096045c829827d200e114c077803502c64444413947d1e5d045e01c820d06c6096c22e8a7503fe1492030c0ef006a058c03081172095018622c8060822f012c28484cd261a206440081170835071e2318ea501de00d4104803902c63e54005904904b601fc04381c320a2091c77c85eb2096142426681c7261a20649b489d920a5091e2318ea504123e54047803902c641241238c671ee1091e01c820d06c6091a231c4631769101e106840688c7083401c840786c606d44e14209841200e4824813b1ee205640a58f710386068c0f78ea51df2135c2a28856841304ec82481ab1d4a101c7e0820908a7116c20dc457209a10262949046880f3a947b881c30a8a101c0fe8ef909ae537c40c8831162e3cba203c20d00720d8c53a413b80720d8c0198d4e8017002c09d80330295091e0ff8a748277002c828813b0bbe3f020a5cbb51f8104ee01c8f7102b241240e1814b1df2091c7ca854509ae04ec419881b29be27ea123c14b00164144824821d9df2024c01c8f7102b2319a0a5c0391ee205640059051093a41240e181f703de3e542a2811b027620bc41d85dd2096015c75283e7208e520c79740579f2a023c02b400ba092012c01c825b0386052c752803500163f040198f7102b2087482580f308b244441048833197e3e5210ec0390016) (ReplayFast.packedGroup 6 0x24a4496894107a22494af6892081631cec17d87550b4902362cc859d135a462c4d140218eaa0d948588f971ee608f41ff4007800e04ec00d801d0fb209ac3f7801f060600843b9817f053500860628a2c800f04ec00d801d0fb209ac3f7801f000e1d543ae8a290b6e175c51e401f80de013402781c32796312a003c01d0b6e0074181826b0fb21fbc058817f00a2013c1ae8363011a0084003801e82ff0c54037804f00e615ec29e8d590bf9001e135801d000e250451e961d018a28a2003c3a1009a0184028804f2a3a0ff41ff821102fe17a47bf8007204905fe1d0951d07fe1ccc87a8946803f279c00f40b1811a0074135871f0ee61dc42de80b0818b16f400e40b1803a28a449a8a250b6e1ccc50f915324fa0242046c01d0fb209ac3f783030042006c026804f0776076c71b8773078a0f0419c892d139a172419889d08043006c923869929e6006c9238053009a51fc00d9247052200743ec804d009e47e41e68d4b040608346b585b712c9007e9e389d08037007c00d85950042023405889e72326271c2cb89d10e9238ea058d1650043006c00f80212326023600e87d9011a064c0c3856a811b007c00e85c113950086058819313c216744e3401f82ee094400e83c1018a2f1c48c817f011a2ddc00e83c1229e008403882390fb204ec00f86eb136a297c4b6912b2a2a292a128c01b0b2a04ec0bf87d50dca0d7a0bfc01d02ee006c0bf83c100a601442e2859905fe003c35b86b904a24a7c51c8189127d094600e81770b82006c2ce85c50fb201343f782512666018217fc92103122592128c3a11ace0f04353828b250621f45e3885b121a0ab4a428227136e2254528417f878225cc9418bc71232453c18d40c587064a0c4a9408d911606b4497401b8036171400e401b80de01b400d820d034e094404681f104310236029804d009e05fc79e8f7920fe3c1404680e7022605542a284d726260312128c01b034a00741288189030e0eec02980510782274489285c9139909461e283c1124a3cb4496401b803a1f64128801b07760f1417f401b84a200743ec806f00da01c403983e31272064c20d840700360f9220dc13b00da01cc2d385871c461422203c053009a013c7bc907f1e0a151426b8935219e24ca128c01d0312061c12885b713a109460c481772a620eec1288bc7123200742db914f147201442e085bd1416453450f4251aa620eec00e85b704a10f8e2db801c84a34a0c4b2401d803a106a00fc05300a21bac318401d87c6300cb94806d0276014c026807308560074b848406803b01bc036801f003a08640d08251083d067e0cf842f073a2782217c3ab033d09ae3b3826a88571dac14d441f926a16cc49c441b88365cb4519441b881216cc5234409a47604ec0368073080f48a428443e7830e06621f1c76d07aa0bba1d2c3c113c10ce64cd83c112fd0cc60c4841f29e50bfe037806d00e201cca618925083e292437b83c1125909ae028804f04d50ac61448e20827704ec029804d1316139c17f8a0522f20ac217fc5bf0b660bfc499431b84ba298a177c30b1c6d0a6e2888a7082770a6c09d804d00a6139c02782ef142e0c6c499862312ee0cc44e58193141616644398d568663013c026805309ce24cc4bb801f003a0df40d0972b0b7e281218dc04d00a6139c177829b2e4a28142d982ffa706282a177c29b0b6a300c2e189392e5616ec49a429b82760a6c37187ee8537013402984e705362722158ca1d053616dc505429b8b4653140c4867a8277013402984e702761fa450e806f00da01c403985bb0b6a170c5198a472cee530a09dc5c10535008e2d78021004601cc1db866f027624dc98f429b8b5e1d24026805309ce1ab43f696930fae284c4d383b50eaa0bfc4e5426b86e20f8a12ec05300a21b1498341cd80a6013402781cc84a301340278976849f1afc38342498926162c0d39322848f48a428c87b90ade1d0c0a283330662193c2d18c12843b4e0494685330aae1d340b3421b9fc6072c7ce42099aca42b42d680c883ff089c19a4029804600a4016802f0532037a0fec5a92c8d07be26a88f3216507b631b924906c624aa0e9c75113be13b20e3d039037f178c7dc41a3949e2f220cfc9bf0742267a0bfcfdf03463aca0b1c16302fe2fd445290ba82ff067c5f2817f033e4e0c5f2419f82c6067c5fb81bf271a2ac20dfc19f17ee058c2e785cb17a647a45ee419f837e2dac3de819f1776058c1d083c10ba22ac41ee83b920d506fe0cf8bbb16b22c7a0b1c163156206fc5f285b70b6a074c5fb4163838e058c5fa41c7837e2f940e385b91561074ea718bd2838f300c3de87ee837f4e0c0bfcab10b4633dc2e18bd282c71fa42e28bf68023117430f8011086905661e383bf1811052e07e81090a061b2403f80811c9211242744141841e570a09ecfcf03963e5a09dd3f32d1e10aa09cc737075249e208bcfe319fe3e72060c09b018103ce5528ac313ae29fc55f8365118503b60dd81bf02060862072c33d0ab5037e3da86ad0df9031e3f3829a817f144c2fc40ad816e123a04ec74d0062108cb7a408785ce0a2442e40798aa6157a032c7111b89018603080650386188a030c06100cb3afc02782af1d9d01861078eea8067132c99f853a804f0ea41d58a8e8017009c7e080331ee2002c0f38ef91e5e044c0f49043062e))) (q (ReplayFast.packedGroup 6 0x468c4e4817d2ba6103c41f9689299a206c4c594de8223045478184cd039a4c34677881906e62094095815f20b100b66b48f9b02d238ac01281211e7609bc0a484d3005a03f45a4961f11da0924535402d9d6200b478181e10222537c26684d711e904467588f0301ce00ac40c88170222202c82c9445262e37a42e3426f829234ba133c17d0b0206c483c4111904a04440af812a826f0fe400540d7a0b2099c2f59010802343fc758803509be41bc2a284e1008e38ac08d81dd026e20cc30c905900221b7c005862301e241ac06b84b90dc241ea008c4cd09be41bc2a2811b03ba04dc419889f109e41b441a885103ee036483586230dde41ec137845d002210c421b9023080a18740ca85e88c470fb400546198892014c83d800b04da1912309c5450c9103de0748f0321fe03dc83984bb0c17177c83c45eba0b209841379023165641ea2f4d44b23f9173ea6f8f028b9715442fe4419805e10622b0c68f0e510876288821c8ab7158c299444d8a22156c2b0856d0899172631a8852888f089c70e407187aa01c486342e38da2095c84e849f05c6111c069817e8abb15443b394bc8013209c004855c8b4b0f04145839f2c1916861d596b7249a42d22cfd3d10e1224722c1c3ed0551046608c81150b0516362db96c687e7196c1f9458b9a6216e42e18c0a800f1464b1480068ae7168cb0b455f8ea21684b02453b8a8e4e0c54a853b0b7e2dca2abc73327f249aa2a9ccef0bf2446a2a3c5470a77155c5be853b2d662dea29dc53b0abe2dd229dc55716fa1b1c28c9607077615cc48687f90b16154c1ff820f0a75154e2a983650bf22d9a2c5c5190f7a17e45de45738aa64a54aed8b6e8abf155c5be85b516e216e4a718a948aaf157c28c85c116e217149158a948aa7154c2ab8b730ae62de49bc85b716f915ceb2e8b748abf16dc5ba455796f24de42de8b7c8aa7154c5bc443f8b5a10fa2a9ca9526f217145be454796ea16cc5b945438a464ada29dd383152914be1e383c1158514961f280691fc5147e04a8a6a8a0b1c443c844f3888a076c64644ef82d24262274ca35279513961388dec89ab4c5c21996a889a70c0c3a895030f4913461e681b6897f1dcc40e44bd82d24f2a25cc1010e5d129e0c488fe845b1fa447641658e6a1d541e0839d05f60d9411f80af2a2a0a94b15845302ca2214478822d07fa5adc07a864110cd0e9e1d3828b10b9127e0a79574891f083c1df83ff09aa221a236c2272abd118e71e844925f111661d5967f2165114e17d83c1073a19e4493444f8e061bfc1cf93e088971a3c34381010afd074e9998bea800f001c0e9409d800e027206fc00701bd105e00384168887001c221440f800e103a165c007059511260038546886b001c5e8442f800e15ca215c0071be5107e00386588837001c66d438d800e0e32204c00709dd101e0038dde86ef001c1bb41bd800e06f21f1c0070a090f3600387d2874b001c6c640cf800e033a1c1c007116d0d7e0038d4686bb001c68c4339800e23a2198c0070c250c6e00388b485ff001c41542ef800e2622002c0070009010600380408537001c875426b800e28ea12ec007127509460038a2a847b001c38a41fd800e286a0edc007141907660038a10839b001c500419f800e23f20bfc00713e904fe00389f28277001c28f40c5800e27a2058c0070b19023600387888113001c3154073800e2612038c007139d01be00389bc80db001c4dd403b800e00ea030c0071365014e00388d880a3001c4d4404f800e2692026c007134100c600380308047001c044401f9e8a296c7bf401d83a23b8a00dc5ad2521001e037813b000e4f2c204801d0036013402789770b6e24e2003c0070046006c026804f003e080a010c2990d35007e00395f90042083400e8007027601b4039801f00a6142409f805080a7001c00e81fd00a30f8c4d68a3d047e2742010c007155a007e44581b3125d001e00e8007003e097453180210d3a007409d84fd00a227fa010c01f02760974531806f004101463ad89bf00a2265c7b6891310f2521c4f0817f07a61d9c556405180a601440268e892d6a27841d28a4111ba25ca010d3cb0162251200fc01f000e006c3b3802100c2267c04692d102fe25ec49496cd12a5018600f876700c20084038801d00360eac062817f033e0eeca03419f87562d746e689c727ae27520bfc3d305dd031600e801f0ece04ec030802100e21d6c00d806f279602c400e8051009e24b418592d106ba24941b18905124102c600d813b00a201340278c4b039a083c3758d0b0c3e3d5476d81d91f0501c600d801d13ae4b44177898f07a625b449f820f1ad5008600f8061000e006c00e8021016201c443f85b7144a23fc51c4071803a006c003801f00c202c417d873b06fa067c03840b1811a25ac4da4021800e0df40cf801d0042171449440218e760bec01080718eb619a2030c05312b100862e2893e803f001c00e801b0fb204ec03780710fde0dec00f8aad077603141d08021125202c44a04021803a01440278d9d0042058c046897b0eaa2952010c3a1009a018400e8053009e21fc26a888711e6008451485b7223e28f2062c007155a0eec09d801b003a1f643f7801f00e201bc1bd8051009e03146ce83d312fe267c4ee86c11c2e1cec3aa83650db6244c3fa819f1b5217a496a40c5803a) (q (ReplayFast.packedGroup 6 0xc14b4f8071072e0a4408281b680e30c14b4f80030ea201c488695252a8a1a3c2288ddd14ae1844062950f037a03861e7929a80e30c147f6807102e65a7c001818f01c207040828f6305a20e92070c7bb0a460742038ca6100070c143dd8003080a01c481d810101c204341c783db10b20e5c0de858714d50386080810300e21014001830501c24be4886839713860d0418a8259037a004400581ab07ee04cc7fc8f271ece3a541368469008e03c43ff40e18206040481d847b0dc203844e183150022002c1fb83e91e4e3bac7f183411ece132c413880f01d63a54083838c81d703ac3894101a076042c87d928681c31eec90781010dee038214ac3e91fad040e0388103052901c63b683050ea21eec03884ec880b1eec25943db860a04341c7885e87272d8c1738bae852f44341a09286852b59cc3f7427984f216f4838410386e24a1a001d23708f20c147f681732d3e09ec01187510f7652cc2bd84ed0b96000c1ed8699052e0a5420281030062062c1c944058832104a1edc3051fda0d0c886438f84fe189a1c6c36d06de008a0e4c37b2332555a08bc1c9022d05560aa849f213a0a3c149830f13c50b7e2d686af0852472469f84a90dd6594402642998a220f6a06cc0d901aa0a6216ac29301460b5416f43898dae029c221435b861a58ba177c0692b6a2b1a072c72d01c90b7633f82dc85c70f3c3c542d380220c647a442d18d5e11d423e84c0859f5e04bcb8c6284f32e9c2d98b9c82930524018402b861a13b2012c02500561dcc255426f85a651d2133c17f09d9098e1b1878084930ee45de8010848b18cca85862e83c3020403f810b0212391a0e8c7510c7e1e5a070c0e10d9215fa0e2c39d091d001e3dc80068363147c2b5416184be0912081c3890205024e3a6809282bf1a1c2b0415587ba0b8a060c735214d029e05380c0826f0f1c6c5413589164f4a098c6970895015e0e28056825714444e941218f66098a089c7b3119904466a48a6082070e3c1c640f78f9e29ca077c1db05dd035e04f82ce819715dc2bc80228127109c203963081071c5c392872d0e3e144436a835a809716dc2e08abd219e2ae201bc5b72db100b627082d108961a02008c011005a03bc7ee402d808200b4704804120ee00dc0d385db20f100de01b802d1eee07747cd4037805a040c7bb4011802201040168f771e763824aeb86488023010483b8e2b0bc241cc041801108aa116c08880dc8023010483b85e120e604042ed90790bc63f740168e091eee3cec0898155006e011c04984cd09be41bc06b8431109e10148368473096e012c8fe80110fe61aac7cd882d026a032a06bc02d1eee3cec08981550c19024e79d802d1eee22c4a358f9a8107010483b802d1c123ddc79d811302aa070c9a180ca809711cc12d80d702de008a020c02d1eee01047cd81dd0095010602090730bca17740908fdc80970abc79d40419e7611e40208f9b0096024c07b820d036e392c25d84cd21fe3c0c0748083261903de0208f9b01263f740168f771e76044c0aa8479008204ac4108815009606c47588f9b0b5a52bc26680110b9d012e02081bb00964f32049c02d03ba3dda025c17120f211e40208f9b005a3ddc79d815503861c6c025906b03ee3c0c049858118ce59ac837853d01ed012e0e18479021605c40118061005a3ddc79d905925ba3ebc13c86228083012c0988040826b070c0168f771c5622c449e84e105a207a483541318a7a00b47bb8f3b29b21922025c0410a7a04c2020c04103563ac40168f771e76044c0aa81a71fba0744025906f026216b4095859b104216ec6428f0282633f740168f7703a2040e3248f3a80973f740168f7703a2184c79d4041805a3ddc025906f0a8a0102025c04b01ef11e40b893770216008c3a18134809741e42ef8fdc80833cec0168f7700823f740e88648808311e479d802d1eee4ddc32481c32bae152491d913514d500b6025802d1fba38ac2f285df0bc641cc83c907708f205b421e87430a461574391804120b1012e0168fdd02c200b47ee80f701de012a07bc02d1fba057479d404b81ee153c837804b0a96154429e8103005a3f7471585df20f214a42958f3b20da390c276884f1136226441188490fe604c420e825b27360c542ff9355202103de2a7906f005a3f7422b906d0a52182a077c0ef01ee3ac2020c16d005a3f7402081368207040c0af84cd005a3f742f285df0bc641cc83c907708f2392ca4981b682bf00b47ee815f02c3178c83b415f829e1334715854f20de133c26b90731e0611e406e4103899a053c9c6808ba7062722016c02d20ee040c25e814f0115044626f906e811700b483b808b02071784839408b897a35a47cd802d03e607d4781906b1e76045483b81610126070c09588211072099c75880e71e7604540498103103220f404583bd02f5040e83b8f3b02c253ea016c02d029e34bc016814f0206057c7cd8eb1011e00b42a7906f0a7a133c088906d109e204ca7b4111822214a483c415f822204860d39078822300b40a785dd02074f34839402d82d235a40168151179e07cc8358f3b1e064e347cd81150222040c09081cd19de448c91b876706e61f6c8d4827d1f5d04869c68f9b1392103ca66906f0206024c0e195d304ce5a2441f90731036183a088cf9b022a3c0c049938d03863ac407382170222) (ReplayFast.packedGroup 6 0x89c088955f09c60c7a088c18712e903ce17d82f900ca1d1c04187b522ca308c08f80b78ee62662032c36501061ed43a4916500ca0be417d81d109da144456f4065816e1dd48b28083062a08b41b2804b00ca03cc59840658eea020c18a822d0e9216bc03280b7007a17cc1b287570c6e4924461811311f22cec28691cd0d422d34929841508c102de3ba916501060c54116836500961d2c61395cb175616cc64b81db0b6a31f2032c5b10eea020c18a822d06ca59cc8b2839b016e1d4c0e8806516621d2c3b887730be62d845a686370a1a159409040658eea020c18a822d00ca1dc43b98ce50222325a032c75306ca174c4658871082a23ec455806483a30bec3b88b31184e230c4eb40b78eea45943a48083062a08b43da80b705f20bec2768511023f16cc60c40b78eea45940418315045a0d9402580b71662309c079c5f30fa2230c088853b13ae055460c40b78eea020c18a822d0f621cdc05b80f3169a1d2c85987590a1a582a079c0b70eea59cc1cd8083062a08b41b2804b023e105421088cb01e6325c365811119ca095c2228244823f02dc2d8808301922722088c7b10e6e1d642868804816f1d243da851109da144435a90bb2ce60e6c3a485b106ca012c3da896f061e013c4c08415084208f40c29651016e1a6c14980f316225724ae140f3ab96232c5d54083ac82012a034c2c118110166210898080631d243da86b119a6108c16a803080975acc8b280550eea0c54034953b15222b1c0258db52b860b0c55183bb2ce6016404187490b5e03cc6d881110f961bac37893651602230c57d912b28e2505c5a7917c81e71dd418a953b00ce446c9b2827b160244ac4618afa81070c5402a8069158e012cae18aa315220b0c1dd8db52ce601643ba953b1f9e132456395c315461dd418a953b1f9e1b2c3e487cd0f960b0c1dd80832cae06440c681d11a860ce484e8afb11862c02041c7b515e6020c1e68f1f055e3d62041c5811f0901663ba87b50bb206940d98749010614e429a92931ab653c49e681710ee6253c4b782d900b217eca48838904ae443a034c04b06ca0154b39839b00d2047c3f080f302f22d5a08fc06900aa16e46114069ace60e6c2d7874900960d9402a85132cae05dc0c8818d1c7614e42b1841501e62cc408f888908060ffc17383bb00d21b2c35681d11a860ce480d88c3184d0746414828f2c4d047e5988315112e232485f90b1184e1d4c3ab833713ad03ce1df8a3e80ab17142db804b047e0154af6875522ca14ec07986b1023d03ce3ba8315157e03ccac393d0823f015402595ed047e459455e85a90a76170455c882901610156025823f023d012e107804b00aa047e8b28a7e80ab210c02a404b80aa012c1078365023e59cc1da81d1042316dc55e41d180aa57b41b2804b023e083cb3983b50a7616bc3a487552cae144c0c8818d0a6a14e42b18415216223e48e690bf0b822afc55c86b110520ce208fc3c127bd01561078259023e2c0402a83cb158d047e18a820f04b21d1c3b883d880ab083c12c8a911292012c08f822700aa44aa08fc75705160bec1d482110e6e557c8f6886f10d221c4354885b21de23ec153838706ce42c42b3811e80ab0d943ab85f515220a2c17d83a90e6e0c5431a877d022623cc285887910d60e1c18f8177044e1ac42d790bb2cae015444a8a530dda2bcc0338f908097083c1b2873707e20fdc0258a9105ce2a8c12c83cb158e0bec9ec887b257221b44648b01063e1d5c0e8425995222bec39e9165158d012e1f8820f06ca1cdc3ba83150b6e178c2de85c1015e391435c8259045a16a40cf804a84b309640cf8a6b15da580c2b542599576275c32696528097012c55d422d845a459460f8c1b04b25acc611425986ca1d5459495ed11864f444a58546845b0f6c12c82c505d218d42038ba326ca08b465683231969101e1ed825905d218d439e82c5045e1a8c8f68637047e0b9425083f5aac62e9a12cc3db06fa329c12c83652b962e7c1fa93d9058621ec46490b3191657044218caa87eb0d94ae58b9f078208b465543db8e962d4cb598b5712c6257c0b24277a95209dc333429780fa041c14b439798aa1d2c2d28c7a871f0f041e2854684b32bac12c8be086a708bc85f956d054d0cb653d8f2d14fd0b1e1e082c6815b061406980ac86470f0426342c7878e2a9214bd2c7037109c63b38341135623dc125425998362fc465387e10e9504fe1e3835282471cb41868123027d087e94d83cf0a65074611396992d6d001e3b59517000d06f63db84b283630d8c1cd83f5065d06ae197902b07d60fc4814419580320d820bad449058e4cc434890fe826705cc3d0950e821f152c25f410598061fba081c1b115d9040627a86bb11c103ae2eb84d281c7087c13881952c6e08ea070cc230b6a3042053ce411751026636b80a680e3000c081809900fa02140388e3d052e0e340ba40998006040c477830500e21bec29387510132038436283230df206f4357969f167a038a070c0030206040403886fb0ea2199c23b80e101d5038e1e785368133040c182800300e238f41cb910d0df636b435584070df2438c37b80e3021e02647f6969f046a184402685590659040e0388d9302020c140018e3d221a1bec3a887bb1fda149c0b98023296618fa080c00300e21bec69592b681d749640de407191de))))) (q (q (q (ReplayFast.packedGroup 6 0x2cba0bac0131951047e0098af88203004c62b40df8f261e7c2d18e3a812f025c0db40d98436075c0f18f8e812f004c06c81cf04a602ec0e194492a86037c5de94b1012e51244a684d3029a12fc28d806d032e303206fc2530386073c0ba40d981b2075c0f18f8681b33f440e58f98818f140447140a38ea2168c6dc81ba813b545c289875106ba1d1411a8ce881331d9c51b826b04710166009824880ab083c121404b8096015474f829d1d2d015615182a12005012e8069031053e3aba018c23318e616cc63540298ece150c40e401591da0442009d6b3005216dc5f88013002a2d4c0189693163500a600985af2d262c8c018888b16c5004eb49825904e25acc063805517e214442d787490f6a00a45bb80b712de0c3c0098bd701be014402580591796026431a92bf2e71016635685110b5e1d243da805909fa594411e4099802a2fa41be85970b72047c0ed80d911c62db437586f105ce413a025c7b50e9202dc17c830f0a2225bc356801517d20e7c0258661013a2fcc5e580990d522db46bc82b110f9004e3da87490a2225bc00a8be905161ecc009841501462fbc02586b317e604045e540a3802a2fa424387b50e922fc40b180b705f21ab42d7839f0be61a8c0c28b6d22ba1b2c05b830f0a2225bc2b1856d0ae208b41d28bf3213a095c0518d42802700545f484870f6a1d245f88163016e0be4187851112de1ab42d7839f24b2004c2b1856d0ae22fbc2f986a3030a2db436583a5045a2fcc84e82570146278a116c6a3018238bc478418592fa35e2014c0c700aa2fc42d78015006208b401480a682031aa42cb8100805314443a485b9023e0df40ed802900621ed411e814f03b6061406a820307262ebc10688a6820317d4080405597e20152063d69317e2031a138d6930b5e1f6412c8bf104e200c42db822c84e309645f8916504e200542db8bb684e31ab43ec85af0e9200543da828b078216dc116803117b2144405b870f178e24642e0914f179a1714081970117c508b600a8c8f02c632d41168777183e0c8c0258cac818f459406340598a2a016212cc5bd0b6609c400a8b7704b20c543f6822c84b32ddc00a87e904b109c6358827121761fa400a87ed196909c635890bb0fd200c400a8259ad262fa2122cfbd07e20a5211fc6a9056100b601682d683630fc400541ab865e06ac0d883ef07f240c211cd1a922260182119c5bb0b6a323a0cfc5bf026f16e464741138312044a00ad6410029031e5df8031185d0156650803117bd00562b985a9111608cc02a85c500aa083c00a80c7231605dc2d4819f0abe2c8c5df8555026e2db2119c055041e031c8c581770b52067c1198c2f16c6155409b8bae846748ecb83413786f202c2063c5a9033e0154063923b111604dc018857303a21d2428996572ce605dc1cd8539082a08cc2e18b3e8467083c11988c5110a42fc20082e70b86321c6078385218a16941cb914f171e4ae463f4233a1de17149ec8c2e83a326dc63041378ae6157c91d80550b8a170c5eb40558ae659cc1db9225023e48ecb3983b7244a170456e8ad900aa2a9a08fcab500622c12063ce030a260eec063811f076a04da08fd09b26e61a34bb140c7818e554c1da811f076e0742063c3bb24761ed439f80c7076a04dc3b3900f0d321a3424c84972c4e05fc4fb852109d908ae390878d1fd9081e3f88fec826f04dc177413b835204ea0e8c2c7156a0efc5df411f8062047a0c1c7ef0ed6584a09ccb050b86321a08fc52f023e2c12090ce150671047e1e383bf185d04661d088790fea35e438187c282231db43f1938d0f6e1d4418183710be209c408841138b461c74187830d07050446468833481e73cb454e408382fe1c72032c6731ade06440bf404b8ede0cda018d6b3002b00544e28015010600c48b285b7165100c60258083002a57e4af6853b273a076c01b401580ca59cc1cd808307960054079836500961cdc18a90b3022244ac8e48def044e505c20a803118120c7c6118b3118321aa42cb886f2a8e44dc4eb934d056230440ed853a8063019489582272ce61d1c1b2804b0e6e1ed4408803116222d341ee814f016e139419441118d6242ec2d786350dd6197432f878104a2158c6de403185161ecc3ba80652ce60e6c2d7808300960c5489591c91bde089ca0b84272abe21a487793d9070e0eec0bb95f10062053c6498b9d0122327411984850d52559c6374031a82e13941ab823904a250bc9d581b8802b01941e5806511e621ac07981132abe089c895839d10f2521c358808300960c543da801516ae2e9c14590bb2a460f741c386ed0db205dc16a8031009a389a00ac06511e621ac079811302220054214804b01e621ac08880652abe089c89584770b2a197c128839d10f204649ec828b070e05dc0dc90ff0776081a08cc5971675005603288f310d603cc089955f044e44ac1ce8879290e04440258775062a046489586b1162242eca9183dd0dda1b6400a8183006104669ec828b07760e1c0bb801588ee1ac43da85af217610a437686d90cbe094400a81b9285e276a089c8f310d6044420a88b911f244dc03286b106ca020c02587371846279459883a902720c7c113822b225611dc2d790bb08521bb4604865f090a1aa42cb8251095a046425884f909ee02acb458e92822301943a3836500961cdc18a95bf19a6) (q (ReplayFast.packedGroup 6 0x2e6438386b92572326209bc3b9169600c46508289182e1c1c09b83b9192a243c1448c17006232845a58b591732289c35f86b918d632642228ae505d617440b18b5f191d04de1448c1707420ee2018c13715ca00c49c18c8e806304dc572857d006104de09b85c3247631aa144c3b91222323c2cc82df17320a24572820f22c62d2a144c911191e0a244888031a9c600c216fc29105be457c57242df9222067a144c5b71941098e3a683d88483084c919423d8ea20162119c8471a3507fe71e911d08a1062e1d683ab1631021e2d181fc80d301a455b80870b8a3022034c18b010e30240348519245617045fd4069810e01a20c5cbff010e16dc6044087810e2adc0c585bf0121062e0c58bff010e16e455b418b8ed6021c55b820f0d8e581c1dd9379180a14643db82332c5220745d9845d06ca0ffc44387f525aa243c2ca8c012a2e035e3a6823c810f021c9c18bfe810f538c2da8bfa80f71ea406f87a280a3168c934404f80f6106403d82c700a2308c1d0804f17d2021c3ca803f13de196c16f8b57044e105462982cf098a0a2c9648909226e216c9a682a918ee0b9436483f32b2a140c0654087809e2fa4163805118460e8465587390d3e243c48491cd010e1054304822723b1021e0278be900a251bc1638c23074232ac487890910b61a7c8ec822716ae1f1c70d8ba707ba29aa03dcb5700f60b941738ba70d96021c65a818b0dea0fd43558cab0c6e035a0c5c04f17d20b1c5ab8087196a258448388c90e6601ec1738ba7060618d406b8cab257232c43ab877b0efa158c1b1818b06aa0cd20c5c04f043e2fa206bc04f17d20b1c0288c2307422d5c0438cb512c2241c4648909239a1ccc35383031432181c20a8227043e0cd42b18262810f013c5f482c716ae01ec1738ba70d960c0c3b38371142a0cc431a80d680f701ec658804f17d20c0c1638087196a0dc450a86350cb6035e4958caa810f0144611804f17d21d44163873312c21d5c1d38907044e2324043836324921df42e48caa810f0b1c399805118460e9c113804f066a2fa203dc04f17d20c0c0288c23058e01ec65a8961001624343fc80870e6607fc1d340878c3a0b1c0288c230742013c5f4836306de0ff41de8ba707ea194c1d2407b8ca22852028cb5700a22e9c14482e7058e0eb4353804f17d20ec48b78af307860c143af8961111a32d2027cb57058e0eac18a83b31212241c480885b10da43bc0278c23058a4f6420f8cab00d6089c01f848680d70a2c35383ab0b0625c2027c3b3120e21b4484885b00a22e9ca88804f1955014679683b117d22d5c1d9890910b63cb41d88be916ae0ecc483886d00a232c402782c7195637fc0438cb480a30a448af866a809f2d5c16383ab0d5601ac65a836512c2241c48688c90ff201ec0278ba705ce0ff41e18af30402324c3ac96b70c6a512a027c6ab0dee4b4495c9523031e062c6588051009e1d5c20586172d6d01ee5ab82c7196a258448388c906ca1a9c1d5873b062a089ca0b831f05f21c24b5b90b10c6a158c03d8e1b174e4b341e8938106b101ee18a941716ae0b1c65a8961121a1fe41b283ab04f62d3c8af8af300f655cc5d3407b8d961bdc744920f08321bca035cb57062a0ecc01f849901ae505c5d3807b0ece0c2c365829125a20bd4179835906c20cc48af8b1d085e01aa043cb570766241c436890121de242442d82c71956107c04382411845107e11783ab05164f645ad89708767432416342419212216c24c8ba72a464b44111c18f083d035e484885b09320f445d3408796ae32ac11782c707561cec18a8241282e088c1d983bb01ae308c1e88087174d035e163873b2b4101ae5ab849f058e1cec1d58993120e21b43b383150e821aac32d803f0f52089ca0b836304f625c45a78c230f7617dc8af83d125a201ec744806b01ae123a24fc2c70e760eac4c9890710da1d9c5228743259a308c1758cab0cb600fc3d4822706c625c224cc2c70d4e0eac1739511051232ac42282a8891f123c3a6928c891f32ac163851125222fa41d58c530d4a1cec3e08a45091e2284611448f89b21062245d3791391121e20c8010890b07f422e435795d20ea43ed42398ece08e20f3c50506ae2aa429b405b8e861d3402d401d83ce007223dc47d02e6008a23bc3a11a79060e19581c08027004c0c14105802604120d1c0130345009e009802688eb004c6f84461802625421d1c013074511760098bbc88b7004c5c142cf80260b3a192c0130649112e0098cc88887004c4574437802618e2218c0130ba90a6e009829a884f004caa544238026480a20ec01323f1106600987ee881f004c65e4407802627f2201c013174910060098ae687f3004c5cd43db80262b6a1e6c01315410f2e0098c5e8773004c64f43b780262c0a1dac01319650e7e0098af0872f004c6104393802632421c4c013195d0e1e0098b06870b004c562438380262bfa1aec01319850ce60098bb0866f004c651432f802630c2194c01319810c360098c8885df004c63142d780262d9216ac01318e90b1e0098cb6858b004c1dc42c380262fe2158c01315650a760098be6852b004c5904271802630ea12cc0131709095e0098ace8493004c628423580262f22119c013180d08b60098c5a8437004c4fc41e380262ce20e7c013161d072e0098b54832f004c54741858026) (ReplayFast.packedGroup 6 0x4e61108b05027216e465a4221827232d410081818b6600c209cc35d083201c400883b116c6058c8648139121105be3538071074e386c3818d7b10a904e61ae81930b464f0c8bb858f18c21204249859d190e04e4738876307ad044625982b0818323041c287b726f20edc06085650802554c25983cd0562178cae140c1818204441cf87b7096616cc20040c182de4de41db88c1070a0ac439b80c1023e554c1b283cd290e204443d82271192381442940c1a6f20edc158873711820e14088839f2aa603041e6416fa6f20edc460838502220e7c38887310ea21d34b0982b1023e03041ef83cc818317cc1b2828d290e204443e887b119242cc060878108020e0c300809511ae010a088c16f245204440c0840103c3168c10e41818b7648ec0214111a47604442898181032e53441dd81d9023e1fac3b08743070a19b42fc82b08303095c02184f50f6e0edc17085532d121db440e82b107460d9416290568223168c2b183850d8e4de4b038007230206041db80b107760ac434c81771b1e1ebc11387572a320e0a021c0430222136408881e100861eec1ed822115a6166403887c31212216c97084b315aa112c553866b045508860888221154e14440f0804307b64a14564859d2442242497095ef10b62b54115ca972a222a0a110c4050085044602188c10221078602187bb07b61ce439d873315aa2a9c56c830513620764088ca0315b9010e1108add0f6e2ae4021811115b21db40f08ad107b608ac553881d0a2616cc569422b877a07ba088c22115ba2ae41ed822b152e0ef40ec87eb15aa044434f92bb154d08ae110888115b9010e55c804304422b741de81e1aaa62a5a021c22115ba2ae43db81e107b61cec17d822b00862b4a115c3db2452599c56481770b3a496a021c3db05f61cec2cc8043150508861ed807115720f042db8ad30f72280c9148ac90d4a4dec43b8901152e12cc85490ef154e453c9f38ad70eaa19f456c41e189662a9a090cae929c6122a051c0a30b8a014602880a3010e078410780710b46599c0c9822b0242121c008878505f904860c8818d0326168c0d282c50ece144c9c088e70f7210647fd8fe30a4a1dcc29688910b3a1b2c0908cef047608843498b3a80a3028c04381e10a261ee402884192cce064c123c81d00b10146051808703c201442b785bf16990146043874300e201ec31a865b0e96286420a8050810f028c2dc80a3010e171402741dd9f0207747d1422b878e0efc5984087814616e404340a384562a140518a910b66021a115c22b12061a9454080a315221edc288874d085209744b78da28457028c54882470e960764546873300e2021c2cc87c5121a1fe448388c904561dac48f87ad04ba1d341318a7d05322a2c1b282f90eae0d9c86d83ff1ac61df43bf850f04261c12123c0a31522091c54191e90fd62a3412e809514fa37fc545425d814606f4548424781462a442da80868457028c5488087077653a42da8a8281471f642db8a8701462a04aed82471521028e54880a30456091e2de8a84845708ac3ad8a8b23561704541422b8bae29f403886a526f6240485485c11eda2a0c53d90cd088257bc0bb8a8b0e0229fa051ca9100e21a949bd89012152121c54687551eda29ec2de8a850bae57bc1624087810e028c28981e104562a143b68247077652242dd8a82848f05bc0f08a7f0bf229f402c822b150a07bc3f58a8c845705bc0f08a7f0a32554c2eb922d14f629f454083bd2bf9078611585d72aa61464107816f0f6e01c42d1923b048e599c058963b02ee25bc1dd87310e9a381c480890d21de1fe41ff825d2482078212ecb1306ca2cb2115c16f045616fc593422baaa602fc3b687b700e20efc28985a32cce05dc09184ed0e621d344818e0724ba240417d90ef03c355c4584418ba172069cb1d416f8326168c1ea917681474e0c043cc03150e1edc04385bf09662d12043d37916a62a1c58d8365038a230459440158fd60052038c3ad010e028c12e8071080a2ba2038c08701460eac1d6839b00e22c6c2d9818b072a0ada038c0a32b7601c43b6822b010e0eb40b78a8d150e1ccc20b85b3150905be051876d0d12021c1d685b90b7e14445a24071814601c404383ab075a2c5459a95bb0b722a02038c0a31182028c12e822b07361064b4e86af00e205bc8b78219237e078212ec08707560eb458d825d056f16e453e422b84560adc04383ab075a33e216ec5012d590ade43a80a284bb028c1cd916e84572234051408781460e6c04340e18b461d442898745278e0c0c4a685d70e3a15ea01bc03701c103ae3dc894d01d5028e0518477056e0e841d685b71661028e1d083ad08ba0adc59880a32cba171453f40a3a78e168c289839b0b8a110c0c48591014608ac12e42b7875a0e846018a7f0b862c9453f923b0b7211da0b3cf0f0bda3c32077c79f29661cac20c405381de085c0b7899504a209ec8f98053089218b48f58d9705ba1aac0b38f11212e002c80c902721120adc3018bab0b7a16dc5ca90cf173d03be10b816f09ce26440778053291503be273846b2916224c8c784cd262e070c36484eb092a03bc0828f6309463422077d31709ce10e4237946d0a2e03bc8d2406ba1922424483890110b621b4877806b27b10a262db85bd072504de8648162806304dc1dc8b4b006232841448c1716b2))) (q (ReplayFast.packedGroup 6 0x12a01ad3cd00090066796845c800b05c401a90990032001437d4035803200d4020804b84020162020c035042e15b41c640358032001402582e126ee337c3a88035035e06940d9832b00a21d14a91804d0526034c34280a8806b012c66f937702e233bc1708143008200640028c7901c200d402985ad05a1014e049848700e2089c1b18053076a16dc1ae405385120bbc1949675081d00d666f959b0069012e3c68019000a444c10b80608083004ca68801911da0b840288cde803305c43cf841901de1b1cae78218800b012c099800500ce12cc341868b0df1005e2b7848a8027005c009879f008215bc00c81a52cce122a00bc053010201fca178251002d014e0b8821907c20f741e9841900b201461c6836d05ee364a00cc01900a6014419f914c80a700643d0833f0d9d006600980190f3e1e643d080410ade0c5c02981cd021608aa029c6c9062e09fc37a81b30822539200cc013062e05c400c87d90832121c0d7834100a2052c3648219039a0694141827f04f609d423186f523ee1a0ca728053024e0c442a6842a80a701641928a4280a30c5c1708cef0399006636480510032014c20c800527321be2028c171297a58cc028405380a6006600c91e929c64a4a029c6c908321354b54868522e24692028c013062e05c423c93cb09fa014420c8487059e06cc029405182e2538c9e540138032004a01ac0e11391004e0b880350432004c1c683dd234a364a01ac2170026005e0848751062e0dc419d8343067e4a4ca5986890bfa0a6434586972361004e00c80170026042400540198f3e03bca7583e10831005e17280670026042c37d401382e208641cd80b4801b068c1ce80688013004c3ba800d003200240d580171d1e3ee47ad803501e2011c008879d0f3e3f6c122826d02b611a42a088b2802f004c0d5837108ba505411184088027003400c80090356004c03e836f002e50548638de90d0e1a3c028807107d23a2c78e8fa505460c7414a40519e5a1eec7478fb91eb636cc8b7806d0afe3b8200bc0090356004c1b7807d010a003400c80511eb63c8400880171b66055c3b6841880a306ac009836f08b9005e00b82ae802706dc0068019001206ac009805107d2002c037845d001200641f48017001a3d5c18a92dd1e3901be7ab8d7f1d160ea4151845d1f4a1d440c18f1d08324b743b685f9038601dc09285852d710146009800d003200240d58e8f1f723d6c028829f1f5209ec1bd83151e4207a496e4051801200647dc8e8f01e206ac028942d285e0dec4ca825b04f63ecc7d482b5091a219417840518012006400b800d00a23d6a00bc1c3002d01b60f2881e802f028c0cb83bf0309004e0068019001206ac1be90c7014a004c7478fb91eb645bc00b81e9065a0a7c7d4827b169e014618a92dd1e41005e1e282e7078601440134013a18e3cb40068019001206ac8b783e91d1601c4009837b002e0f141e1802781820e1a00bc75107d23a2c03883cd039e0f1c03b82a306723e944c18482802701fc13d827501b63e9476e8077002e29a2006c019001206ac0b5800d00e20fa40058e8b1afe06dc009802706f609ec7d2845d0546061c79681970786073a013c1ab02d61d44013910d018a45bc269402783560d1408e8105084e03ac0d0829322f9004e0d583710356002400683e9001606dc00c8d7f08ba50543c98187031e210403685f6801b06dc00480191f7206ac0098e8f00de00647908027035600247dc80131d1e03c46c3816b05ce0a7c1768fa904f60dec18a875106920d143918fb300e63b840618161104200340974073823a07e404f815100da03ac039899c80df207c77081f9008b028c0cb40278356002400c8fb900260044747879d0f3e3f6c1228469004e011477081f9036d011613680f1006a011415c8955103238fc4004027803200247dc801103561e747ed8d870f26037c3c3801310820d1419e8fb300f201bc0db82b51fa618c45c6861f05b22a72009c0111b0e070c009878701be1e4c4208097067a07ac0378b8d1dc1004e0e18011012e004c58e4019803200241f5801107e206ac01381732071009e1f583f1037d00660d5837100120fac1f881c700120fac00883f10032179481b400984ae009c1fb8011001206ac0ae906702e71e7c0098cde82bb178c12b4157a82e09ec9338194804f095c8188009041e009c05ad16f08b9009e03880270561012e14180ef08f50026004804b0016588420c404b86e206aa019c6dd2136106200cc6dd0dca06ac0b98d9b002615ea004c31504ae06ac1fb80f51d5e004400c8f75016a055c025900d1e6e00cc00484ca82af1154193828d1c224194233845f08ca41a483190670f3a0d5459e8771098502d60ab804707ee00447578e1101ea1d4418a825d064e057479b826d05da097c26590692042209c1a3880f09da02d4375849d21ce1034a51425d9d5e012c806826504b9006600c8c78851b0b7c1c640198356095c1fb8011051a0c9c150801902b90a3612f828c803309ec22a8019056e0b7e37580ef20d211a483342b79c224194233845f08ca41a48319067167a0d24261415d87ee0572150c049051b0d14810415d81ea0c5479b815d1905097618a8b471e6d095e0d58e911f763f4412b8371054201c422e8295282a37a47d5831d1e45095eb1084191fc508ae08480fd1c3d) (q (ReplayFast.packedGroup 6 0x1c448792d5157e47242184065800600e401387d900e20b14243403980ca21d403287eb0071019606d8743004e000407985bd157615bc03d8595086216640598065157901ee013800101e6036c03d8abf0b7a2aec2b7876700062a94081871d01c20112081c001042101ee00085bd157615bc3b387430cb601ec10840f38616136438e8a6a81b70004563830b09b21c74536403980b2000e00080db01e600e45638419000616f455d400381b6000c00080270bae12cc55e85991ce903ce00080db00722b1c00185bd0e1a2aea01cc1bd0002036c55d85f90a2600e206dc8c10762009c0388011111a1062001c02700e2000c06d81bd01e503de35e808481e7000456385a30421036e2d18001004e01c40018abb007316cc55e4003876200441d883050f76000c01c84870eda1a2418d8523062500e63f583cf040d00563b68767083100060008044800f045401c400181b6005400380010ad6175c517400186061d4491d8a6b096604ac34180010a061404011838d0a4e2a248f585ab0831036e0038027049e16dc45f80432476040a00ac007004e0df402c8ab5083201ac1178227007e2bea003c02700e2001c00887eb002a03bc48687f9120243bc085828b2c420eec1ef895d11aa2a4c0bb92e5232202acadc40bd95262a7c8598a98802b009c03880070f6e1a9c00a873312c22424483885b11921db418184b31fda5a7c1b182271412386c54c83df2c2500560138071000e00443f5806d0f6e12cc5af80310b662bba003d62106fa0b143db802700e20eec003801509660f7c05e8aef153e166405b92e2817b009c4b080db016f0a2c03882e702de089c05b4007804e0df416280bd0ea201c491d80070a26010c29c841501e61fac0ec8a150c6a28642dd8ae081e70df416280bd000e48ec3a885130a72498c013809302ee235487c8bc7121a25840368af70ed219343a740bd8ea2009c14580710b2a168c971890121de02f4173962107760e0417c829907be036e54c85b3153502f6484885b0d8e009c14586a700e20aa4113957b016f24343fc890121de0e041fe82f906d501b6013804515fa014c0b1806d158622fc58280b70d7a554c54f40b7804e011457e805302c601b456188bf160a02dc57780bf02c502de01388bf160a1b1c14585f50d4e01c42cc92e31212218c6b68a5d00862b348f980bd2136554c1dd8beb153d01b6013807111820ec4243405380a62bf403686c7004e0114864890121de43a4561957b27b101b6013804521922404877873b0d4e2c143fd80db15860eec17f971480a7014c1b28027008a432448388c90e762824571806d0f760d9401380452192241c436890910b647349708af5075e42fca8882f90e1210540798a9d016e155c1e880f70ab501b61b28027008a432448090ef120e232439d89d727b2521c3fd83bb153a2c043658a092c0e2b8a029c045062a014c02c80272192241c46487572d6e18d41b285571bfe2404877886d0e7601c420c85650d8e01b40728abf27b20eecb0340e5a8961d34113829905f20c7a036c02715762b8409a806a80a7009c02290c9120e23243ab96b70c6a0d942ab85631bfe242442d83150d4e01c4029856515c2512c11394171c360c2c54c829105b60f4420c80e480a7014c02180270b8237fc03688c1083101b68bc806c80a75844029406da5c22bea029c0271bfe5734970858d15f5009e0138053076e1d540368125022244bc1dd81231eda0f34335838325ae065c15883651186047a091c02700a60edc3aa8125022244bc1e08384822301b409383850f76044409983cd004e014c09183b6826704dc09982b0826f049caf583848267065c09383850cd60e0c48b91cd00da014c1db9625023f4b8408f41278266049a09ac227289504ce02983b7122a04cc31a813510da01b495f83830c6e047c236944a826b01b401382b10bae108a099c02708462454464806d00a60edc01385d711060ac2097c5c10085049e02185c1004d049603680270d821afc35c83cd008645a41c14123abda065a036c4010b7a009a029c06d00a60df4162812280a71d9c4dc80528247048c91b82b0824701b41be83150746009c09183cd054a16f42e0875b0802010c8d58382824701b4013867d07060c8c022406d870a1d9c0368052823b0e6c2d1848482171ccc39d8162820b0f9c07540ff975608bc5b640ef92c204da075d40307a603bc07585b7033a2e8a075c0ef01d606742db8b0a81d703ac399926b120e23240ce85b72b4a2da48598201172503bead280eb04422c445b68961120e23248598201173903ae075840312ae0ce410085bd07f103ae10085b307f103961cc92a3072206946d840e185f21c644bc959314dd037e085829681b701c4310401d83d20072069c72101c9031e23880c6819f01c46e640c58246033a061c1c30c91030634b815e8153145409a40a58a2214f40a784bf1aa6192469a40978ee64392049c5a30b1e144c3a893c70a7236e425a408583a64b9203ccd1b068204f203bc517261101be0378fd103d63b82039c7550eba00c2037c1d71e0101b618584fa80cf059c7754053873e16dc01340518b5a56aa026c07125a901060ff80ff1c7900d6517923b14d500ce364850112362982009ccd9076a165c1e54005800a042c23c8061000a004c0198035000a11e49bb810b071a) (ReplayFast.packedGroup 6 0x644a8b80828027003c0068b3b06fa003c009800102b20034630873300e20a2c4c9890121de469c46a8c5302ee599a009c00f001a3184399807100260ef401c809103de2f2c59d80b7132500e6006800f0072317404a8c3d00260204b2e8c528103003c038800d077a318439984c50e1500e600983bd0386003c0068c610e66187435e84a718a60b3c08c8861167616d40424013801e00345c3800f001a02040098c530312024c2ca95970071024e007800d18c202440268907119242cc0498bca8027004c040c00f001a05540ed84a7187a16d462940138b660242007cc0300250036043800f07a60034007912d020a02047b6400d801a003c0c392af00e244b408289171226216c3fa80b50e760e2c0858b15088e00fa05ac00f001a01c405a87c30b2a45da05ac00d00e2264c23087c281430f1c000409b878a0412040c75d04020242007c0690782003a037c1c3029e3562007c0810b7a0244034800d0b6e17042e28001013601bc35c800f094e2cd204dc069001a02540aa8c39186a2dfc2eb8e1711762f02040c5bd01221714139800080df30dc6158c4c801b021c16087d9040202040e8800d0eb608b48d585c104e1003610087d901020744034806f001a08d415282590cfa08b419181e2810301bc11a806905f60f04006840704361d5439b836502ca58ac229810111e21d3411388eb10a501be040806e810f171400040818bae0b02037c5b70491010603882c307520b5a00cc01908ba010449e80b52d860284a83404188ba45bc037841900321174020948124a2002ca1789ae80831064a838131008101bea96845c80b73a040618e8280a3070c05282e0807302442de85bb1879009e0879492804b000421180388007000c7be85412119004e037862926f201bc05f83df07aa00943b680bb010e000421f802708b6004c3998054804f009cb6685bf1725009e35380752d9a14ea012c0db0eda02eca7483d523d201c436987b7000212cc0408027058a035c29580250aea014407084d10fbe026c7b1805a81c31b9444940518c36014206bc51107aa1edc14c824b061e035a06dd4e907be10fa05fc06f26f2000405f876d0176036c2dc80e081b7554c3b680bb0f6e12cc06d40e18b7e0e4a013c76d291202ec3db800109661444040802709da092c18782c508ba035e24d861b0611009e04087b72aa610fc06b84b30fbe009a06bc7b70966554c21f876d29121b4c06b86e70b26238c24a8f63004d035e3db84b30eda016c07d802680b71d3438c809509ce238ca4582dd04ee016c333814d04fa0d7a040c12b012a14443db93a32796426410c8491010203f4471948b092a035c33340bf8eda02ec369800121d216e41cb40bb817643c2037c06f017e0384072c5b90001038600085c305a901be03780bf26f200043db84b3033e554c00085b90e6602f45c58055010d01be03780bf00024de4107955301b6042c2dc80e501c22da2072c0010b72083c0e2836501c22e8a06dc5b9053a100c0a083b4817f01bc1be9379017602fc02c406f80de036a070c243010d036e36390e90b1502f62e1800081771064037c76d0b461edc289806f0e9a0314276406f817e144c9bc92292476168c9c19667023a489ca8b80bb0bb213a40d2806f2d9e4a3a037d3a30b46356c183806e81771b1c05f87e52cce06342d195170162489c4889383247648a428980bb017a1e0c49b8699069e0894a99856d004e372c77893e31a2502f6947821d2d8102ee05f85a327060474488923b058a00040e093310935010e9078dac803b010c00e8ec903aa3d72059d12d01d502262ca81fd059d01be6d6849709261a6420c938300de05c4949818b01da1dac04480b32a321132037c001092e124c34c81c103764cc4044849b00de02ce1a7834b0449027e04f9239034101ee6d385e31cd9019607880f51d2900b601680650002140c280838d00930f4c02c40478092011c7b440658a0614041c681c3005a10cc11983d100b100b603286dd0dca140428184190f6e300c1c690e9086600b4162800108ba126a036c0bb040a0002032c5010a060182029c3e5069e596a022c6e10059010e00e81d703d63b0a01cc5b9058d009e16281c0800714fc9be40018072010c03680010006058c013804501de242442d866b0ee22a7ca88826315ed010e013803900060114077890910b60004021806500a619ac3b880b31546544403d40b3804e00e400180ef120e2324af688830c6a04bc95f80bc80f7098c57d40658006009c01c804501de24048548043156a1d547b68a93000257bc2db8aaa80872304000c00100ca2b1caa9800100722b0c0018aa5004e01ec31a80db00862aec22c85b3157e498455e40438002000c552803915860d9401385110166576c0268abd120e23243c096b70ac61d5c2da89d727ee010a06dc07b0c6a00040018aa500722b0c01380690d4a168446f87590eae158c55d89d70a224fdc02185b503c22af203dc0010a7601945638003154a00e45618365004e042c038807b1212241c48688a910da23243fc90b31576039455f85f31bfe275cb2995c50d8610b406d8069124603e415982bb07f9036e0008065158e009c01c8ac300062a94038807b120e21b40858365119242cc55d80e5157e37fc4eb92bf2bb6162a059c0270b2a1664b118abc80f7000401c8ac3004e)))) (q (q (ReplayFast.packedGroup 6 0x7e2d680b91b0604246de40198b5a1abc05d86f301724dfa00ac157077a0552001c003005a006410540038042005428085030386000c1288023040655bc26e84df008e02c47b340038ece1dc43b980150e421c4409e81c32cce33bc29b90ad000600c401583150f2e149c00f81b30bc648fa015c7730ece005402482050366056c0ae40218a02599c0308203041608540d98251005a0f4c3cb80770caa0274016879707a60f7409e85010a061b243a18145013209ac3d48e790de214a401584db183a00bc01084ed25da04846f182e702ad008628086c91cf21c9c010402b8d2a00ac20d4061827a140c06a84dd09be0064030812b0dd61d0c60a8529019601dc209841b02fe0932030c4df2e4e0064b33806d00f500662808503005a01841c68205036600640ae407b89be137406a813d0a06026403d852b0a5254042098da704cd01ee28184df00060264018813d038601ec3248d531ee620741b2814c80f704f469a8f271e6a3d1440e8215036607dc3bc814d03ce0b4a036c4df09ba04f4106806d005a0f4c023807b048d011e09e820d040603540e1806d0a5614a4209817f008e0d4415584ec808f343c023811b1ee63c647a98f7d1ef63da408a845704c2084cb45411b9c860abc79a8f411e363cfc79585450236115c1308240810b1d0c2d68434801f003c042403f801e00fa009c00f002501060078040804b003c01240ff801e03fa029c00f00a500d6007803482bf003c1104139801e04e20aec00f090d013e007804e82b7003c1ab4159801e087a0abc00f04f105560078ade82a3003c71c414d801e1f6a0a1c00f139105060078a6a827b003c1e74137801e10da099c00f14cd04c60078b30825f003c52c412b801e1062093c00f081d04960078bac8247003c60c411f801e327208ec00f173904660078bde8227003c5184111801e2e42087c00f1821043600783e4820f003c5d74105801e30ba081c00f06b90406007833681fb003c19740fb801e0ca207cc00f061903de00782d681eb003c16340f3801e0b0a078c00f17ad037e0078bbe81bb003c5b140d3801e2d0a062c00f1699030e0078b60816b003c61340af801e325a053c00f18f9025e0078baa8117003c5f74043801e32e200bc0172706003c01b801704e6272200ec3032c86224200bc037003a15bc01b801d002e1eac021800f0eca1e9c3d180d305c5010e3a18036803b003c5174017802e000401b87ab008635446d8847901ba022c00e8d2701be0d0404c408b806e025c021c017006e022c0218433097a4f348ff4043801e022c00b80431b5a46042b5408b801e005c5174043801e005c01b87670086022c05380c3021213bc98b88030a0a02d41f240a79b623544165810d0131022e00b80370116025e2b78db0811704242778d5b060101be12a83fa808700dc062871c802f00dc00b86af0086141c05d40439aa2085c05d4017806e005c6a88215042e09ac11c4017806e1d0c00b86630aee11cc6e08530802f4e0c01b8509042e005c6d84037801e010c20c808b006e4e0c053804f001e16d41868599009a241c4648511038600f404b87570ac602948588bd6806f003c07885630b8216dc045853d008610649c180a7040200dc0578bcd00de12ca078c08b0086144404b408b801e022c021409f9f02296c7a34005801e070c20c8e95042a06cc0d384871d0e3a040028e8314b60c5418c831d013d001608a8215038607d40f98eb51cfa1ba41bf817b107a2094a2a8ead000a0d1475d8e9b025a0af418a81c9012103be0a7843c81b3177c75e40b1855e3c9a04fce9919aa3ab204ec00f08320162021c04301de599c0078193032206940d384870162027422e4043801e03bc3dc80010832010c4568d27013e064c289823d0495027eb3380ee8087003c077841901b20b3402194f30326063404f40d98002036417f818d2462010c04f40ef801e15aa050c00f038615ac2d380b106f2028411491d8819b05549b28445213a54346df955d0cee10ec3cd843c80130f748968059058a002460a86650dda09440d5400987ba0dcc3ce837500c209441d280cd0012041c6e940ed8cfa15bc28881db0642443ca3740a1801e22341f293668127024c05040eb8d4a00349eb890281c3218c11f80f680d31b24afb820909fe0fec32895e31b01006e00d800f00d1036e352859d12610076000801d2926094a06bc23b1fe60a3cb2c407980f20362061c87514d502fe05f94d107ce29aa05fc3d326f229aa05dc099053608e205ac2c9262e356c2778d2c81374e7443b8b92812b2e842e689d68127026c1c74091820a14ea044cdd71f41021626c8a6a810344b40724069843e56541b88b3d112100fe19b85bb0619004e2d982c6801b003400982ef017e00340098c0305dd004e00980690102064c968800f001a02145e5873b170e2cec86480551212241c000885b119200fa042c01300d202040c9800f00e200341d883052b665774923808916761314ad183bb050e1d7c9714081801e0034167800f001a021448388c91212216c62980e5007f003c006801300d201c481d912d04022cec262826917962e1c0488e1b2166089c01f8c60802702040008093001e003400981130b66314a049c091010200041398012810b003c0068071098a1f12040c00f001a02042dc8c528103004c01cd6670b46) (q (ReplayFast.packedGroup 6 0xc3ba80370146070cab0804f0b660294062402786060cd411383150e661a9c14583a72dae0b9467e8231222e47ac1dd800d0c6a4a0c8a480db0ac6159c094956b0225007e96a890910b61b2439987750186275c3538e1b074e0494172823107ba383c72491eb000201142df8c4b028e047a00dc015071a002c0118153000a001c1818335044e1654012839b25aa242442d81b3062a000c3ba87331206199c00d80c313ae010c099828b074e24acb6b826d19fa1904641401b8eea00dc8c1800d004a001c4818015071a002c0118153000a0c0c19a82270b2a0e6c96a890121de241c464890910b606cc00187330eae07b41b380b5025e1d2c14583a72dae0ab467e82310776012c00f9282801700140038303066a089c2ca802507364b5448687f9120243bc48388c91212216c0da81b300061dd401b873304b619545448527046e002c88b8a751206019467e800d0776006c3ab81ed06d202d4097874b05164a0c02582ad003f18f423a401b862a1ccc06189d7008604cca5d892b0e1219041b48c82802b001400381b30eea00cc01b40078eea001c01240058eea0094002800780e20572002c005062a1dd401b84cd000e3af400d81a51e8e3e8c08a801f02d2212c78880e7004e00049869597029e085c0fa88192102031c412801526ee0e3409683a520c1009e4258f110386077c25e84ef210238f4029401f862a3e040ee92dc8037001418a801b1f023d1c265805f25b9006e3ba8037062a001c00181b9003600040a78033087a36c200dce75038616e401393c7009d001e26681af03523fec7a38fa31c6a208440a882d00ae3e0400390ff1aba3c44074930c800f445c8c184fd091202e4046816d0bcd00160018775006e1b2401285990b3a013c006801f09261abcaa896d502760572001c02500e21dd401b84cd004a05742e285b70b7a000400d9183001a167400181af034a06cc7a38ebd1f46023c08a817d107a20fc418881b11ca537c7c081f31e21000e01287330eea00dc00d9183001a488c48491370d4a16743aa80031ff6354473a85e50a06001406c84af0182120433a863b0362449a002c0250e661dd401b801b230600349118907119216740018ffb0bc6256c2e287550b7a3fec0558001037242c41f7809f03f64202001c0250e661dd401b801b2306003491189071192171400085bd0b6e05743aa81ad036a001c4ad80050c86000c04489c11e8a023c1b2862480071dd40ae81b5006e00cc2e280010b7a000c077805a800700943998775006e006c8c1800d2446241c46487550b7a1714000815d036a16dc0d68007000a190c2f2803301de000c7cf8f43011e42c43124005804a1ccc006922312161fdc2ce8775000a17bc7fc84a50a523faa003c5630bc615a46eb89c1000e3c9a025cffd0bc6036a00dc5c5000216f42db877502ba1d5401b80250c6a012c00680db0ac6178c2b4801b1b6206b40da80051e4e3e3c003c08f000d006e012877502ba00dc2e28001009600342ce87550c6a036c2f185e100da1bbc005801b0b6e13340d983ed00b901b66e881b32125012e88b84fd091247cc1409154804b01ac012806f009601b2037c06b00260a2403781c3014900a63d58371005202642818d5080df021c009405da10207c40fa81f71f463e0478885bd2cd6017415f406d80d60a24009406ba476012601c8036805f307c5a98b591745006e399828521690026004801b002618d40278599005e1e6c03687be805f002400d804f002616643ce86510cca196c376804301ca004c03889030f8a240487789090e96070c81d80b505165784053802f012e35e41de870301c100be18180d70669002600d804f0cb61e3c331879b0092022c009859900e200bc3e1890121de1d2c03780b50b7201aca438001001203fa037c01301020f9c04b80550001012600985990f1e1e6c31a87bf082a14dc09e85328037006c3ce86510cb61e6c31a85b70092072c037969d072d01be32883890d72196c0ba86a30c6a113c3ee88c50c0a01b620a8158809301c4b4e8159082a2864652874b117e306a00dc78f0ca2198c32d879b0c6a16dc00d403f87ba000200dc03f003501060248041229e033c338891317c238c460d404980e22f8c65289d70d3e17142e0887f012a00042798c70807f01c4481803f00822f8c6528a7916a100fe1e38093007e44b400040418eb61ae40389127019e4bc201fc093001204fa00dc29d02ea072c1748589072e100c89684228027004c00d803e804316b424484fd01925b548c18421088a544c58640138036040401080012ac2004a010c1c3006a006e02080fd0a220084b8e80f500920c54259830300da070c0bc820f00de15bc00d406f8256369c6ba814b21f606947f6406d8a7a0004139814f02563562024c04100920004139809c80930084b8e8048804303e40108061acba02f2024c5b901e9011e33e856f0e86496488783328083011c26c8037008e136407b92e1024e040c3dd84b301e60d94020859f0c6a18dc95f80fa808f244407a85b3020100c632a92b92c6e4fa49f2402f8e721cec045402d81e2043c1e4811080571d9c1ad80ad005616b404280a9019a15bc673402b829225a2010c41d009e16d407c401f80e204da00cc37506e61d0c35785ad07c6594400c879f010a01bc00f8023084a11fc06492590335) (ReplayFast.packedGroup 5 0x14069800f000604ac26c810f0ade0024027851d2b2a16e41b180f10002572c07681108023003c03085b5009d003e0028003025600e40a14007800604ac01c80be800b000c0958005001a48ec02785b3000e003c00883e70245004600985b30006167403892c92476002435286c900222404877890710da242442d8743002601c4062828b0c2a02bc20f81190f8e0eec1ee80b702390046009859d00e24b2448491370b662404877890710da216c278938b082a27bc057803d018a107c11f8119023a0f743e3400f800e002e00182730255001e91d8014800b000c09586af0b5a13f4064965108420014041804e800b000c095857d000a136405f4005802601c4001812b27ae240c2cc87c51212216c8e6857d0012360417285ad01921094aa880b901561abc27e9651000a04c405a82a706a6089c06f803b06ee0cd2002c013000604ac9eb89030b3201d4000827300d1000e00180490006168c00190cf000a062401a4005ab2e000e005800f000e00140018025006e16dc5a9802f183e111445f8cac801f001c00280250006013c005803700b204142cc80dd118e003c0838151016d003e0ed81808017001402c80070ea24adc50a915108fa005c1288028800f00042e285b9009d001600280010b8a0014001800f02710016012807100220ec4002837d225a02441e285b70d82080400b81870042066445e810b00e6449a002c00307ce057a001c0250eea000c002800b00e205741d88007009e16642d9804d1212241c42d88c9003602cc10080c502321a9cb5b95111c3618d409a80ae8037000c003801581ca013a003c0050eea00dcb9080070b7e0002005c7590006001c46d804e800f00143ba8025000600dc39997212bde584400080a300aa0472002c0590eea00dc0028007036606b40da8015001601fc03e850300360d8c00e83a5155e007c0288a60803f00040868116803b140cb3680790001006e3ba80370016140c03f8015000a001c0da81b306061b2419a8227003659b40688e49021a038cad6401b801601f403f8015000a1654012800707364b54484885b036a06cc39982e5074a2abc00d86a71c360e9c29d401b8eea00dc28184cd004a028c0e180511bd6018c033400b802a00142ca8025000e0e6c96a89071192000c3ba8037071a002c011801b06060cd43998771006200747f98147294a18d48a4892b015d006e00a838d0016008c002800706060cd41138595004a0e6c96a890121de241c464890910b606b40d980030eea00dc399801b0d56007c3ab836700661a9c70d80270a76010c09185b30b46013a021c30303b6051c9f58a07000209bc6254033804a))) (q (ReplayFast.packedGroup 2 0x15dc00980150036005c33e83a500823624050803f0f8d006e43b834c802f01ac0ab4015800603ac0954013800604ac03580090e8630542bb8579000a0eec049813f00560e946c040118b6e0012007c06b000a0f040aa40058022003c001812b09b2001400980d30d4e00542d1965d0bae011c0168000802b) (q (ReplayFast.packedGroup 1 0x167403892c9120242a4352801100d600142de914f0b8231940a084f30135000e001812b00d6002400c800302560014035801127ae1d0c0048c150af2) (ReplayFast.packedGroup 0 0x280010016000a002c5c50009000e002806b0512001c0078003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39195 : (runProg 6 (evenMask 217) (s39195,get4 s39195 0) p39195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h86 h91 h96 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39195 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z7502,(R u1 Z8 1)⟩,⟨Z752,Z4510,Z752,Z752⟩,⟨(R (R u32 Z1630 32) u64 64),Z5526,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2573,Z6502,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z170 68),Z3596,(R Z7793 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z4909 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R (R Z6747 u64 64) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z5050,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2062 120),Z6062,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2917 57),Z6992,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4206,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1469,Z5249,Z1469,Z1469⟩,⟨(R u47 Z2299 47),Z6306,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3077 u64 64),(R Z7289 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z7588,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),Z5564,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6554,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3649,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,Z4935,Z1090,Z1090⟩,⟨Z1933,Z5815,Z1933,Z1933⟩,⟨(R u53 Z2759 53),Z6821,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4052 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,(R Z5086 u86 86),Z1311,Z1311⟩,⟨(R u121 Z2128 121),(R Z6130 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z7072 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z651,Z4266,Z651,Z651⟩,⟨(R u32 Z1504 32),Z5287,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 Z2380 106),Z6342,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3098,(R Z7391 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7656,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z916 u86 86),Z4644,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨Z2680,Z6614,Z2680,Z2680⟩⟩,⟨⟨Z301,Z3762,Z301,Z301⟩,⟨Z1151,Z4974,Z1151,Z1151⟩,⟨Z1971,Z5868,Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6901,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z522 91),Z4112,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1373 91),(R Z5146 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2196 47),Z6194,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),(R (R Z7157 u64 64) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4310,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1557 32),Z5352,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6394,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨(R Z3180 u64 64),(R Z7433 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,(R Z7726 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),Z4702,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5706,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2706,Z6668,Z2706,Z2706⟩⟩,⟨⟨Z332,Z3808,Z332,Z332⟩,⟨Z1180,Z5023,Z1180,Z1180⟩,⟨Z2013,Z5998,Z2013,Z2013⟩,⟨(R u120 Z2897 120),Z6936,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4158 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),(R Z5186 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2241 u111 111),Z6254,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3026 121),Z7197,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4416,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u91 Z1598 91),Z5391,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6454,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3259,Z7459,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,Z7512,(R u1 Z13 1)⟩,⟨(R Z756 u111 111),Z4522,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6518,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3616,(R Z7814 u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R Z4915 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z5752,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6779,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5057 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),Z6078,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2922 57),(R Z7015 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4222,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1475,Z5259,Z1475,Z1475⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨Z3086,Z7298,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z7633,(R u65 Z30 65)⟩,⟨Z869,Z4612,Z869,Z869⟩,⟨(R u106 Z1755 106),Z5578,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,(R Z6566 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z225,Z3684,Z225,Z225⟩,⟨Z1098,Z4943,Z1098,Z1098⟩,⟨Z1942,Z5826,Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z6833,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4060,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,(R Z5107 u86 86),Z1319,Z1319⟩,⟨(R u106 Z2173 106),(R Z6142 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2942 121),(R Z7084 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4278,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1511 32),Z5300,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u78 Z2384 78),Z6350,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3102,Z7401,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,(R Z7672 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z941 u27 27),Z4674,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z5679,Z1808,Z1808⟩,⟨(R Z2691 u56 56),Z6630,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z306,Z3778,Z306,Z306⟩,⟨Z1160,Z4991,Z1160,Z1160⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6908,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u91 Z531 91),Z4119,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1377 91),(R Z5160 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z708,Z4378,Z708,Z708⟩,⟨Z1567,Z5361,Z1567,Z1567⟩,⟨(R u47 Z2413 47),Z6406,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3197,Z7438,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,Z7739,(R u4 Z158 4)⟩,⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6682,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1187 32),Z5028,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2026,Z6014,Z2026,Z2026⟩,⟨(R u120 Z2901 120),Z6944,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4168 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1413 32),Z5200,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2261 48),Z6262,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z3036 121),(R Z7226 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z724 47),Z4470,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u32 Z1608 32),Z5396,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2467 48),Z6466,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u120 Z3292 120),Z7466,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R Z7530 u64 64),(R u1 Z17 1)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4542,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u65 Z1700 65),Z5541,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6536,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z182 1),Z3633,(R Z7836 u64 64),(R u1 Z182 1)⟩,⟨(R u117 Z1064 117),(R Z4920 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z5794,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z6784,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5072 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6098 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7033 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4242,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1495,Z5267,Z1495,Z1495⟩,⟨Z2346,Z6322,Z2346,Z2346⟩,⟨Z3090,Z7332,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7643,(R u65 Z34 65)⟩,⟨Z885,Z4619,Z885,Z885⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨Z2663,Z6580,Z2663,Z2663⟩⟩,⟨⟨Z251,Z3726,Z251,Z251⟩,⟨Z1129,Z4949,Z1129,Z1129⟩,⟨Z1949,Z5831,Z1949,Z1949⟩,⟨(R u117 Z2784 117),(R Z6847 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4078,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1336,(R Z5114 u86 86),Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R Z6162 u74 74),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,(R Z7120 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z693 78),Z4291,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1532 78),Z5312,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2394 78),Z6364,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7411,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R Z7684 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z952 91),Z4684,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1816,Z5685,Z1816,Z1816⟩,⟨(R u120 Z2697 120),Z6646,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z317,Z3784,Z317,Z317⟩,⟨Z1169,Z5003,Z1169,Z1169⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6917,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,(R Z4127 u86 86),Z541,Z541⟩,⟨(R u91 Z1385 91),(R Z5167 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2225,(R Z6230 u64 64),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7181,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4392,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u91 Z1590 91),Z5368,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2417 47),Z6426,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3205,Z7444,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,Z7754,(R u68 Z162 68)⟩,⟨(R u68 Z999 68),Z4728,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5727,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R Z6697 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u56 56),Z5034,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2030,(R Z6030 u74 74),Z2030,Z2030⟩,⟨(R u120 Z2905 120),(R Z6970 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4182 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),Z5224,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2272 106),Z6278,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7237 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z734,Z4484,Z734,Z734⟩,⟨(R u32 Z1614 32),Z5409,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z6478,Z2507,Z2507⟩,⟨Z3323,Z7475,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4549,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1734 u42 42),Z5558,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2610,Z6546,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z206 65),Z3642,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1070 u86 86),Z4928,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1917 117),Z5808,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R Z6805 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1300,(R Z5079 u86 86),Z1300,Z1300⟩,⟨(R u121 Z2121 121),(R Z6114 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z639,Z4250,Z639,Z639⟩,⟨Z1499,Z5282,Z1499,Z1499⟩,⟨(R u48 Z2351 48),Z6330,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3094,Z7353,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3441,Z7647,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u86 86),Z4632,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1792,Z5660,Z1792,Z1792⟩,⟨Z2669,Z6602,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z269 78),Z3735,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1137,Z4968,Z1137,Z1137⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z6873 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4092,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1340 u74 74),(R Z5136 u86 86),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6174,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2951 57),(R Z7132 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4303,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5334,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6378,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7424,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3530,(R Z7696 u64 64),(R u4 Z146 4)⟩,⟨Z966,Z4691,Z966,Z966⟩,⟨(R u4 Z1825 4),Z5697,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z6656,Z2701,Z2701⟩⟩,⟨⟨Z327,Z3800,Z327,Z327⟩,⟨Z1176,Z5009,Z1176,Z1176⟩,⟨Z2000,Z5982,Z2000,Z2000⟩,⟨(R u120 Z2890 120),Z6932,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4142 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),(R Z5178 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2237 u111 111),Z6238,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),Z7191,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,Z4404,Z716,Z716⟩,⟨Z1594,Z5382,Z1594,Z1594⟩,⟨(R u47 Z2421 47),Z6442,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,(R Z7765 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4732,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z5738,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z6712 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨(R u48 Z2045 48),Z6046,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u120 Z2909 120),(R Z6981 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z615,Z4190,Z615,Z615⟩,⟨Z1436,Z5232,Z1436,Z1436⟩,⟨(R u106 Z2284 106),Z6296,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,Z7261,Z3072,Z3072⟩⟩,⟨⟨Z742,Z4505,Z742,Z742⟩,⟨(R u32 Z1623 32),Z5417,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,(R Z7482 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z7503,(R u1 Z9 1)⟩,⟨(R Z753 u111 111),Z4518,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5527,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2576,Z6506,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z171 68),Z3613,(R Z7796 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z4910 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5746,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),(R Z6763 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5054,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2066 120),Z6066,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2918 57),(R Z7000 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4210,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1470,Z5250,Z1470,Z1470⟩,⟨Z2320,Z6308,Z2320,Z2320⟩,⟨(R Z3078 u64 64),Z7294,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7596 u64 64),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4600,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5565,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2645,Z6556,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z214 65),Z3651,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,Z4936,Z1093,Z1093⟩,⟨Z1935,Z5816,Z1935,Z1935⟩,⟨(R u53 Z2760 53),Z6825,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4054,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5087 u86 86),Z1313,Z1313⟩,⟨(R u106 Z2163 106),(R Z6132 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),(R Z7073 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4268,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1505,Z5289,Z1505,Z1505⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6344,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3099,(R Z7394 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7659 u64 64),Z88⟩,⟨Z917,Z4646,Z917,Z917⟩,⟨Z1802,Z5675,Z1802,Z1802⟩,⟨Z2681,Z6622,Z2681,Z2681⟩⟩,⟨⟨Z302,Z3763,Z302,Z302⟩,⟨Z1153,Z4976,Z1153,Z1153⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,Z4114,Z523,Z523⟩,⟨(R u91 Z1374 91),(R Z5147 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2198,Z6196,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7162 u64 64) u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨(R u32 Z1561 32),Z5354,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6398 u64 64),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨(R Z3181 u64 64),Z7434,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3540,Z7733,(R u4 Z155 4)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5707,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2709 120),(R Z6670 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z333,Z3823,Z333,Z333⟩,⟨Z1181,Z5024,Z1181,Z1181⟩,⟨Z2016,Z6002,Z2016,Z2016⟩,⟨(R u120 Z2898 120),Z6937,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4159 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5191 u86 86),Z1394,Z1394⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z7198,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4418,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1599,Z5392,Z1599,Z1599⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6456,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨(R Z3260 u111 111),(R Z7460 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z7520,(R u1 Z14 1)⟩,⟨(R Z757 u111 111),Z4524,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6526,Z2599,Z2599⟩⟩,⟨⟨Z175,Z3617,(R Z7822 u64 64),Z175⟩,⟨(R u53 Z1032 53),(R Z4916 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z5790,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5065 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R Z7021 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4230,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,Z5260,Z1476,Z1476⟩,⟨(R Z2342 u111 111),Z6316,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3087,Z7300,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z7634,(R u65 Z31 65)⟩,⟨Z875,Z4614,Z875,Z875⟩,⟨Z1761,Z5579,Z1761,Z1761⟩,⟨Z2659,(R Z6568 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z228,Z3689,Z228,Z228⟩,⟨Z1100,Z4944,Z1100,Z1100⟩,⟨Z1944,Z5827,Z1944,Z1944⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6837,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4066,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,(R Z5109 u86 86),Z1325,Z1325⟩,⟨(R u106 Z2174 106),(R Z6146 u74 74),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2943 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4282,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1513 32),Z5302,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2391 106),Z6354,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3105,Z7402,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,(R Z7677 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z942 u27 27),Z4676,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,Z5681,Z1813,Z1813⟩,⟨(R Z2692 u56 56),Z6632,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z307,Z3780,Z307,Z307⟩,⟨Z1161,Z4993,Z1161,Z1161⟩,⟨Z1976,(R Z5958 u74 74),Z1976,Z1976⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6910,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z532,Z4120,Z532,Z532⟩,⟨(R u91 Z1379 91),(R Z5162 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨(R u121 Z2979 121),Z7173,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z709 47),Z4380,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1568,Z5362,Z1568,Z1568⟩,⟨(R u47 Z2414 47),Z6412,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3199,Z7440,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3564,(R Z7740 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z987 4),Z4722,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5722,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R Z6686 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1190 32),Z5030,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2027 u111 111),Z6022,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2902 120),(R Z6945 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4170 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),Z5205,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2266 u42 42),Z6266,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),Z7228,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 Z725 47),Z4478,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u32 Z1609 32),Z5405,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u48 Z2469 48),Z6470,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u120 Z3295 120),(R Z7467 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z7538 u64 64),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4544,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1706,Z5551,Z1706,Z1706⟩,⟨Z2607,Z6538,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z186 1),Z3635,(R Z7839 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z4921,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1911 117),Z5795,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z6789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5074 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7036 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4243,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,Z5277,Z1496,Z1496⟩,⟨(R Z2347 u111 111),Z6324,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3091,Z7333,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z7644,Z35⟩,⟨Z888,Z4620,Z888,Z888⟩,⟨Z1788,Z5654,Z1788,Z1788⟩,⟨Z2665,Z6586,Z2665,Z2665⟩⟩,⟨⟨(R Z253 u14 14),Z3729,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1132,Z4950,Z1132,Z1132⟩,⟨Z1952,Z5835,Z1952,Z1952⟩,⟨(R u117 Z2785 117),Z6852,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,⟨(R Z1337 u74 74),(R Z5129 u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6166 u64 64) u74 74),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2947 57),(R Z7126 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4294,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1533,Z5328,Z1533,Z1533⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6366,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7413,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3506,(R Z7687 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1817,Z5686,Z1817,Z1817⟩,⟨(R u120 Z2698 120),(R Z6650 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z321,Z3794,Z321,Z321⟩,⟨Z1172,Z5004,Z1172,Z1172⟩,⟨(R u47 Z1986 47),Z5972,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2846 117),Z6923,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,(R Z4128 u86 86),Z546,Z546⟩,⟨(R u91 Z1386 91),(R Z5169 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2230,(R Z6232 u64 64),Z2230,Z2230⟩,⟨Z2999,(R Z7187 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z713,Z4398,Z713,Z713⟩,⟨(R u91 Z1591 91),Z5370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 Z2418 47),Z6428,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3206,Z7446,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3585,(R Z7758 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z4729,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5729,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z6698 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),Z5035,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2031,Z6034,Z2031,Z2031⟩,⟨(R u120 Z2906 120),Z6972,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4184 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),Z5226,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2276,(R Z6290 u64 64),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7247 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z736,Z4490,Z736,Z736⟩,⟨(R u32 Z1617 32),Z5411,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6480,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3327,Z7477,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,Z7568,(R u65 Z23 65)⟩,⟨Z811,Z4550,Z811,Z811⟩,⟨Z1735,Z5560,Z1735,Z1735⟩,⟨Z2611,Z6548,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3644,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨Z1919,Z5809,Z1919,Z1919⟩,⟨(R u117 Z2752 117),(R Z6817 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3903 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5080 u86 86),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z6118 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z640,Z4252,Z640,Z640⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨Z2356,Z6332,Z2356,Z2356⟩,⟨Z3095,(R Z7361 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3443,Z7648,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),Z4638,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1794,Z5661,Z1794,Z1794⟩,⟨Z2670,Z6606,Z2670,Z2670⟩⟩,⟨⟨(R Z277 u86 86),Z3739,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1143,Z4970,Z1143,Z1143⟩,⟨Z1965,Z5861,Z1965,Z1965⟩,⟨(R u53 Z2818 53),(R Z6877 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z518 u27 27),Z4098,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1368 91),(R Z5137 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6176,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2953 57),(R (R Z7136 u64 64) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z4304,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨Z1553,Z5337,Z1553,Z1553⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6380,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7425,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3531,Z7701,(R u4 Z147 4)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨(R u4 Z1827 4),Z5700,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2703 120),Z6658,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z328,Z3801,Z328,Z328⟩,⟨Z1177,Z5010,Z1177,Z1177⟩,⟨Z2004,Z5986,Z2004,Z2004⟩,⟨(R u120 Z2891 120),Z6933,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4146 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),(R Z5180 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2238 u111 111),Z6242,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),Z7192,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z717,Z4410,Z717,Z717⟩,⟨Z1595,Z5385,Z1595,Z1595⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z6446 u64 64),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨(R u47 Z3231 47),Z7451,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,(R Z7768 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R Z4904 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z5740,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6717,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5046,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u56 56),Z6050,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2910 120),Z6984,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z620 u14 14),Z4192,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1446 u96 96),Z5233,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2293 u112 112),Z6298,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3073 u64 64),(R Z7271 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z743,Z4506,Z743,Z743⟩,⟨(R u32 Z1627 32),Z5521,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R Z7485 u64 64),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,Z7504,(R u1 Z11 1)⟩,⟨(R Z754 u111 111),Z4520,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1659,Z5529,Z1659,Z1659⟩,⟨Z2581,Z6510,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z172 68),Z3614,(R Z7807 u64 64),(R u68 Z172 68)⟩,⟨Z1018,(R Z4912 u86 86),Z1018,Z1018⟩,⟨(R u53 Z1879 53),Z5750,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6767,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5055,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),Z6070,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2920 57),Z7005,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4218,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1471,Z5256,Z1471,Z1471⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨Z3084,Z7296,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R Z7626 u64 64),(R u65 Z28 65)⟩,⟨Z859,Z4604,Z859,Z859⟩,⟨(R u106 Z1749 106),Z5575,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,Z6562,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z218 65),Z3675,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1095,Z4938,Z1095,Z1095⟩,⟨Z1937,Z5823,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z6828 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4056,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R Z5104 u86 86),Z1315,Z1315⟩,⟨(R u106 Z2164 106),(R Z6138 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),(R Z7077 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4270,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,Z5290,Z1507,Z1507⟩,⟨Z2382,(R Z6346 u64 64),Z2382,Z2382⟩,⟨Z3100,Z7399,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,Z7663,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z938 u27 27),Z4647,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,Z5677,Z1803,Z1803⟩,⟨(R Z2688 u56 56),(R Z6626 u64 64),(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z303,Z3775,Z303,Z303⟩,⟨Z1154,Z4977,Z1154,Z1154⟩,⟨Z1973,Z5895,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6905,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u91 Z525 91),Z4116,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1375 91),(R Z5157 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2207 47),Z6202,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2976 121),(R (R Z7166 u64 64) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4374,Z706,Z706⟩,⟨(R u32 Z1562 32),Z5357,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z6400 u64 64),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨(R Z3182 u64 64),Z7435,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3547,Z7735,(R u4 Z156 4)⟩,⟨(R u4 Z982 4),Z4706,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5717,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2710 120),(R Z6672 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1182,Z5026,Z1182,Z1182⟩,⟨(R Z2024 u111 111),Z6006,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2899 120),Z6939,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4160 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1407 32),(R Z5192 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2248 48),Z6258,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3028 121),Z7200,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z722,Z4419,Z722,Z722⟩,⟨(R Z1603 u96 96),Z5394,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6458,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨(R Z3263 u111 111),Z7461,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7522,(R u1 Z15 1)⟩,⟨Z758,Z4532,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5537,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,(R Z6530 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z176 1),Z3619,(R Z7826 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),(R Z4918 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5791,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6782,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5067 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),(R Z7026 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4234,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1484,Z5263,Z1484,Z1484⟩,⟨(R Z2344 u111 111),Z6318,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3088,Z7305,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7639,(R u65 Z32 65)⟩,⟨Z879,Z4616,Z879,Z879⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨Z2660,Z6570,Z2660,Z2660⟩⟩,⟨⟨(R Z249 u14 14),Z3690,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1101,Z4946,Z1101,Z1101⟩,⟨Z1945,Z5829,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6838 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z464 u42 42),Z4068,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1329,(R Z5112 u86 86),Z1329,Z1329⟩,⟨(R u106 Z2176 106),(R Z6148 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2944 121),(R Z7108 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4284,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1515 32),Z5306,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6358,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7407,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,(R Z7681 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z945 91),Z4682,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1814,Z5682,Z1814,Z1814⟩,⟨(R u120 Z2693 120),Z6634,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z315,Z3782,Z315,Z315⟩,⟨Z1163,Z4999,Z1163,Z1163⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6913,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4122 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),(R Z5164 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7178,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z710,Z4388,Z710,Z710⟩,⟨Z1569,Z5365,Z1569,Z1569⟩,⟨(R u47 Z2415 47),Z6418,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3200,Z7442,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3566,(R Z7747 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4726,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z5723,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2723 53),(R Z6688 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1193 32),Z5031,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2028 u111 111),(R Z6026 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u120 Z2903 120),Z6948,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4172 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1422 91),Z5207,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2270 106),Z6270,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7229,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z732,Z4480,Z732,Z732⟩,⟨(R u32 Z1611 32),Z5406,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u48 Z2472 48),Z6472,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u120 Z3301 120),Z7472,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7545 u64 64),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),Z4546,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨Z2608,Z6542,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z188 1),Z3637,(R Z7845 u64 64),(R u1 Z188 1)⟩,⟨(R u117 Z1067 117),Z4923,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),Z5804,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),(R Z6792 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5076 u86 86),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6110 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),(R Z7038 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,Z4246,Z637,Z637⟩,⟨Z1497,Z5279,Z1497,Z1497⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨Z3092,(R Z7342 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3428,Z7645,(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,Z4626,Z899,Z899⟩,⟨Z1789,Z5655,Z1789,Z1789⟩,⟨Z2666,(R Z6598 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),Z3732,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1134,Z4951,Z1134,Z1134⟩,⟨Z1957,Z5836,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z6855 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4088,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1338 u74 74),(R Z5130 u86 86),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z6168 u64 64) u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2948 57),(R (R Z7127 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4296,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1536 78),Z5329,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6370,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,Z7688,(R u4 Z144 4)⟩,⟨(R u91 Z958 91),Z4689,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R u120 Z2699 120),(R Z6652 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z322,Z3795,Z322,Z322⟩,⟨Z1174,Z5006,Z1174,Z1174⟩,⟨(R u47 Z1992 47),Z5974,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u117 Z2847 117),Z6925,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4134 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R Z5170 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z7189,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z714 47),Z4400,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u91 Z1592 91),Z5371,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2419 47),Z6430,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3207,Z7447,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3586,Z7759,(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),Z4730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5730,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R Z6700 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1218 120),Z5042,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u48 Z2032 48),Z6038,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 Z2907 120),Z6973,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4186 u86 86),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u91 Z1430 91),Z5227,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2278,(R Z6292 u64 64),Z2278,Z2278⟩,⟨Z3052,Z7248,Z3052,Z3052⟩⟩,⟨⟨Z737,Z4494,Z737,Z737⟩,⟨(R u32 Z1618 32),Z5415,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6486,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R Z7478 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R Z7577 u64 64),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4552,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5561,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z6550,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1087,Z4932,Z1087,Z1087⟩,⟨Z1924,Z5810,Z1924,Z1924⟩,⟨Z2753,Z6819,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),(R Z4050 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R Z5082 u86 86),Z1305,Z1305⟩,⟨(R u121 Z2125 121),(R Z6122 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z7070 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z641,Z4258,Z641,Z641⟩,⟨(R u32 Z1501 32),Z5284,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u48 Z2362 48),Z6334,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3096,(R Z7369 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3445,Z7650,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4640,Z914,Z914⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨Z2674,Z6608,Z2674,Z2674⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨Z1146,Z4971,Z1146,Z1146⟩,⟨Z1966,Z5862,Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R Z6880 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z519 u27 27),Z4102,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1370 91),(R Z5142 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7141 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4306,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1555 32),Z5338,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6382,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3158,Z7429,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),Z4698,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5701,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2704 120),Z6660,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z329,Z3803,Z329,Z329⟩,⟨Z1178,Z5011,Z1178,Z1178⟩,⟨Z2007,Z5990,Z2007,Z2007⟩,⟨(R u120 Z2893 120),Z6934,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4154 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),(R Z5181 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6246,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z7193,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z718 47),Z4412,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u91 Z1596 91),Z5387,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z6448 u64 64),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,⟨(R Z3233 u64 64),(R Z7452 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,(R Z7775 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4905 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5742,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z6730 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),Z5048,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2059 120),Z6054,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2911 120),Z6990,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z621 u14 14),Z4198,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1447,Z5234,Z1447,Z1447⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z745,Z4507,Z745,Z745⟩,⟨(R (R u32 Z1628 32) u64 64),Z5523,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6494,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,(R Z7488 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R Z7511 u64 64),(R u1 Z12 1)⟩,⟨(R Z755 u111 111),Z4521,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6512,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z173 68),Z3615,(R Z7811 u64 64),(R u68 Z173 68)⟩,⟨Z1023,(R Z4913 u86 86),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5751,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),(R Z6778 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2072 120),Z6074,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2921 57),(R Z7008 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4220,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1472,Z5257,Z1472,Z1472⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨Z3085,Z7297,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7629 u64 64),(R u65 Z29 65)⟩,⟨Z864,Z4611,Z864,Z864⟩,⟨(R u106 Z1752 106),Z5576,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,Z6564,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),Z3677,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1097,Z4941,Z1097,Z1097⟩,⟨Z1939,Z5825,Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z6831,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z436 u74 74),Z4058,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1316,(R Z5106 u86 86),Z1316,Z1316⟩,⟨(R u106 Z2167 106),(R Z6140 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2941 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4272,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1509,Z5291,Z1509,Z1509⟩,⟨(R u78 Z2383 78),(R Z6348 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3101,Z7400,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,(R Z7666 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,Z4648,Z940,Z940⟩,⟨Z1805,Z5678,Z1805,Z1805⟩,⟨(R Z2689 u56 56),(R Z6628 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z304,Z3776,Z304,Z304⟩,⟨Z1158,Z4978,Z1158,Z1158⟩,⟨Z1974,Z5947,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6907,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u91 Z529 91),Z4118,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1376 91),(R Z5159 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2213,Z6206,Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R (R Z7169 u64 64) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4376,Z707,Z707⟩,⟨(R u32 Z1563 32),Z5360,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2412 47),Z6402,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3183,Z7436,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,Z7736,(R u4 Z157 4)⟩,⟨(R u4 Z984 4),Z4707,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z6674,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),Z5027,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2025 u111 111),Z6008,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2900 120),Z6942,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4166 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1412 32),Z5194,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2259 48),Z6260,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7201 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u47 Z723 47),Z4420,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u32 Z1607 32),Z5395,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2465 48),Z6462,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3291,Z7462,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7525,(R u1 Z16 1)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4536,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u65 Z1698 65),Z5539,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R Z6532 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z180 1),Z3620,Z7833,(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R Z4919 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z5793,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5071 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),Z6094,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z7030 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4236,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨(R Z2345 u111 111),Z6320,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3089,(R Z7306 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R Z7642 u64 64),(R u65 Z33 65)⟩,⟨Z882,Z4618,Z882,Z882⟩,⟨Z1782,Z5585,Z1782,Z1782⟩,⟨Z2661,Z6578,Z2661,Z2661⟩⟩,⟨⟨(R Z250 u14 14),Z3719,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1102,Z4947,Z1102,Z1102⟩,⟨Z1948,Z5830,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6839,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4074,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1335 u74 74),(R Z5113 u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u106 Z2179 106),(R Z6154 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2945 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4290,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1518,Z5311,Z1518,Z1518⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6362,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,Z7683,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z948 91),Z4683,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,Z5684,Z1815,Z1815⟩,⟨Z2694,Z6638,Z2694,Z2694⟩⟩,⟨⟨Z316,Z3783,Z316,Z316⟩,⟨Z1165,Z5000,Z1165,Z1165⟩,⟨(R u47 Z1982 47),Z5966,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2844 117),(R Z6916 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4126 u86 86),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1384 91),(R Z5166 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7179,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4390,Z711,Z711⟩,⟨Z1573,Z5367,Z1573,Z1573⟩,⟨(R u47 Z2416 47),Z6422,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3203,(R Z7443 u64 64),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3568,(R Z7753 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z990 4),Z4727,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5724,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6694,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),Z5033,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2029 u111 111),(R Z6028 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2904 120),(R Z6958 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4178 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),Z5223,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2271 106),Z6272,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3039 121),Z7234,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z733,Z4482,Z733,Z733⟩,⟨(R u32 Z1612 32),Z5407,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6474,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7474,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨(R u78 Z786 78),Z4548,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1724,Z5556,Z1724,Z1724⟩,⟨Z2609,Z6544,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3641,(R Z7851 u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z4926,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6797,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3884,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1299,(R Z5077 u86 86),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6112 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),(R Z7048 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z638,Z4248,Z638,Z638⟩,⟨Z1498,Z5280,Z1498,Z1498⟩,⟨(R u48 Z2350 48),Z6328,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3093,(R Z7352 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3430,Z7646,(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,Z4628,Z905,Z905⟩,⟨Z1790,Z5658,Z1790,Z1790⟩,⟨Z2668,(R Z6600 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z263 78),Z3733,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1135,Z4967,Z1135,Z1135⟩,⟨Z1961,Z5837,Z1961,Z1961⟩,⟨Z2806,(R Z6862 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,⟨(R Z1339 u74 74),(R Z5132 u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6170,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2950 57),(R Z7128 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4302,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u78 Z1545 78),Z5332,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6374,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7423,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3528,Z7691,(R u4 Z145 4)⟩,⟨(R u91 Z961 91),Z4690,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),Z5696,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z6654,Z2700,Z2700⟩⟩,⟨⟨Z323,Z3799,Z323,Z323⟩,⟨Z1175,Z5007,Z1175,Z1175⟩,⟨(R u47 Z1995 47),Z5978,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2848 117),(R Z6931 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4136 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R Z5171 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2236 u111 111),Z6236,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),Z7190,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z715 47),Z4402,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1593,Z5372,Z1593,Z1593⟩,⟨(R u47 Z2420 47),Z6434,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3209,Z7448,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,(R Z7762 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4731,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5731,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R Z6710 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5044,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u48 Z2041 48),Z6042,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2908 120),Z6978,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z599,(R Z4188 u86 86),Z599,Z599⟩,⟨Z1435,Z5230,Z1435,Z1435⟩,⟨(R u106 Z2282 106),Z6294,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3061,(R Z7256 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z739,Z4502,Z739,Z739⟩,⟨(R u32 Z1620 32),Z5416,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z7479,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R Z7587 u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4592,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z5563,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,Z6552,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3647,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,Z4934,Z1088,Z1088⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6820,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4051 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z5085 u86 86),Z1310,Z1310⟩,⟨(R u121 Z2126 121),(R Z6126 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R Z7071 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,Z4260,Z644,Z644⟩,⟨(R u32 Z1502 32),Z5286,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 Z2379 106),Z6336,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3097,(R Z7387 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,(R Z7651 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z915 u86 86),Z4642,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1797,Z5672,Z1797,Z1797⟩,⟨Z2675,Z6610,Z2675,Z2675⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1150,Z4973,Z1150,Z1150⟩,⟨Z1968,Z5867,Z1968,Z1968⟩,⟨(R u53 Z2820 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,⟨(R u91 Z1372 91),(R Z5145 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2194 47),Z6186,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),(R (R Z7151 u64 64) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4308,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1556 32),Z5339,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6386,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨(R Z3179 u64 64),Z7430,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7710,(R u4 Z153 4)⟩,⟨(R u4 Z976 4),Z4700,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5705,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2705 120),Z6666,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z330,Z3806,Z330,Z330⟩,⟨Z1179,Z5021,Z1179,Z1179⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R u120 Z2895 120),Z6935,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4157 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R Z5182 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2240 u111 111),Z6250,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3013 57),Z7195,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z719,Z4414,Z719,Z719⟩,⟨(R u91 Z1597 91),Z5389,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6450,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,⟨(R Z3258 u111 111),Z7457,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,Z7778,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z4907 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z5744,Z1865,Z1865⟩,⟨(R u117 Z2737 117),(R Z6734 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z5049,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6991 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4200,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨(R u47 Z2296 47),Z6304,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R Z3075 u64 64),(R Z7286 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z748,Z4508,Z748,Z748⟩,⟨(R (R u32 Z1629 32) u64 64),Z5524,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2560,Z6498,Z2560,Z2560⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39195 ok39195)
