import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s22507 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064618741814) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1022425976460066828) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 7010456380421731205134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023651)) (node (node (lf 10403045515) (lf 8043699237328807100446) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 124804636344342) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 82469546360854) (lf 135804116066455) (lf 135804116066455)) (lf 1148555359906676926)) (node (node (lf 118209782210711) (lf 9371981916323250487348) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325111) (lf 1022408385884373028) (lf 12819325111) (lf 12819325111)) (node (lf 140202699579551) (lf 127550328897568) (lf 140202699579551) (lf 140202699579551)) (lf 3473717)) (node (node (lf 52228882915351) (lf 963886876543598676) (lf 52228882915351) (lf 52228882915351)) (node (lf 15638012103) (lf 124807723843652) (lf 15638012103) (lf 15638012103)) (lf 128108541542600) (lf 3514795))) (node (node (node (lf 1597579) (lf 116557159006292) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 738668410858405902) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7010510423617259749390) (lf 6107619411) (lf 6107619411)) (lf 958517)) (node (node (lf 13892837519) (lf 1035914783230836766) (lf 13892837519) (lf 13892837519)) (node (lf 11511308765289750265880) (lf 82470016614422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564368537) (lf 8191183113528157863958) (lf 14564368537) (lf 14564368537)) (lf 3260681)) (node (node (lf 5973155865) (lf 1026920778652483638) (lf 5973155865) (lf 5973155865)) (node (lf 14161633475) (lf 1022420480646676518) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 7674701309857208188966) (lf 1892579) (lf 1892579)) (lf 3350935)) (node (node (lf 999886538786652302) (lf 1144031961552978006) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14698537163) (lf 1022439175163199568) (lf 14698537163) (lf 14698537163)) (lf 1941675) (lf 3391851))) (node (node (node (lf 581639) (lf 8053981189) (lf 581639) (lf 581639)) (node (lf 33538661720085) (lf 78071970103310) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 6789077440436839301140) (lf 51132995510293) (lf 51132995510293)) (lf 7986667575)) (node (node (lf 10403111059) (lf 1026938369496236076) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 1022425977399590938) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 855768595756744730) (lf 6241869909) (lf 6241869909)) (lf 3227925)) (node (node (lf 10671579275) (lf 981886981401952314) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 891813887933464632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 8191291221909447508030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408207)) (node (node (lf 29140078370853) (lf 137998239555598) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 8559955859918876213260) (lf 130306155323589) (lf 130306155323589)) (lf 892973) (lf 3219847))) (node (node (node (lf 79791760605869320014184452) (lf 1144001175226777630) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1499191) (lf 846758100450377748) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 7674737328758622568468) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 958525)) (node (node (lf 14295670933) (lf 8043708256622689763380) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 104460248924192) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 999900278654697504) (lf 14967070935) (lf 14967070935)) (lf 3326241)) (node (node (lf 12617728140) (lf 981896876469731404) (lf 12617728140) (lf 12617728140)) (node (lf 8486466157489772093574) (lf 1044959920737026108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66527500755045) (lf 3490135)) (node (node (lf 12282290339) (lf 693631315072991244) (lf 12282290339) (lf 12282290339)) (node (lf 100949364644900102929465414) (lf 7010429358823966933006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856913489) (lf 963857190736281630)))) (node (node (node (node (lf 548875) (lf 963872583764852794) (lf 548875) (lf 548875)) (node (lf 1400999) (lf 76972458475532) (lf 1400999) (lf 1400999)) (node (lf 44535523155985) (lf 8559982882616152113166) (lf 44535523155985) (lf 44535523155985)) (lf 2056403)) (node (node (lf 1155085) (lf 927828392173748254) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1022408384944848918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 6936714444521079078934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 991345)) (node (node (lf 7896026205551489900678) (lf 837769593765707830) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325175) (lf 1022420480512458788) (lf 17114325175) (lf 17114325175)) (node (lf 14899937488) (lf 846766896073637924) (lf 14899937488) (lf 14899937488)) (lf 3211577)) (node (node (lf 52228882882575) (lf 9371972926716181774420) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564335817) (lf 1044959921273897028) (lf 14564335817) (lf 14564335817)) (lf 893027) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 117655797940229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170915) (lf 828740403405979662) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 8560117990604973473806) (lf 14295916739) (lf 14295916739)) (lf 16443547861)) (node (node (lf 5435957263) (lf 1144001175227400222) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 1044959918186889238) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 8191201127926667378710) (lf 51133398278171) (lf 51133398278171)) (lf 3195149)) (node (node (lf 12416393365) (lf 100063612108854) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 1022425978204897318) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 7674701319752812838968) (lf 57731139018789) (lf 57731139018789)) (lf 3260741)) (node (node (lf 1297054836638023696) (lf 1144034160576168026) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8043708269824413548682) (lf 122052435230812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859787) (lf 3539307))) (node (node (node (lf 1630343) (lf 139646433361925) (lf 1630343) (lf 1630343)) (node (lf 101716973740181) (lf 1044959917650018318) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 8559982885914686996500) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 14161240211) (lf 119854821228588) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 84669039869978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 999883785980084250) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 14698111123) (lf 1035930176930496570) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990211) (lf 1044936275599843384) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 8560181070686570725444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 125906229436579) (lf 137999715950628) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062963875027697860) (lf 7010438364923710062604) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584211047) (lf 3441021))) (node (node (node (lf 1646725) (lf 810734802398773278) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 1022424877485293588) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 7305604289999667413014) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 47832447049751) (lf 8412670159695316156468) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216672799) (lf 108858295500832) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967038159) (lf 936853181466918944) (lf 14967038159) (lf 14967038159)) (lf 3309861)) (node (node (lf 18144022454295) (lf 8412679181188222074958) (lf 18144022454295) (lf 18144022454295)) (node (lf 5436416071) (lf 1022425979815510078) (lf 5436416071) (lf 5436416071)) (lf 62129454243881) (lf 3277145)) (node (node (lf 1035927981061849222) (lf 738667311346778124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858300615) (lf 5682272792713718054926) (lf 114912858300615) (lf 114912858300615)) (lf 974947) (lf 86870345056286)))) (node (node (node (node (lf 1138821) (lf 963883579015348302) (lf 1138821) (lf 1138821)) (node (lf 1368207) (lf 666610816820346894) (lf 1368207) (lf 1368207)) (node (lf 12396716465226540187664) (lf 891790796242812942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1728691)) (node (node (lf 112159649513604) (lf 8412679154799943008286) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651826838) (lf 882787996981035030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 8560027923010472411158) (lf 66526426882133) (lf 66526426882133)) (lf 3293443)) (node (node (lf 2214797335) (lf 9371873831031705026614) (lf 2214797335) (lf 2214797335)) (node (lf 1548473) (lf 1022424878559035428) (lf 1548473) (lf 1548473)) (node (lf 14899937488) (lf 8560145024297365651492) (lf 14899937488) (lf 14899937488)) (lf 3326265)) (node (node (lf 87421577519247) (lf 981902374027870294) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302231115) (lf 108858295681094) (lf 5302231115) (lf 5302231115)) (lf 909355) (lf 3457383))) (node (node (node (lf 565253) (lf 119855693889626) (lf 565253) (lf 565253)) (node (lf 12282388627) (lf 1022421578547707918) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7305766415188206534670) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 1204243) (lf 1026920777309929516) (lf 1204243) (lf 1204243)) (node (lf 34638710399019) (lf 1022407285701640218) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765561280206010400794) (lf 855766398747000854) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162383)) (node (node (lf 1269787) (lf 8043708259921224646714) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1022439172344627238) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 972878680756518968) (lf 130307766132933) (lf 130307766132933)) (lf 3211591)) (node (node (lf 1297054836638023696) (lf 125352379547748) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 51132727140365) (lf 1044959923018727518) (lf 51132727140365) (lf 51132727140365)) (lf 7584194661) (lf 3391859))) (node (node (node (lf 335877) (lf 139646433427461) (lf 335877) (lf 335877)) (node (lf 134702591025301) (lf 1022401787740766228) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 81370034733076) (lf 119311307415701) (lf 119311307415701)) (lf 8121032793)) (node (node (lf 10182981044251920580612) (lf 1144040757645852716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064504365) (lf 90166597550112) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 8560181047596826542106) (lf 69825364451407) (lf 69825364451407)) (lf 3326231)) (node (node (lf 8043618172539877081226) (lf 9371873843126332932172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821732469624815622) (lf 882808887701962812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108608413863) (lf 3342673)) (node (node (lf 1026919682161262724) (lf 138001863434308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 76971988221964) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449927759) (lf 3383707))) (node (node (node (lf 1006739467) (lf 8486322015906839314462) (lf 1006739467) (lf 1006739467)) (node (lf 93696104703966975552176150) (lf 972858890016981012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 8191048005539336503318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523604031)) (node (node (lf 84023517546408279848181766) (lf 963869284357554228) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325087) (lf 118753900298272) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 936856480001851424) (lf 14966972575) (lf 14966972575)) (lf 3260711)) (node (node (lf 18144022421519) (lf 1026933972792016974) (lf 18144022421519) (lf 18144022421519)) (node (lf 5973286981) (lf 1022439173955239998) (lf 5973286981) (lf 5973286981)) (lf 66527500738633) (lf 3391835)) (node (node (lf 3825541157) (lf 828739303894351884) (lf 3825541157) (lf 3825541157)) (node (lf 131406606508239) (lf 6936651389728249266190) (lf 131406606508239) (lf 131406606508239)) (lf 811059) (lf 1144013269854748677)))) (node (node (node (node (lf 1335431) (lf 113258758340686) (lf 1335431) (lf 1335431)) (node (lf 1958031) (lf 693632414584619022) (lf 1958031) (lf 1958031)) (node (lf 114912791199944) (lf 1044913185855111182) (lf 114912791199944) (lf 114912791199944)) (lf 8121131093)) (node (node (lf 81605370651179753903570950) (lf 981871587702292510) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772813337) (lf 936831192509579286) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384981) (lf 7010591492808599076886) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 3825410069) (lf 963870383869182006) (lf 3825410069) (lf 3825410069)) (node (lf 13624713411) (lf 1044925280483565604) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 7674674288259443916838) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 105014031999119) (lf 1035945570093285462) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758980291) (lf 1044959921408114758) (lf 13758980291) (lf 13758980291)) (lf 13355938164704931299370) (lf 3260777))) (node (node (node (lf 1613957) (lf 126451354222597) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 1022425976594284558) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8560145012202737745934) (lf 1744981) (lf 1744981)) (lf 8523800663)) (node (node (lf 5570207763) (lf 1144026463994478636) (lf 5570207763) (lf 5570207763)) (node (lf 11584834534455803985946) (lf 846761398985261082) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1126021967331803290) (lf 8560226081394077073430) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293455)) (node (node (lf 50031738707987) (lf 9371900854828492554298) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 1022420481854636088) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 8560262131081817030716) (lf 128108474179749) (lf 128108474179749)) (lf 3342663)) (node (node (lf 11208532131) (lf 1144040757645934694) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 666609712812425228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 893029) (lf 3539315))) (node (node (node (lf 598033) (lf 819741997224263710) (lf 598033) (lf 598033)) (node (lf 9002857885867424759956) (lf 1022407285298987028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972894631594852500) (lf 6936714443421567451156) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089211)) (node (node (lf 117110136283283) (lf 819754096281436212) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107381) (lf 101161713991712) (lf 12685107381) (lf 12685107381)) (node (lf 52232641437727) (lf 1044925280483049504) (lf 52232641437727) (lf 52232641437727)) (lf 3211553)) (node (node (lf 12684796045) (lf 9371900864724097204300) (lf 12684796045) (lf 12684796045)) (node (lf 127008023109831) (lf 972880880249536572) (lf 127008023109831) (lf 127008023109831)) (lf 9076843046387410583718) (lf 3490133)) (node (node (lf 10847144904496058220550) (lf 666609717308719116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523106831) (lf 8560172032700990390284) (lf 44535523106831) (lf 44535523106831)) (lf 1958119) (lf 3539327))) (node (node (node (lf 9597722763) (lf 837756399626174494) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091735) (lf 1044959918052671508) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 855766396733489174) (lf 119311441649815) (lf 119311441649815)) (lf 140203773386943)) (node (node (lf 118209782161559) (lf 1026919678603984948) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 122052435230752) (lf 17114325175) (lf 17114325175)) (node (lf 122610245099679) (lf 1044943972181000224) (lf 122610245099679) (lf 122610245099679)) (lf 3440941)) (node (node (lf 52229017165839) (lf 1144027563506466894) (lf 52229017165839) (lf 52229017165839)) (node (lf 7047159881) (lf 1022431477776384068) (lf 7047159881) (lf 7047159881)) (lf 108807751456828358694338600) (lf 3539291)) (node (node (lf 3959791659) (lf 1022421578413490188) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 675618015605342222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056437) (lf 927841587856785462))))) (node (node (node (node (node (lf 286725) (lf 100064484589622) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 1022431474018287628) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 7305604285601620901902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023635)) (node (node (lf 11476885643) (lf 918821193455861790) (lf 11476885643) (lf 11476885643)) (node (lf 105015642742935) (lf 738672808904917014) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 999881586956828694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9408965512754617893054)) (node (node (lf 6715326495144419672198) (lf 98964100481076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325087) (lf 828752498033885220) (lf 12819325087) (lf 12819325087)) (node (lf 140202699514015) (lf 828752497564123172) (lf 140202699514015) (lf 140202699514015)) (lf 3408183)) (node (node (lf 34636696870927) (lf 8412697198885266473044) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399365) (lf 999906876060319812) (lf 14027399365) (lf 14027399365)) (lf 15638249672) (lf 3375461))) (node (node (node (lf 1335443) (lf 1026938371845161046) (lf 1335443) (lf 1335443)) (node (lf 3691405347) (lf 1022407284896333838) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 7010591488410552565774) (lf 5839151171) (lf 5839151171)) (lf 7852564565)) (node (node (lf 927828394254614662) (lf 1035914783767707678) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11511308765289616048152) (lf 124804636835862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 977398781112287384) (lf 8560117995003019984918) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293449)) (node (node (lf 10268893333) (lf 9371972910223507357750) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 882796793074057254) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 7010609525898806263864) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 8486529214475047567450) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893197963) (lf 1044959922079203408) (lf 13893197963) (lf 13893197963)) (lf 1958115) (lf 3441003))) (node (node (node (lf 1171591) (lf 8926462064) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337380) (lf 124804099964942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 7010438369321756573716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 12013723795) (lf 1144031961552699436) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 936833391532834842) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 891797393312579610) (lf 6241869901) (lf 6241869901)) (lf 3277077)) (node (node (lf 12550660251) (lf 8486529196882861523002) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172895966150788) (lf 1022431476971077688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 8560226103384309628990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440975)) (node (node (lf 55528894341157) (lf 137998642208788) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 675616912067182604) (lf 114912724033677) (lf 114912724033677)) (lf 7315497005) (lf 3375485))) (node (node (node (lf 1253511) (lf 6715425577628246376478) (lf 1253511) (lf 1253511)) (node (lf 34638441930791) (lf 1022420479438716948) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 8560226080294565445652) (lf 1761367) (lf 1761367)) (lf 893021)) (node (node (lf 7822230218758660702340) (lf 927840486801653812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576148511) (lf 124807320944672) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070927) (lf 1044936275599491104) (lf 14967070927) (lf 14967070927)) (lf 3178789)) (node (node (lf 103364428988556) (lf 112158240014412) (lf 103364428988556) (lf 103364428988556)) (node (lf 8486466157489704943750) (lf 882809987213590590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273498697) (lf 3178841)) (node (node (lf 15503515811) (lf 1022401787203895308) (lf 15503515811) (lf 15503515811)) (node (lf 100949364644900102929465358) (lf 7674512145478718750734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584161873) (lf 981871589245796382)))) (node (node (node (node (lf 286739) (lf 102263641997370) (lf 286739) (lf 286739)) (node (lf 1564843) (lf 1022439170599796748) (lf 1564843) (lf 1564843)) (node (lf 62127843434569) (lf 828740400520101902) (lf 62127843434569) (lf 62127843434569)) (lf 2056371)) (node (node (lf 9887652990688889487364) (lf 927828392710619166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 828744801452490774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 7674584207470803320854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 837769594302578742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 855774095798157348) (lf 17114325151) (lf 17114325151)) (node (lf 14899937488) (lf 8191201135623248773156) (lf 14899937488) (lf 14899937488)) (lf 3227961)) (node (node (lf 52231030431767) (lf 116556286525524) (lf 52231030431767) (lf 52231030431767)) (node (lf 15638077641) (lf 1022431477910601798) (lf 15638077641) (lf 15638077641)) (lf 893003) (lf 3506533))) (node (node (node (lf 106501) (lf 117656670634070) (lf 106501) (lf 106501)) (node (lf 12148170899) (lf 1022418280012775438) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7674692289463813898254) (lf 14295916691) (lf 14295916691)) (lf 16443547829)) (node (node (lf 2214731789) (lf 98963563118636) (lf 2214731789) (lf 2214731789)) (node (lf 101717040857240) (lf 84669039378458) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765570287955625001034) (lf 7231979443291280621590) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244301)) (node (node (lf 14563877013) (lf 1144014369366868022) (lf 14563877013) (lf 14563877013)) (node (lf 97926681079912863791333380) (lf 1022431475763118118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 8560145035292481929272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293509)) (node (node (lf 1297054836638023696) (lf 1144034160576233562) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1679437) (lf 124809468690524) (lf 1679437) (lf 1679437)) (lf 1859755) (lf 3285391))) (node (node (node (lf 139271) (lf 139646903238768) (lf 139271) (lf 139271)) (node (lf 99517816152213) (lf 675621314609987604) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 828743699054985236) (lf 119311307530389) (lf 119311307530389)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 1035953265466703916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 1022439171539320858) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 7674692296060883664922) (lf 52232909938767) (lf 52232909938767)) (lf 3211543)) (node (node (lf 12550627467) (lf 102262635364410) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 1044959920468590648) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 8560226106682844512324) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211601)) (node (node (lf 98967120789636) (lf 138001058127928) (lf 98967120789636) (lf 98967120789636)) (node (lf 936861435992506508) (lf 8559964867118130970636) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523751535) (lf 3473789))) (node (node (node (lf 1646745) (lf 9371756724247253647390) (lf 1646745) (lf 1646745)) (node (lf 30239992635415) (lf 891794096724164628) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 7674539171474529533974) (lf 52232641372183) (lf 52232641372183)) (lf 8523800687)) (node (node (lf 84022336846697872777953286) (lf 954862085102796852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432213954964701214) (lf 124807857881120) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 17114587351) (lf 104459779162144) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 18144022454287) (lf 963883577471844430) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973286983) (lf 1022431477373730878) (lf 5973286983) (lf 5973286983)) (lf 66528037642341) (lf 3293529)) (node (node (lf 2751782949) (lf 1022407284762116108) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945543) (lf 675618011578810382) (lf 122609573945543) (lf 122609573945543)) (lf 974931) (lf 86870479274014)))) (node (node (node (node (lf 1204357) (lf 1035941173053407310) (lf 1204357) (lf 1204357)) (node (lf 1958055) (lf 1022398488803180558) (lf 1958055) (lf 1958055)) (node (lf 14027448525) (lf 936826793187606542) (lf 14027448525) (lf 14027448525)) (lf 9224480056518695862450)) (node (node (lf 1171471) (lf 963857189192777758) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1022424877619511318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 6936723451720333836310) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326211)) (node (node (lf 3825410071) (lf 954863184077553718) (lf 3825410071) (lf 3825410071)) (node (lf 12752224440) (lf 891802892817186852) (lf 12752224440) (lf 12752224440)) (node (lf 1769680) (lf 8560226089090658467876) (lf 1769680) (lf 1769680)) (lf 3359035)) (node (node (lf 105014032031895) (lf 981902374564741206) (lf 105014032031895) (lf 105014032031895)) (node (lf 6107537483) (lf 124807858061382) (lf 6107537483) (lf 6107537483)) (lf 811083) (lf 3506535))) (node (node (node (lf 1155205) (lf 1035953267547095140) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 882783598934523918) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 7674701296663068655630) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 1543675923) (lf 1144014369366392876) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399003) (lf 747682207182929946) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287405265141786) (lf 8560145016600784257046) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 50029859659795) (lf 927843785336537146) (lf 50029859659795) (lf 50029859659795)) (node (lf 125907840311491) (lf 1044926379995193382) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 1044936275599786040) (lf 130307766132901) (lf 130307766132901)) (lf 3227975)) (node (node (lf 158331889188880) (lf 1144039658134306916) (lf 158331889188880) (lf 158331889188880)) (node (lf 51132458639373) (lf 5682236762817187397644) (lf 51132458639373) (lf 51132458639373)) (lf 925805) (lf 3424627))) (node (node (node (lf 598021) (lf 139646903238776) (lf 598021) (lf 598021)) (node (lf 103915996881045) (lf 81370504495124) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 999880487445200916) (lf 134704738771093) (lf 134704738771093)) (lf 8121032761)) (node (node (lf 83418980840614172431630340) (lf 8053981228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124085) (lf 124805575901216) (lf 4094124085) (lf 4094124085)) (node (lf 52232909873183) (lf 8560226083593100328986) (lf 52232909873183) (lf 52232909873183)) (lf 3277083)) (node (node (lf 10403094669) (lf 7896161338824648720460) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821735768226848774) (lf 1022424880169648188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407143297191) (lf 3375445)) (node (node (lf 125356406513796) (lf 138003205611608) (lf 125356406513796) (lf 125356406513796)) (node (lf 1062963875027648652) (lf 1044912086343483404) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523735119) (lf 3408255))) (node (node (node (lf 1812045835) (lf 819742001116659742) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730988573316399126) (lf 999880487781253140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 8559982887014198624278) (lf 119311441748119) (lf 119311441748119)) (lf 14093884494345342271550)) (node (node (lf 118207768879251) (lf 981883682867068980) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325179) (lf 124809065988128) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 107758314094624) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 34636831121431) (lf 9371981930616901648462) (lf 34636831121431) (lf 34636831121431)) (node (lf 7047028805) (lf 1044959920871243838) (lf 7047028805) (lf 7047028805)) (lf 66527500738601) (lf 3440987)) (node (node (lf 7046766629) (lf 846753702403866636) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945487) (lf 7010438366023221690382) (lf 122609573945487) (lf 122609573945487)) (lf 679987) (lf 1144013270325116980)))) (node (node (node (node (lf 1597575) (lf 963886877416013908) (lf 1597575) (lf 1597575)) (node (lf 1071961176328683662) (lf 1022401787338113038) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728595) (lf 6789140487533087719438) (lf 1728595) (lf 1728595)) (lf 8121131061)) (node (node (lf 9961593089371192508422) (lf 981871588239163422) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524279136309) (lf 1022431474689376278) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 7231952421693516349462) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 5972893717) (lf 981884781841825846) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 1044959919126413348) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 828753597075750950) (lf 811075) (lf 811075)) (lf 3506491)) (node (node (lf 122606218043535) (lf 9371981935014948159574) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698520779) (lf 1022435876628267088) (lf 14698520779) (lf 14698520779)) (lf 1958125) (lf 3309929))) (node (node (node (lf 122887) (lf 126452897808486) (lf 122887) (lf 122887)) (node (lf 33538930286629) (lf 1022431474152505358) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 999877188910809102) (lf 51133264076869) (lf 51133264076869)) (lf 8523800631)) (node (node (lf 1812127763) (lf 1026933971449659436) (lf 1812127763) (lf 1812127763)) (node (lf 11584825526706189451290) (lf 1022420479841370138) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1126020317460381850) (lf 972859989058846742) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326223)) (node (node (lf 50031738707979) (lf 963872582355566650) (lf 50031738707979) (lf 50031738707979)) (node (lf 125908377247941) (lf 1022421581366280248) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 999902477678247996) (lf 130307497435301) (lf 130307497435301)) (lf 3440973)) (node (node (lf 11476967587) (lf 1144040757646000230) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 6051198665889813790732) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 3252619))) (node (node (node (lf 335897) (lf 927828389891768350) (lf 335897) (lf 335897)) (node (lf 9002839869819446395028) (lf 1022408384810631188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109332) (lf 8560027921910960783380) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056411)) (node (node (lf 12147957909) (lf 837768494790950964) (lf 12147957909) (lf 12147957909)) (node (lf 1548475) (lf 124806918242336) (lf 1548475) (lf 1548475)) (node (lf 69825364418591) (lf 936849882931986464) (lf 69825364418591) (lf 69825364418591)) (lf 3244321)) (node (node (lf 103364428988556) (lf 8486466156383682871372) (lf 103364428988556) (lf 103364428988556)) (node (lf 7896134315035445444742) (lf 103360737542204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076870067985174806694) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 1022398488668962828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61029271347279) (lf 8560226075896518934540) (lf 61029271347279) (lf 61029271347279)) (lf 17114718415) (lf 837756401035460638))) (node (node (node (lf 10403029131) (lf 837756400163045406) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 693636812631130134) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 891795194289324054) (lf 135804250415255) (lf 135804250415255)) (lf 1148555360443678942)) (node (node (lf 100615985488019) (lf 1026919679140855860) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564831) (lf 124809468690464) (lf 1564831) (lf 1564831)) (node (lf 140202699612367) (lf 114355383959584) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)) (node (node (lf 52231030448159) (lf 8412679184486756958292) (lf 52231030448159) (lf 52231030448159)) (node (lf 13490512069) (lf 972885278296047684) (lf 13490512069) (lf 13490512069)) (lf 108807751488355205487591464) (lf 3342685)) (node (node (lf 1532075) (lf 882782499422896140) (lf 1532075) (lf 1532075)) (node (lf 8191291231262545068174) (lf 8191029986742780477454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007267) (lf 954863185486839862))))) (node (node (node (node (node (lf 155655) (lf 100064618807350) (lf 155655) (lf 155655)) (node (lf 11068532865973856059428) (lf 972854491970469900) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 7674539167076483022862) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 13624369291) (lf 9371864810638310735902) (lf 13624369291) (lf 13624369291)) (node (lf 135802505322647) (lf 1022407285433204758) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 1044917583901622294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1040505)) (node (node (lf 7895918115861830975622) (lf 1144013269855240244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325179) (lf 1022418281489170468) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 7674692301558441803812) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424567)) (node (node (lf 52228882915343) (lf 981901274516242516) (lf 52228882915343) (lf 52228882915343)) (node (lf 14564270277) (lf 1022439174357893188) (lf 14564270277) (lf 14564270277)) (lf 15638233288) (lf 3391845))) (node (node (node (lf 1597587) (lf 1035945571099918422) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 747675610113163278) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 7674674275065304383502) (lf 14430150867) (lf 14430150867)) (lf 7852564533)) (node (node (lf 1140973581) (lf 86869472575518) (lf 1140973581) (lf 1140973581)) (node (lf 12416639157) (lf 1022439171270885398) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 7010609507207108591638) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 12416393367) (lf 1035927977370370102) (lf 12416393367) (lf 12416393367)) (node (lf 55531042054213) (lf 1022424878693253158) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 7969840217733447778360) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 999903581552459918) (lf 1035947769116541018) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14698504387) (lf 1044953867785887832) (lf 14698504387) (lf 14698504387)) (lf 1958091) (lf 3457387))) (node (node (node (lf 1237127) (lf 8053981191) (lf 1237127) (lf 1237127)) (node (lf 93091568025196665124454420) (lf 1022439170734014478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 7969669061156398088212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783959)) (node (node (lf 14161207443) (lf 1026940568519524396) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1022431474957811738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 936833390257373210) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 14698143899) (lf 9371972912422530613306) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172896167501956) (lf 972878681226281016) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 1044939574134669374) (lf 57731273252903) (lf 57731273252903)) (lf 3457359)) (node (node (lf 88253503491431971867082756) (lf 137999044861978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323533) (lf 6051207673089068548108) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941) (lf 3391869))) (node (node (node (lf 1646727) (lf 7600869293167915466782) (lf 1646727) (lf 1646727)) (node (lf 34638441930775) (lf 855765299705135124) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 693636808134836246) (lf 52232775721031) (lf 52232775721031)) (lf 761917)) (node (node (lf 1237015) (lf 927840487338524724) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 107758783856672) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 936852081955274784) (lf 17114587355) (lf 17114587355)) (lf 3195173)) (node (node (lf 12617678988) (lf 1144026463994773580) (lf 12617678988) (lf 12617678988)) (node (lf 1646665) (lf 1022424880303865918) (lf 1646665) (lf 1646665)) (lf 66528037642343) (lf 3211609)) (node (node (lf 127005875298467) (lf 76972457984012) (lf 127005875298467) (lf 127005875298467)) (node (lf 100949364644900102929432590) (lf 8191020979543525720078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 958563) (lf 1035914784774340638)))) (node (node (node (node (lf 548899) (lf 102263507845178) (lf 548899) (lf 548899)) (node (lf 1400975) (lf 1044912086344032268) (lf 1400975) (lf 1400975)) (node (lf 62127843434513) (lf 846754799298019342) (lf 62127843434513) (lf 62127843434513)) (lf 1859795)) (node (node (lf 9887797105876965343236) (lf 8043735266125826129950) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 846759199962005526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 738672808435154966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 1253401) (lf 927841586313281590) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 1022421580024102948) (lf 1564861) (lf 1564861)) (node (lf 1818840) (lf 8560136017098110894116) (lf 1818840) (lf 1818840)) (lf 3277113)) (node (node (lf 86441664369572614550798358) (lf 1144030862041284692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638143177) (lf 972886377807675462) (lf 15638143177) (lf 15638143177)) (lf 892971) (lf 3408231))) (node (node (node (lf 172037) (lf 1035947770123173978) (lf 172037) (lf 172037)) (node (lf 12550856883) (lf 846754801915494414) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 8191201123528620867598) (lf 14698602707) (lf 14698602707)) (lf 16443416757)) (node (node (lf 5435957261) (lf 98964099989548) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 124804904779802) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 7305766419586253045782) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260685)) (node (node (lf 14564139161) (lf 1144014369366933558) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 1022435873809694758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 8560181064089500958776) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661)) (node (node (lf 158331889238040) (lf 1035953266674679908) (lf 158331889238040) (lf 158331889238040)) (node (lf 51132727140421) (lf 127558583386204) (lf 51132727140421) (lf 51132727140421)) (lf 1663147) (lf 3482023))) (node (node (node (lf 335879) (lf 139646433361927) (lf 335879) (lf 335879)) (node (lf 103916265447589) (lf 1022399588717477908) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 936830091722489876) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871)) (node (node (lf 1220629) (lf 125352379449388) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1044919782925426714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 7305766421785276301338) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 14698111115) (lf 1144016568390123578) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 855787289937690684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 8560226107782356140102) (lf 131407277777095) (lf 131407277777095)) (lf 3244369)) (node (node (lf 125355399856260) (lf 138001326563388) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707800064226900869260) (lf 828739301008474124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211023) (lf 3506557))) (node (node (node (lf 109961364422788) (lf 6863008537417445982238) (lf 109961364422788) (lf 109961364422788)) (node (lf 34638307581975) (lf 1022425976996937748) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 7969687076654419230742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800639)) (node (node (lf 84023517438318590189256710) (lf 9371900851529957670964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325111) (lf 114355853721632) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 1044939574134423584) (lf 14967038111) (lf 14967038111)) (lf 3211559)) (node (node (lf 34636831121435) (lf 963883578008715342) (lf 34636831121435) (lf 34636831121435)) (node (lf 7047028807) (lf 972881979761164350) (lf 7047028807) (lf 7047028807)) (lf 62129454227529) (lf 3342681)) (node (node (lf 3825541159) (lf 747674510601535500) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 6051207674188580175886) (lf 131405666967751) (lf 131405666967751)) (lf 974899) (lf 9060614188)))) (node (node (node (node (lf 1138823) (lf 113258624057422) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 675618016075104270) (lf 1564815) (lf 1564815)) (node (lf 14027448521) (lf 78071499849742) (lf 14027448521) (lf 14027448521)) (lf 2007157)) (node (node (lf 43432789811215) (lf 963857189729648670) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 891795196235792406) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 7674593214670058078230) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3416479)) (node (node (lf 5972893719) (lf 9371900852629469298742) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1022425978070679588) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1044925280483508260) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 122606218076311) (lf 8486529212276024311894) (lf 122606218076311) (lf 122606218076311)) (node (lf 6107553867) (lf 1022439174492110918) (lf 6107553867) (lf 6107553867)) (lf 811051) (lf 3178857))) (node (node (node (lf 1220741) (lf 1035953267681312868) (lf 1220741) (lf 1220741)) (node (lf 12550824083) (lf 1022424877082640398) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 855762000700489742) (lf 14698569875) (lf 14698569875)) (lf 8121147447)) (node (node (lf 1812111379) (lf 1026922976333217836) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455804051498) (lf 1022408385213284378) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1126021967331868874) (lf 7969876227838769135638) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244303)) (node (node (lf 50029859659787) (lf 927843785873408058) (lf 50029859659787) (lf 50029859659787)) (node (lf 125908377182403) (lf 1044959919260631078) (lf 125908377182403) (lf 125908377182403)) (node (lf 134705812644037) (lf 855787289467928636) (lf 134705812644037) (lf 134705812644037)) (lf 3260743)) (node (node (lf 2617548835) (lf 1144039658134372452) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 639588115048153100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194637) (lf 3473779))) (node (node (node (lf 204817) (lf 139646433427463) (lf 204817) (lf 204817)) (node (lf 6936804533563976614036) (lf 124804502126612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1044916484389994516) (lf 134704470204565) (lf 134704470204565)) (lf 8120901689)) (node (node (lf 10182981059645284720644) (lf 139646433361964) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094124077) (lf 91266109194272) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451359) (lf 846766893925957664) (lf 69825364451359) (lf 69825364451359)) (lf 3522847)) (node (node (lf 12684845205) (lf 954875278705459276) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821735768159698950) (lf 891816086956720188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266394310) (lf 3424597)) (node (node (lf 1368103) (lf 639588119544446988) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8560027917512914272268) (lf 1695823) (lf 1695823)) (lf 17114718439) (lf 3441023))) (node (node (node (lf 2885787659) (lf 819742001653530654) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 1022439171136667668) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 828744798566613014) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388959)) (node (node (lf 100615985504407) (lf 9371927873127721943092) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564855) (lf 6644531232) (lf 1564855) (lf 1564855)) (node (lf 122610245099727) (lf 936857579513495584) (lf 122610245099727) (lf 122610245099727)) (lf 3326247)) (node (node (lf 52229017165847) (lf 113257751642190) (lf 52229017165847) (lf 52229017165847)) (node (lf 5973352521) (lf 891820485003231300) (lf 5973352521) (lf 5973352521)) (lf 66528037642313) (lf 3473755)) (node (node (lf 7046897705) (lf 1022420478901846028) (lf 7046897705) (lf 7046897705)) (node (lf 122609439695047) (lf 7305586271203111387150) (lf 122609439695047) (lf 122609439695047)) (lf 13651122103079349665842) (lf 1144013269854748679)))) (node (node (node (node (lf 1204363) (lf 981901275925528660) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 78071969611790) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8191093037137563779086) (lf 5839167571) (lf 5839167571)) (lf 958565)) (node (node (lf 9961593097067841052678) (lf 8486529181489698734110) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11511025036863824265240) (lf 972859989528608790) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 7674674279463350894614) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 3825475609) (lf 981884782378696758) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 828753597545512998) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 7010609516003201613862) (lf 811043) (lf 811043)) (lf 3522875)) (node (node (lf 122608365592719) (lf 117655798153302) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758980235) (lf 114355853819984) (lf 13758980235) (lf 13758980235)) (lf 1941731) (lf 3342697))) (node (node (node (lf 188423) (lf 126451891093509) (lf 188423) (lf 188423)) (node (lf 33538930286613) (lf 972855591482097678) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 1044913185855602702) (lf 51133264076821) (lf 51133264076821)) (lf 7986798679)) (node (node (lf 10134659219) (lf 1144027563506122796) (lf 10134659219) (lf 10134659219)) (node (lf 11584834533905444192282) (lf 882790196004290586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956382669815962) (lf 999881586957320214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 10404368998033136959498) (lf 963872582892437562) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7822338331541218279556) (lf 882806688678707256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229124) (lf 8191246185913173721150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 12013838499) (lf 139646433427568) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (lf 7315693613) (lf 3449251))) (node (node (node (lf 598041) (lf 1026907583170314270) (lf 598041) (lf 598041)) (node (lf 9002857884217955877012) (lf 828743701940862996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 8560117993903508357140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056379)) (node (node (lf 14295441557) (lf 9371783757939645825076) (lf 14295441557) (lf 14295441557)) (node (lf 12685107381) (lf 103360737280032) (lf 12685107381) (lf 12685107381)) (node (lf 69825364353055) (lf 972878680487821344) (lf 69825364353055) (lf 69825364353055)) (lf 3277089)) (node (node (lf 10335977612) (lf 963882477960216652) (lf 10335977612) (lf 10335977612)) (node (lf 8486430125394151096454) (lf 999902478013808700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908841) (lf 3424599)) (node (node (lf 10847144912192706764806) (lf 675616916563476492) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 52232238784527) (lf 5534689832924518449166) (lf 52232238784527) (lf 52232238784527)) (lf 2089199) (lf 927828393717252126))) (node (node (node (lf 11476770955) (lf 7822338308443889827870) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 1022401787874983958) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 936831191234117654) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 118208171532435) (lf 9371972909123995729972) (lf 118208171532435) (lf 118208171532435)) (node (lf 2089151) (lf 127550328954912) (lf 2089151) (lf 2089151)) (node (lf 122610245034143) (lf 1044949469739221024) (lf 122610245034143) (lf 122610245034143)) (lf 3375413)) (node (node (lf 17044242358287) (lf 8486466160781729382484) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399367) (lf 1022435875822960708) (lf 14027399367) (lf 14027399367)) (lf 15638249700) (lf 3244383)) (node (node (lf 12550758563) (lf 1022424876948422668) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 8559964868217642598414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007251) (lf 1035927978913873974))))) (node (node (node (node (node (lf 155659) (lf 954865384510095418) (lf 155659) (lf 155659)) (node (lf 11068532865973856059404) (lf 1022435872064864268) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843434573) (lf 8191048001141289992206) (lf 62127843434573) (lf 62127843434573)) (lf 2056419)) (node (node (lf 7453250302387237781643) (lf 8412643126002923978782) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 747680008159674390) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 6789140491931134230550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040497)) (node (node (lf 7896026202252887867526) (lf 1144013269855305780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 846766896543399972) (lf 12819292319) (lf 12819292319)) (node (lf 14967054545) (lf 7969840206738331500580) (lf 14967054545) (lf 14967054545)) (lf 3178809)) (node (node (lf 34636696838159) (lf 981901275053113428) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638012101) (lf 1044942872669610052) (lf 15638012101) (lf 15638012101)) (lf 909421) (lf 3424613))) (node (node (node (lf 1597603) (lf 117656804786262) (lf 1597603) (lf 1597603)) (node (lf 12550840499) (lf 1022408384407977998) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 8191183109130111352846) (lf 14698586323) (lf 14698586323)) (lf 7852433461)) (node (node (lf 2214731791) (lf 1144001175227334686) (lf 2214731791) (lf 2214731791)) (node (lf 12416639129) (lf 1044917583902171158) (lf 12416639129) (lf 12416639129)) (node (lf 52233044189211) (lf 7674692293861860409366) (lf 52233044189211) (lf 52233044189211)) (lf 3178765)) (node (node (lf 14563877015) (lf 1035927977907241014) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 891803992328814630) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 8560136028093227171896) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 8191210140077751713934) (lf 119854821408858) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14698504331) (lf 1044959922616074328) (lf 14698504331) (lf 14698504331)) (lf 1958059) (lf 3506539))) (node (node (node (lf 1368199) (lf 9060679792) (lf 1368199) (lf 1368199)) (node (lf 101716973740197) (lf 1044913185855660046) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 8191029990041315360788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783927)) (node (node (lf 12013756563) (lf 119854284357676) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 972862188551864346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567303803656110156) (lf 84668569616410) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3326229)) (node (node (lf 12550627475) (lf 1035930176393625658) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1022435875017654328) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7674737355146901635140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490127)) (node (node (lf 88255274414891845003001860) (lf 16845135904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 6789077436038792790028) (lf 130305886822541) (lf 130305886822541)) (lf 15906668748) (lf 3416479))) (node (node (node (lf 1253509) (lf 810734801861902366) (lf 1253509) (lf 1253509)) (node (lf 65425170178103) (lf 882786897469407252) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232775720983) (lf 7010456384819777716246) (lf 52232775720983) (lf 52232775720983)) (lf 1711431637323710524)) (node (node (lf 47830836387863) (lf 9371873829932193398836) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823216705567) (lf 124807723647008) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967070879) (lf 999902477677985824) (lf 14967070879) (lf 14967070879)) (lf 3227941)) (node (node (lf 1302559) (lf 1144026463994839116) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 891817186468347966) (lf 4899528773) (lf 4899528773)) (lf 62129454243913) (lf 3227993)) (node (node (lf 15503646887) (lf 124803965255692) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644899552838074382) (lf 8559955861018387841038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547) (lf 86870479208478)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263642062906) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564839) (lf 1044959917515800588) (lf 1564839) (lf 1564839)) (node (lf 12396576851988690042896) (lf 855761998686978062) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1859763)) (node (node (lf 13758472331) (lf 954849989938020382) (lf 13758472331) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 1022420479572934678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 8191093041535610290198) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 1677910037) (lf 927841586850152502) (lf 1677910037) (lf 1677910037)) (node (lf 1564857) (lf 882795693562429476) (lf 1564857) (lf 1564857)) (node (lf 1818832) (lf 855774095328395300) (lf 1818832) (lf 1818832)) (lf 3309881)) (node (node (lf 86441664369572064459407374) (lf 1144030862041350228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663051) (lf 1022435875957178438) (lf 1663051) (lf 1663051)) (lf 909387) (lf 3424615))) (node (node (node (lf 303109) (lf 119855828041818) (lf 303109) (lf 303109)) (node (lf 12282388643) (lf 1022420479036063758) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 8560136005003482988558) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 5436088337) (lf 1144013269854748716) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399027) (lf 738675007928172570) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765570287955624935450) (lf 7674701301061115166742) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326221)) (node (node (lf 972878684850667668) (lf 9371864826031473524794) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115943860034904068) (lf 124805710577702) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 8560226100085774745656) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 158331889238032) (lf 9371981942711529554020) (lf 158331889238032) (lf 158331889238032)) (node (lf 44535388872717) (lf 1044957166320771166) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834) (lf 3359091))) (node (node (node (lf 139269) (lf 139647037456496) (lf 139269) (lf 139269)) (node (lf 101716973625493) (lf 693635713119502356) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 972858889278324756) (lf 134704738771141) (lf 134704738771141)) (lf 66528440295481)) (node (node (lf 10182836929063844724740) (lf 1144039658134208556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548349) (lf 1044959918455324698) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 855768597770256410) (lf 52232909938719) (lf 52232909938719)) (lf 3277079)) (node (node (lf 14698373275) (lf 1144016568390189114) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 1022421581634715708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 1044953867785830488) (lf 135805324288167) (lf 135805324288167)) (lf 3260753)) (node (node (lf 1026919682161262724) (lf 138001460781118) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062963875027697804) (lf 936825693675978764) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523735143) (lf 3539325))) (node (node (node (lf 1138699) (lf 8412535039611866890270) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 1022431474555158548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 693636812161368086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523735103)) (node (node (lf 84023517546404981246148614) (lf 8043744285419708792884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564859) (lf 124808529051680) (lf 1564859) (lf 1564859)) (node (lf 17114587343) (lf 891820483057057824) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 52229017165851) (lf 981897976518230094) (lf 52229017165851) (lf 52229017165851)) (node (lf 5436416069) (lf 1022435875420307518) (lf 5436416069) (lf 5436416069)) (lf 62129454227497) (lf 3359067)) (node (node (lf 7046766631) (lf 1022408384273760268) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 6789077437138304417806) (lf 114912858267791) (lf 114912858267791)) (lf 811091) (lf 927840488345157684)))) (node (node (node (node (lf 1204359) (lf 113258758275150) (lf 1204359) (lf 1204359)) (node (lf 1958079) (lf 1022399588314824718) (lf 1958079) (lf 1958079)) (node (lf 14027432137) (lf 999877188910317582) (lf 14027432137) (lf 14027432137)) (lf 991349)) (node (node (lf 9961376916589078724614) (lf 8412697169198452523038) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772813353) (lf 1022425977131155478) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601361141784) (lf 6936804516513626652694) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3514795)) (node (node (lf 2214797333) (lf 963870383332311094) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 1022439172210409508) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 6936804525309719674918) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 122606218076303) (lf 1026938370838528086) (lf 122606218076303) (lf 122606218076303)) (node (lf 13893214411) (lf 1044943972181237830) (lf 13893214411) (lf 13893214411)) (lf 614443) (lf 3211625))) (node (node (node (lf 1351813) (lf 1144039658604183652) (lf 1351813) (lf 1351813)) (node (lf 6863008549520194945170) (lf 891790798189281294) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 8191210130727875624974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800679)) (node (node (lf 3422724115) (lf 1144016568389681196) (lf 3422724115) (lf 3422724115)) (node (lf 11584834534455804051482) (lf 828747000475746330) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1126021967331868826) (lf 8191246163922941165590) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260687)) (node (node (lf 50031738740763) (lf 954865383100809274) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 846777891659677752) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 8191210156016643063868) (lf 134705812644005) (lf 134705812644005)) (lf 3293511)) (node (node (lf 2885984291) (lf 126451891175526) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 7674485122781442850828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194605) (lf 3506547))) (node (node (node (lf 335889) (lf 139647037456504) (lf 335889) (lf 335889)) (node (lf 9002857885867424759972) (lf 738671709393289236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109380) (lf 6789140490831622602772) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 66527500640313)) (node (node (lf 14295408787) (lf 139646433427500) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 124805710135328) (lf 4094074925) (lf 4094074925)) (node (lf 69825364418639) (lf 999889283538255904) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 12684845197) (lf 954875279242330188) (lf 12684845197) (lf 12684845197)) (node (lf 118211393151171) (lf 936852083230507068) (lf 118211393151171) (lf 118211393151171)) (lf 9076870068535266394278) (lf 3473749)) (node (node (lf 10846928731713944436742) (lf 1022395190134030348) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 52232238784583) (lf 8560117989505461846028) (lf 52232238784583) (lf 52232238784583)) (lf 16040911055) (lf 3506559))) (node (node (node (lf 1812062219) (lf 7600896314765679738910) (lf 1812062219) (lf 1812062219)) (node (lf 105015777091751) (lf 1044916484390543380) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 846759197344530454) (lf 122610110881943) (lf 122610110881943)) (lf 140204310257855)) (node (node (lf 118208171548823) (lf 8486529193584326639668) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 15234465824) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612375) (lf 108857825738784) (lf 140202699612375) (lf 140202699612375)) (lf 3375405)) (node (node (lf 34636831121423) (lf 1144027563506401358) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047094345) (lf 1022425980218163268) (lf 7047094345) (lf 7047094345)) (lf 66528037642281) (lf 3490139)) (node (node (lf 1400875) (lf 855760901658624012) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 7674521152677973508110) (lf 122609439662223) (lf 122609439662223)) (lf 2023669) (lf 837769595174993974)))) (node (node (node (node (lf 1335435) (lf 1026937272333533268) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 124804099473422) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8560027918612425900046) (lf 6107603027) (lf 6107603027)) (lf 958549)) (node (node (lf 10671480971) (lf 1026907584512950302) (lf 10671480971) (lf 10671480971)) (node (lf 94300641405253634983526424) (lf 1022435872735952918) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564368585) (lf 828744800982728726) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 5972959257) (lf 8486529194683838267446) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 846767996055027750) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 7305766428382346068006) (lf 1876195) (lf 1876195)) (lf 3162431)) (node (node (lf 855771350710796430) (lf 1144031961552912470) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13893198019) (lf 124808529150032) (lf 13893198019) (lf 13893198019)) (lf 1941707) (lf 3359083))) (node (node (node (lf 319495) (lf 1144040758115811430) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 1022435872199081998) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 675621310113693716) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 10403094675) (lf 1144030862041055276) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 1022424877887946778) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398294605) (lf 1044917583902113814) (lf 51133398294605) (lf 51133398294605)) (lf 3195157)) (node (node (lf 10671579283) (lf 981886980865081402) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 1022424879901212728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 8560181067388035842110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490125)) (node (node (lf 11476983971) (lf 137998105337868) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 7674512144379207122956) (lf 112713566560397) (lf 112713566560397)) (lf 893005) (lf 3187075))) (node (node (node (lf 598057) (lf 86868935147550) (lf 598057) (lf 598057)) (node (lf 9002857885867424645268) (lf 1022418280415428628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 8560145015501272629268) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 958557)) (node (node (lf 117110136316053) (lf 9371864822732938641460) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548469) (lf 124807186710560) (lf 1548469) (lf 1548469)) (node (lf 12913288357382309134366) (lf 101161244229664) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293473)) (node (node (lf 12617728148) (lf 963882478497087564) (lf 12617728148) (lf 12617728148)) (node (lf 8486466154191170060422) (lf 1044938474623098940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454243941) (lf 3473751)) (node (node (lf 10847144912192639614982) (lf 1022399588180606988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 52232104501263) (lf 666610812324053006) (lf 52232104501263) (lf 52232104501263)) (lf 1958095) (lf 954849991347306526))) (node (node (node (lf 13624254603) (lf 7896125284738862252062) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841239) (lf 82470016122902) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 972859988789952534) (lf 122609976533143) (lf 122609976533143)) (lf 1148555360443547838)) (node (node (lf 118209782145171) (lf 1035926878395613236) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 127558583386144) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579599) (lf 122052099670048) (lf 140202699579599) (lf 140202699579599)) (lf 3424565)) (node (node (lf 34636696870935) (lf 963886876006727764) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564270279) (lf 107758784053316) (lf 14564270279) (lf 14564270279)) (lf 128108541542600) (lf 3318163)) (node (node (lf 12550758539) (lf 891789698677653516) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 693632410088325134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007219) (lf 100064484524086))))))
set_option maxRecDepth 524288 in
private def p22507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164433987d30f8e1dc4259452d8a2e14b2297c5170a5d0fa602483e89b5701146d54e0d809238326f5c5dd1bd5376e32c8dda9b4701146d14db7806a36da6d8c0491b61377e0228dde9b53196c6d44da58cba36921fac04907e9362632c8d8883d3011c0f4435f80920d7a1b1c04906c50d76024835c86b701241ad436180920d826a9c0491aa519fe32c867e8cfb196433e46818cb21a0233dc6590cf51a0e32c86829aa319646a841cd806e073225cc65b097112de32d84b6859b197416644bd8cb612f225ac65b096912ee32d84ba9c07196c701455b8a42156a082c0450209041e0228106821701140854109808a0422051c04301450246019809081c700d40714103808a040a29fc51f0a7d150628f85408ab314842ac45578a42155a2aac5210aa9072e01b81ca83a700dc0e941d1806e074219fc039067d0cf601c833c868700e41a1434180720d021a2c03906890b1632e82c4858f197416342c98cba0b22165c65d0595150e28f85429ab3196c6ac41cf806e073a6fcc65b1bf1393616a81370bce357221bc659086d1a2e345800e886f13bc33d443186be148c18f8612875310bc2188028810f16ac2d480871b9d0c8619083a9003a10da6bac16502be01ec04843e987d20c741ae4d41841608241454d3d8b7a070c1024c3789da35d20e7c019039d1c4e61b8d4107b234f234cc045008e0a4a30ec2050d321c4a122c61d0b72145c3c186fd0f8614bc12284410ccd1bee3d686fa8f130e546af47458f5a1d12380c2430f121eb43804e4b8f0e1ef437c4d7f9afe17d2724c1c31611391e0f58b349c6b38d40304e45841a0854166478f8f1e1ef43a14e438f5a1e22358c03b0f7e1ac404c409b8076026a34fc7bb0d3e0182370c75103561c843704e15882238540304e41868e0ff271fc2df04b138f63c387bd0f9138ee092806c9c4b1d8c364c7bf0d911ec63e387b10be91b360d58e250d9938e63b286bf8f821afa3b3c7670f7638ca71bc8af05a622da71ace1f0d3938ce36d81b29c6302cc0764dab824e040a354cdab0d511c163de87049c5f18943d9c7bd0f6617d2716c7bb0ecd38ae36b8e298f7e1ac2713c7671c4b1eec36d4e238db606aa710c74b1c3f1f043544e1d807a1b2c0764969899a13444b44e1b8e2a1c0a70cc36b1c2f125c350c0610d421da270ac69f0f761d32373c7bb0dcd384e096806c9c2307e416a82b89c1f044c090846e9c1b10b418f835a88c30a4c14580c1024a041222cc4590bfa1182705c31f062e115a704c71d0e461de2703c6590c86175433e47c58f8a19f2702c77308e21d763de875c9c07109c25a47a18b9a101c2cc87a107c11d1e3c087469c031c8c38e47918f5a1e426dfc5991b7e1c626ebcdd7120d36f61728dbc9bff088417182b49bfb35e43e14dfb85b6053c3bb4dc38a32370a6fcc5a90c1a12ea6fbc34b0a8d37d62ff823308ae0cc619880289be7197411682ed059937461c3806c9ab30e6c21384ba83ff19740ff82cb1ab208cc11a8dd09be31b746abc6a100c107fe32e85ad03fa07fc6ab4def8db61c2e3dd870a8f431e843e387408e1f1dfc3874ded884211ba6f5c65d060a1a0234cc6990ded1f1630282c48f4b1e942cc46958d2a1f123bbc65d03f61dda6f4c1fb0b5d379e1cc85ae9bcb02841ff4de386760f223b7c7d10edd37861ac8d549bbf0304085448b885210ac01444858916180c24243a3814206921cfc3a3073e00a22a5c5190a95377624c850a9bb7191433d479f8d321e7c2cc4dd98b321f0c3e8879e9baf1a1c481477785de0b2234bc6970eed3756250806c9ba71f1c3b84dd1874e0e940144399873a0e640144d779aee1dc22a4c55f0a91373e291852500511cf63d6873c9b9b13c40d24dcb883e12fc2554dc98b8a16ba6e3c64d02020a326e2c7bd0f1d358e6b185989b870d2c2a54dc18b321dd46dfc7ad0f4936f611082b49b7710742364db98ede1f443e14db7817a038a6dac2a100c21c34350c7ab0d4136ce1188613018a0a326d8c31706b936be01c807f077e024212fc0370372073a12ac2550bfe097a6d6c6bf1b571f0436c4da9885a12da6d3c0ab0351369611382c49b47040c32681049b4308941464d558c9635526cfc6050c22120a6cec035025201b26cdc5510702364a6ccc5210aa616ba6cbc1b9039a072c315825899eb06e40e64cf180920c741cb835a99df33bc1b4836719e133be67a836f19dd0fd61fa831d06b5364e0238d929b2b011c0364d9383d2009c1af4d9180920e0403646e58f821b926c7c047037207a2397c7bf0e5d363620b806c9b1713cc28645e78e261c6c34c86970f861ddc25684af0bce162c3334d898bba0bf433e4d8785ea0c4a6c2c63b05d219ca6c1c38b00d936066c086670f861a6438987af056a16542fa4d818b1216342fa82b51aff1ecc3de87169afb109c6b6c65b09c635b26bdc5df080535e63e887129aef1a543e94d678a2e18942de8d669aeb04042434d73844e097229ec51f0a7935c6070815e9adf04dc15e418d81d2063227ac65b085a13d46b6c3a1096935ae28f833b0a8535a63e987158f8e1c526b3c1c30a5d35961c385829ac71f1c3d04d618cb20bfc3404d5f883e13042554d5d826e0ae26adc0e104b1356625d86110595355e25d8433086a00a26aac5210bb2079c2ad4d53863a0d8a6a8c6470d05) (q (ReplayFast.packedGroup 6 0x11a40774f2f8892113c3094f2d862e0cf424c8e6c9e57104c1ad4f298a720d02793c0c70c253c9605980d09e4706f40e84f218a6e074278fc5390b093c7613e82750c251b9e37386ab01153c6e05a80d09e330fac23f835a9e2f1b2c78ac6bf01a13c4e003808c9e23017402f81c71e1e0352371c1db0dd61b8a787c6e90d893c3637581da9e1709a40da81da9e0b01c478246b39c3e1aca784c0cf1dde03b2783c07101353c1604c86b31c3e0232781c07901453c063078601051d3bb61cf8eec9dff18b407081cd04b9374601c8dd09dfb14e41a24efb80f2024277cc2211b013bde05d80ea9deb01dc04c4ef3887a03423dac37b0f693bc60da81c49dcb08b47724eef8d7e1b2a776c5d70b5d303e0be8c0e9dd707cc6ab4eb58c3e3ad22d3c2f305b6169a774c41d1d65397e30f8e5e8b4f0b1c16486050b4e19f2297c5bb0a5d3b9e35686c29dcb0c040fd82cc9dc70e4c1dc4ee18182041276fc21d04dd0bb611682ed05893b762eb864906b2155276dc38d0b093b660e186250a593b5e10e87b29dab165c15e4d87854a361a769c2ed054a0b641894ed1929a1a144a54e5d845a0bb472e4ecf920a1a1448146318c621eca6adc2a5044a18b416f8d5a9d9b177433e4ecb826e0aea764c46d1d8f191c6c44ec58386090a761c41f095914be193852e9cd70b741138e6a9d1b03847464eab84420b8c7554ec18eba11ba741c413072e175c7414ebf8b8a18ac29e44ab8b2612aa754c6210b823aa275ec079005118fe31f8635136d3a8e1778ea29d7702bc0d94eb992ee1a144ba4eb78ba6361275ac5bf0ccd3ace074849108dd3ac616d87a585e61e92757c5bf1cc13ab609181029d571de434b8e010fae35bc2c88d849d530b5c3334ea78a3218fc3d94ea585c62532751c1fb1b4937fe0fc82d51bfd3a8630b861f131537c66f881a89d3f1a7c35a4e9d8ec211ba6f6c0e91bd93a6e07486411bd9179e2f382b69d33049c0844e9781d232ca3d2c5dd03f61e9274ac62d01c2116a749c45b08b23a46314833e9d1f109422d4e8d8c5a0962745c5c506813a2620e84429d0f0e6c25d4e8583f20aea735c1fb05951e8e1cd84b488db11b43d18e7f1cd53a0e1ac83f89b4b0b646d24e8186360cf273fc6430baa19ea73ec2ef1cd139ee391874c8eef0b6c3bb47a38f4613bc7354e798736171419d8e5b0a0e0f223d1c7a31cd539de0de81ca83ff053c16d81fe8f4713943d14e6d862e0d6a198c0e104520cc422f4e5188860ed439e87568f4711b4736850505fa381a3b0c7610f4524961c58512922f1754321837f071a1552486c5d50c8616142aa446d88da3944494446d88da39aa484c5c5066e14f2439c1310eed1e4e173821f0ce61ec43e9446d8992249443984eb09ca13bc48b891b121a18f421083950ba20d2c49487930a8e152c32881d508da1d7c3ad87451ba60f9c2598093026e242417e85dd03f6086a3dfc3270f7d1e4e1ca84210f1a1e4c6e987470ec212cc1f3817d08e139d634e86f303ad39ce2fb860308b539c620285129cdf10842488d5f08da1d743b94e6d89d639ae4958685125139a60fd82c49ccf398425745c985ce172415c47b98b761ee23dfc4bf0f7e1eb2732c4130a1d398e3e98dd30f5939866dc86669cbf17043334e5d83f60b6c1624e5b884e0cec22b4e598d1a1aca72bc33b084a126431484569cab0e5c6f1c5c51bc5394e04080a29ca33914342892a9c9f12642864e4d8bba376a722c2fd1c6317743404df78a5637d622187590f15372e2e28629067614f26dac3a10969365e3a28774986f176c6ed47d18842130c3e3c393095510de2ed84368f8b107c3e0c39509551efe22187550ee51ef606081028f77138421684b48f730c9c29547b78bb619ea1fdc5a507f51ed618b835e8f5f04746da47ad8726372a3d5c2351be91e861c887a08d3307e472644618d3211823d4c0371b2d1e9e31e8df68f4b19643e2479d8c9a30da3ccc65d1c891e1601e8e308a57145c29540cf805a033a2a3c5190a8d071e01781c6838b00bc0e2432b80620caa194c03106510cb6018832c811700ac045408d80560232077c03d01dd03b601e80ec81e300f407840eb807a03aa069c02d01a5025e01d8096813300ec04c409d807602720ecc03f03b1076e01f81da83af00fc0eb41df807e077a06ac02d01a90cbe018832e83bb00fc0ee40d1805a03421a7c041069d0d460208350869b01041a6435580820d521a9c04106a51e063e387848e3b1f4438e468f8f561a3a394c7ab0e511bc63d586f08d5b1eac356474f8f561e6235bc7ab0d6d1cd63d5874e8e671eac39a46ef8f761bba360c7bb0d811c8e3dd87328dab1c8c36a47618f021d823acc7810eb11cfe3c0873e8f0f1eb43d246ff8f7a1bfa3aac7bd0ea91dee3de87868e431c843bd472d8e421cb23cdc7210f391db6390876c8ea31c843a847398e421ce23bfc77f0f351bce3bf86f28dd31dfc374468d8f821a32393c7c10e4d1a2e3df868a8e3f1efc38f46eb8f7e1baa2fac7b90be91e8e3db85f48ee31ed42fa471d8f5e17d22ccc7a90b311a963d385988d471e8c2cc40618d4a018234ec6a300c11a6e34e80608d271a6c030400f8d26003a347c68f001d1a46348800e8d1b1a3400745c98e3a1c8c3ec86728a93172428c8548857313541738137056e17cc15c85970bda) (ReplayFast.packedGroup 6 0x3f2a7e4c1151f913bc60f58ef0a0d7045c0684f05814a3c127a2c1ef1e893aae26a8eaaa0d3138c732447b824e11ea1a2c38b06893d061c58f408a9b0e042a6503b870640ea7e8c3871fa13ede0cb8fb69e7b04a479e47a78ba21e9a78cc37d1e313c1e0528f069d6f137475b4e5b8c52396a3c2c10f0f093dc61bd8f709cdb0dec73643e986fa0fa26d8c37b1b6133d601b8cf4a0cf177c050821aa0cb07e417282b4984f05c40ba8c26a07b08ac81e50639c120aea830cd770ce5417e19f8021012141761c5858488f711ec083501d867a40741a0505b8c52150282cc389094511563a78768889b113422a8612a0af177c0c88e52a0ab3dd42495053807a045434f505187e6413e0cb8e52a09b177c1fe4efd870e3bf2825c53903a13bce05a811b1de541260fa904782421a7a80ac1212029411611f80d4a0871aa40d9504188823ed2486c90d0af940fe0b58fae8dbf1ba436f4345878214c41a24085810a020c2d7454d8a9a0fb41ae503d845200a281dc3c10a760cfa81cce2901353dbe01381cc9c3716fc1c984c3076909ce11082731c360ad2194c36f08760eb47b78328a06f165c2c887450f220f842f18546a06b1774185867c9d131314744503387220ed2818c37d06b940be05386b5013916662f48598a05b24b46aa89baa0571f646c24e8b9d160f3a814c5230a3e0d02813c42d09ee12d26d0c2a51b4123e605988f89e4b043c7925025824a09e408150238ed21252678c3fb0f6a3fec67885d707fd3c9e1e1809086a7028c1ea83528193032479350218762407e038901e9ad717146b5501f814a023280ec5c50a7d406e00b8013025640661c4806c9f333e64046501786fe01b27e7c0771f9d3e2e0cd8f8aa02b195c24b501386fa0fbc1ad50118a8a0772807c6d70355403623184a2a01703bc804c6d106a1401e32585809f2710fc18a8f311f260cb27b7cf6f0925401609682aaa0070d4461b832ca00315440f44fff87020d7a7fec12d071a128a7fdc31706f60cf27fcc0ad075e02327fbc07301193fd608b81751fc93fce08881690d9a03b27f8c427097523e60878f1711f13fbe0388fed814a02627f5cf4b02090a1636c81aa84ff09fc14286129fd30dfc1ad4fe78db206ca7f2c0b31f693f8e0c88ee09fc3109c25b4fdf8026005c0364fdd802200540364fdb86d20f5c2074fd5832a3f5223ac38907d611d41ad425181c6092412886129fb305d47ca4f1b822e3c6a7ebc07d00fe16ba7eac4771dc13f4e01681b30db21b6c35f869f000a03427e8c539067d0f761ee817901313ca61c38f289f9f0f6404c4fcd82fa3bd278ac02d1e293f2e18a8545069d3b860938ee0878b0f1477d4c378e4e1cc227fc4ff186d086610682190b5d3f2623480ec877b0ef403f80909f8f02d411f80ce9f8b15442c14f1f870e3c7a713c1ab1c4e124a7e1c53704bd3f06093847702093efe01f836d0a8a1a7437981da9f7b044405d81690d9a03aa71cc0b5023610f40688e3909253eee0608daa9f7307ac0da81c69f6f0fdc7294fb5835636b40684fb386f60fdc7364fb180620dc46ab4faf80ee025a7d6c0811b9d3eae02280471e012c1611d8b051672090452f4fa7814e28ea47dc10f11f302cc07548f78a3e148447b88fb0aca23e27cecfa717120dbc5d14e479f56391c58d4ef184823bc2584c6c301a1298e039808a847b3e7447f423b847a298c11d8a58847b08f411f8b089f5707cc0f78b009f5300c40178b109f4f0ddc1b98b78940702ac0578a029f4b00b40188a689f47093c7c64f8786fe3e1a7d0c7870e320aea7cfc4a7154538960768e2509253e762af89029f3702946ab4f998d5206aa7cbc52915cd3e5608880ec9f271ca4367497d808200f454b497b8a3e14844be856112f53e46300860d0a42148c244848707d60d725a3cf910ca2194c5a34f91969619545d34f8f8b2e12c27c6c51f0a4a07426fbc5bb064e37da7c5c3f31e053e263bf869c9f0f1484291847506bd3e161c1833e9f0709a45404f79806a3de27c0c6010c1e0c1c1464f7f8abe3df658d8a79047e2d2a7bdcadb15a608fc52a4f79817e01ec6e74f778ef2380415b4149829a052401446a18d42124a7bac7330ed13dce0938479020d3dc618b83409edf1ca43b44f6d88fa12043094db7824636da119c1b9039507f611981fd0589069e0228043034d3dae1cd84b89ed310842594f6781d232f27aac3271ea93abe3e884c31d5d1e9e28c87a69ecb178c1f04f63843a190438e4f61824a0422720ce4108e10d661ac8649090538ce34f8e329ad718a46b54f5f89c236a27aec4e10f453d6e32884429eb31e1c3b84f579c861dd27aac52b076a1cfc3c54f5389ca19ea7a8c2250c253d3e0fc82b4831b0ba40c64f4d89c2120a795cf2b06793d2e06280c30c250f4e093847902090f2e1e9859f07951b8605786e1081d3d260678f47853a1c3c3624f458a8a07623a6c0af0db61d340d5840f02ce0f5478143538a8a07641a987390de93d0e37581d69e8314c41e0833e9e2b3c5434d4f3f8b4216b41e74f3d849e038a79dc38d0b053ce631585428da31ce43684401819a08fc21f845d04b623a21fdc3fb0801380e1cd8e029ac317746b04f378b3616941e74f358e5a1b1a358c0770d613cce32585d903ce155a148c3bd078a16ba144c2910c0a0a22798c11b0166))) (q (ReplayFast.packedGroup 6 0x1014288512f85c63e3a784c0b31e113b561bc86a09c4b1c546e98ed49bab045471243398c52117c22d83391ba944b622d845f093e0cfa76aced5096544ae0a2815ea09706e482550d38b7e434a73cce791c0544a62d283d0a24f123c28645b783f216dc3c3512589e2143a731ce630ce535de88d84d11aed448e191845ea243109424c8e94a23f38043ec871b0d2e108426686730b1e12ca88ec42509320d6288dc5d309a219ca885c5d309ae19ca06dd1152216019c06d8d74a2334454096850ca22f19242ec8556a2171e8c88a850d0bfa184488551158a1a41642875113891e1442888c2fb03453a0e2748e82825f036c09742238a3a088c38e510f811e0e741e743a385f60e8a886c649090d442e154812b04b1428609181069dbf0a6c76f45438c56150a7adc6191eb53e3e11081371e7242847c741af8a3614740d78af4a2131b5c0d642b59bfa0ad2883c2d51bfe37f66fe8666860f042c6ef8306a20b1bfc1215103808a010c0cf5101827204ec0d74e6f872a39ba0d7c68f035d12ae3e487c30f661dbc25541af8dba06b60d68055035d3d2e7a5810a8a97152c3af44fd828a13f287fc125020d3e3e7c782bc8b8707e41c885c2a1fb0b8c110841f026e3ce425990fb8b2e164c6bf8d6e8a07176c28186809e730b8c11081371e71392e7258d3c9b8f0bdc6e34f5b864e3d6c3dc50f98a32173c7ac4d5d844a0a9414547cf826e13046ae871b1c021a5c3e786670b164222838c3a520e212d287bc14d074e12f287ac5ad0b4a07846d550b78a3242da879c5611db10b1e16d82c6a1e30b7c1528312a1df053c77250ed843e427a737c34b1cdd43ae6bc8ecaa1d3057c0b2807b02a1409e2fd851f19ea095a6d4c4c51b0106f60de8612846308bc11844f9828a13e227ec3a109fa12e227cc4f91b513ba61108ce79dd2107416e875a8a87150c6734ddba04e16946ed5077824641da86dc4d51cc50b7638a82dc9aef35dc3e04de98cb217746f44ddb89ee376a160c2c10b5d0b7686d87b0844f089c16e8e68a1cf30d4658817119d5424609b8d509cd30c1473450758baa155270ec68d021e3872280c6450bba1402158c2b10f0d140628090748a8700e401b854299cf424467342c782860b1a86bc5dd20eb0c2c34147bf883e1efa183c4351d0d069e27384b70c06184486b8307034e41d414550e587360f3a871c5190ba20e543c350e1834a36dc77d815a8c63146431850df8b52184a868c2210c3e4342181c4f106054376066815ca13f187c20e909e87eb41bc1fa83a4a1b716542f882b4a1a3107486850d989961e2286bc033006a0572761c4c11d8542262609088a12f0ddc34f43038826425a164c303059142061139080a1ab0c0c1d145e1864e1782869c3910f0d42ae20e90aaa1a319046c046f183b21bc436e50cf808e01242ad46df8dbe071a77cc6351df1433626087c589a61f1267fc41f19fd432e1c983b69c43388420750c982e206aa863c099218b38ac0d54f9980e602ac7cc453d8b8a14f2861c0b5019d43066d681aaa13b04dc84e509f8a32427a85fc3a109c612e2819c407206542ae32087b28bc3111c8558ee28b6b0c9c3118517072612fc2da8e430e7a1e1c3dc85e1076941d60f09074a17b051427384b6a1771ea412a50b9885a184a85bc5d10f3d3b8e25f8ee2a16b13b408081a28667009c1999082846308c401450b38b2e0aea858c1e7051542be799907f1aa942b60358584a15702240668162a153139c0a28f6aa14f418c6a850a5834606946db90a39df60572850c7170962164c3d9509f8c7a1eca84cc5d50c86155a79cc7730ef21ecc700859505793b5e1c2833c9aa312fc84c474d8d3e1d3267fc39509610f1e1cb83c6861317741848d5099cf3ce429f8387067933860128150995303240a84c778c6a3b5a2e1c5c30f0d30366068c770312339a650c0c1204930b660a8c81031233fa5f8cc2d195205e45f84c2d82ea05c46164c27984e338463a81891815309e6138ca102f22fba629cc3f18a606245ef509d883e134c1ca84b2878f104c1ff43bf877e0f1c2d7509b8e0609ba84cc41f072612c284bc3971bc942562cd85a50791424e1c28340a1230724014431986320cf2847c12b01c542360938104a11715944d75089883e12c2843c9ab12f2132c4d04dab8146086a6cfcd9f1b561232842c5830a79081e2db82069acb14fc6b28542874713c41d150838396150a2a5c7910a9537962ef8de4a10307ec18182cca0ff0e042c2507d8d0a1a1c4c5507b83ce41bc149828b004a41e60928104a0ef02f40824e4d89d639321facf331aaa0e0470683f5097541d62739073874a052425b84b9086a41c61d38028874b10cc1d284b4a0df3554799906d87020d6a7aec42d1eb9399e1c984c31ccd3d3e10f82d11e9d14b631287190e2e390c37f852d0ca6090a7e9c1171fa53bb62908eec8f5718443d55041822e4102817c177205d3f960888fe49f7f07bc7df4251825209427dac1171f693cae1be8f2a9e9304647a44e6f8c6639ba759c6411d6510c602484308f4316d43d0504986f24122744c61f1d113fce05d8ff2a02307bc8084f9386d63e4a0c6c4db03193cb61c18f2c9dd3190477445c989aa17223dfc6230f7d41961109064a02b0de480a5045823241127e3c1191f8d3f3e0548fce87bb02a41ee4fcb86e6) (q (ReplayFast.packedGroup 6 0x252a158c5490b9e172c85d89b6855f0ee42dc82d90a92145c30a85ff0f0e107c26086870562258c1ac899d0c7213341578ec3026e429c45242af8ee61a5c3d987cd0fae199c157867286b33a0c4a289b7114a18dc26a813705ce418476142b1877216e42a485170c2a17fc158899d128a0d6486d88a485630e4c31c84cd0fa23abc73182b10ee90d6616c8549077217fc2fe84e9128a229426a82e70f7e19cc247863706b226da3c3c5490c5a41f216cc5490c5a41f42a483b90a2e16e416c8d7709a2174c1ca87890eea1a1c3c38da583f2234a6bbcd770a910b661dc85b90a92145c16c8d778d0e25d216cc4c1083e13442e983950f121dd43438787129607dc16c8da505da0b84178846d0c7635da491c22101d2190474e462b899e1f422a4d0f3223a43f42a445ed826e35443ba8e430e7a386a2a4c9bd0c560ee42d888a90c5a263c30a90331376157c71e89670a9213044d58f5d11ae42ac49682f51245152630a83b90c5a263c2d890331376157c71e89670bfa17dc33387cb0f861e446bc90d1125a0bd46ae81d50a9217b488281f911ad441615d8ecb02623a1c4d550d1a20e235a71ec4c50d2238f43335033877216c4316898f0c2a42ec49682e321a2259c26286670f96390c39e9032a1a342ec49688d721570884171862d131e0ee428b86150bfa07e46ff87cf0e2e26ac3d184e121562682819c5b1098a0c9c34890330aba25e47998edd125a43444d0462b8bee40d431545e1883e1782315c62d131e26f431589ab077244143e58e430e7a386c4b3910b223b3a8c4a74e1b864e1a442f18e1aa21718ac4d589bd220a1f2c1dc8517060625e41ca85cd0b6e235a882c62d131e13041dc85b90c2a17fc33382c7129e43f616a88d68c5717f485e43b98c560ee487989b50d0e26c2879c5f71b110ee61dc862b0c5a17dc3428d89131142ee15282f5216317fc2fb90b0a14f0bdc87843b98d0a18ac2fb8d891d460ee4852c2f521e125161528dc692470b7c2ff85f71aba0a946d0907721750ee649181391289080610083b8a0eb1eb47ab852ea04f0dfc1af4ca9810a32a27c7c0c11df302040a84e51867636341e549498a1e1434202848f1ca1251e4a38689129103d607a82a705193ba621390bc9db318a429f479d893210943ce4eb380e2025a753c3850072010c7094e7986461162164c1fb02860b226d6cea905ae070c88287c89abf108426587c099cf375400086a09543132c75749619b5a0352477c0b31e29238e1c98786918f132428648a18b7a43ca42fc60f204d0cce2e283328f7313a488e47b78c5239e2380c639221514be311852e858f0bc416346918c461ee2318c5bd1db1100614a8400866317fc198435383de0d4a111c4ed1c9d06be2de8ed903861c0209cc1af087204e411184e51bb61eda138c4c521a1088e30c86890272358431a8e4d1c8a132487e822305aa231c455885e84471a2430c863504422a842c4889883831304262896082731a143448139135206bc4b284c50c3210e40e088a7220e23520e0c14509f2139c17d913b214904e634286890c6a186445588a7083e06bc4b284c5109a212411082fb11aa07e416a8e5f0b12429c3e487c3099204c409d81390dfe1c1431887b30446068c28d80e50d161a4436b86f3035a2b7416f89050536090c13881c103b11ede89c850d0a1e180c1c487b708311d86270850e8b13107c26084ab0cce16242c587b30ee6357a0d7c68901b60b4c3b081af0c3218d44508e4d1c8a132455091409157107c260912e91431a243b081af114244f444c48a18d121d8406d82d3035e1864110841f09823be41708e0711423a9c42f87c91cbd219e32190748ec335840d7c761035e1a2406d82d30d0a26a44538f5d20d2267c4bb84d915411d860d786890c321a1431a841f098244bc45341af8d121a1485489a90d12036c16986190d0a18d411084c1083e059c426884911aa0c0c72f89770f921f0c1ca87b30ede12c409d8139035d16563b987790f6638042ca82ba860f0e1425140db860e036c45584c10d1219943b08e4d11de219c55084c909b2143c20988e28ec31a143b080db860e22ac26086890cca036c7268e450992139444c899115430b8c30c86351dd1036e30c84390d0a18d411089a91eba036c26488a7133e0b8c67348ab860e1a142608689215235844d443079542358434483070c32219c88388aa95430c1c8a147618d122412183cf8f060e0b7c6b08e4509de139434486190ec2226488388c68ec31a2420e86190c6a0884897888921b21dcc3d98b5b05aa217a183cf8f227e118c20e86890c3210e43428635044209844d490a9060e036c45384c901d23acc5508760a27f3e3c20e86890c321a1431a8221225e0b7c20e84630872229c89f84f112ee43643b987b316b60b5446a513f85be446489f51438d121a144824f8f8c321a1431a8f8f0d12267c6b08e450992450627290fd912643f44c84f8f9c9a3e3a883c5c1220d3e3e7ae86850d123e3c20f89a89f1f1a2434291410d123d7430c86850c6a13b445382e31f1e26a28a0c50f0a1a213c4258417093a01b289fc2fb062535862798d6091df23bc89ec4e51c8944ee16f850d222a019c0958d7481b70b7c06d513989ca1e8c25a850f222a0e8489bc06b083144d617182bc9af702846bd51339c020aea898c3b50a23) (ReplayFast.packedGroup 6 0x267404d818d12963aac110818f136e173c6c285c90fa6389420f898b055f44841698902831f07fc452814d134e3a0c3dc89632122262a0c6c1ff114a05344d382b109aa00244ce84e905d20bbc75182db120634dc16b88d2813705344d381ff01362292004c1ff114a05344d38009013704c409b8777129500260ff88a501d205344d3842105620ba426a8009031e0abc36a858f205500262ef81ff114a03a40a689a708420f54158863b05d21354049830b09661dd43b987790d2e1cf43ae86d50fae37b4238818d0ce6123c08f8347014e161c2e7839712c639c41b58009069e1cbc39187630d6a125c78384bf076d00261b58009062a026c1da86b5097e38b424b4397872e104c1fe430b8bbe07fc45280e9029a269c21082b10c7613541c7858f072636144b187d508261d7472042b1937a0ac44ba82c989de3912158c9bd056239344ce42b1829a269c0ff88a509a60e54158894b137a3b1c494822105c604dc21084b30ef238046d28d6e856326f40ff88a505e63b1c7228e0712521324275863f133a03a4182814d134e10846f585a71c0e13bc09889b712ea0e541a58e05096507fe0ff8dbd129605344d388d303f20b542e082b112c60c0c4ba85d3072a0b2417d830b120643c416f8929169a36fc6e2430b9b7a252c46985c105aa05344d384d10c4235a4223899d0446262a164c2e105ca24a487882c912050ac66de894b11a60b540fc814d134e130c15882e105ca24a487889030c42087c75487c31af20aec09890b5074626745508974856305344d384c311a617046de894b05aa07e46e1890309860b5417d82df1a6907fe6b089bc829b0c2c4de814d09ce2294270899d0c72138c4ba85d30836252c6bb87d30e2a0b9c0ff88d31c2235a40988d71120507fe18589bd029a138c4ba84e1133a18e427388a5108e210c4c582b1098a258c25b81ff129512de2e98d771d3a1f4a158c30b137a053427084e709c625d4158894b0837211c42181fe856326742e98639114a35dc3e982b10d2a262c72f88d2829b053415a88a481eb180c30882f701e90ad60a290a9217e1434287814f871210620a6c30b137a1a040a684b91ebe12dc7f08f6b217e16b44ce841b086a262c750896312ea18e426285d31752053c6f9894b0f2644ec481414f933a059c494810b1ecd053618589bd029e252c173814d1eba380c4ce8e9d0fa61c047328974829b053c0a6813112c60ad44b1894b1086211c83983a50a1e14341c4879d120640f44d8913b09ea10624d8c0db084e038489681c904b91e7618589bd05ce1a04169821f1a761e7415b42b58b7e0c2c4de814f12960b9c09882cf0a1a0b7c469890303f23844310821f056a1e7670084c50fb2262c6be849912ea1c044ce468189b613744ce84f512e90a3e1458193051d0c2e3ce83a112ea16942728f531bb61a0473f86030c8e26744db8d53096e24a41a5830b114a377c26c80e9196d1e7627284b50c0617747a9467f89d619fa337cc3706a10f9e1ca8d5f1b2e0f9a2edc5db080519b604490dc85931884164894b043e08e446985c105aa07e417388a505ca24a433786710cda42a418189a712ea16241ca907d0f3a26742108f5921f2145c4db89b120de18a419942c983f60b6c17682c912520ba44524ed39ab6240a74ec98b0d2a3a7449482b111a6397c26089a71eba42a4834899d114a25d41738d69214a240a74ec7151b8a234a15ec4cd0842447c71282bd0fa616443394e8986fa0d7a6e1c21f0c420ad22cfc63d1b8512f632d90df0979150e2198435084e167c2a14d699e9e35a43804e6389a612ba6b8c2df1ae1140e17f85029c7b148428f85809c3716fc26190ca9bdf1f2c72186309b8b0b5483245578ab6155c18e906c9b8717446e14dbd82861dda6d0c07b005135fe32d90b89aef0b9c26e86728f4f17441a585190d46358c6e287411eca1e9a4a4c0db006e00d412d4543874e0e6c2a1452b8ab641fc2ab4325864a15c429547878ac21e9a2f9c1371d9617cc256462d884204dc25942af855e12ca06dc5f71b12036a157c7790daa063a06dc62d0f0e036c157868913191d66264911281b7036c15786890f0e1d6206dc2af02721a2406d90a508d925161c0835c87730e6c1e440db8f0e0abc11c83b90d122594751894d01b6429c49547599d4625321dcc2af0f0e0ee43ac85ff0d1225144958139058e25323acc689133d0ee64a483b90d221e2c3ac8327055e12447444d5d8b5a0f224a4c2af0f0e15741dc856b0c5a26342b089b91e663a8c495813912991e2617c8e068f0f1a1415746158f5a1efc3ba86511c861a422e5c5fd0bee3d322a5c11d036637bc14e454989a6111a100c5970401111e3c484c11cc10d6620f8327097e111a157c549055e17f434389a71ada0d642a48687055e269c316907d0772145c30a85f712ea174c751894b0b96267420e84d711a607e416a8787125242ec17a89b71b4235741a580e503aa152c2384787844235fc6de45cb9d46252c2dc8f5d12c613142e587cb0562199a2e5cea31296145c2e188d286b3152434382af134e0ee42dc862d20fa18542f58639133a13d42708f5d12ea258c26283270722252216cc55f11450abe2a486150c5a0abc16c86871d46252a16cc687131624a420f84c10c760b941108d8105630b5446942af8a921a1c15882af1da6)))) (q (q (ReplayFast.packedGroup 6 0x25240f6803f0a3e1494130826904c62a4c5b2813302ce06640c98ae7146a2afc0e6811d12c63ebc7d48e9e8ac70a540ea851f0a4224a44c58a931e0209a44ba8b891242158c493497586ca38f24a4c639129209a4549897513170d944078e3d171125d631c894904c62d94573896314d22c4411f81191f4a07b401f8d570e1a25ae49482a292c7029c4a2480f86ca203c1b6894b8d2a2dda4a4ca69023207b458881b5047e075c3758707053924a64948e3d071a19545be4945842a28d21e4c3c91df524a63298b8887bb01c4290852307ba3fb45bc83d507be40c45bb4903808a021a469c80b0435217e338808e908715842af80088c7f05c450d429990be08ee0b4816b142d023e14c823b1086023c0ea85c90c7e234a047c08f1016172431f8b349203010c023821a91a72d2c1318b34847708ec14cc08f125a1a24495423b8a3e148411d830d0c7e0a62452c8d315b522264548689114d217e540817d143d20fe01a85250a46020405f8028853315f45b9423b90be22245a7884316722294047860f0bf60a64547823b1292096409980bd02ce06646e78adf145e01bc08e80a7218a025a11dc23b0a3e23f42e4883f12090a664218b39011e14842928269053108ee04785210a4a08ec14cc1e9164108ee4218b39053208e4047851f0a4a09a454789031202048c11d49038472210c59c851f0a4a02f411dc1d10475240608181670326066455d8adf145e029c47ad0c51f5d229602280471149222647a860f111123d6292851f0bf6210c30781cd04ad23765448aa90a8a2a5a469cf8315ad217e421808f0c1e17ec4698b39169e0bec46e825910be04cc45248dd8a42234428f89af0a4a0744724890091a714843078e7d128e0b5446848a5951e09a459048899cfa1e72423c98d108b1a244c748438b9218fc1888b610cca2eb2420c4ed026520fe2af8b60902b205457547d587aa36c231fc63f0fa920de1b6836b174d205656b854515fd203e1b9837916f9202e290852503d11fce1ae8b768fb32ddc2948b148fab147c4d985211372158400447d3925600244a687b9827226320a4c14915fd179e4d985e7120915fe1c5857e8f5727f41d88b788f3b38dc16b82d511b91c061ca8e628d330f0c19f46958a42148c23c835e8ce72c042948b248bdb114433745d38c02183c146820f1e0105267cb8ad2811f174c04782a50b0e148428f857d0c7e3e3458d867303861a2446b408f8ba6098428f85250a463eac04786950b921a643808b4b14f204647c68f7d163623f40f8829d1e921c2405880b51c3e1afc6e78acf01aa05240a5814100f6020447a88dd10d6283c52485ed203d1a6628f8521006e1fcc41b8f7f107d1a5630785fb1c7d19ce2e9851f0d31023e2e480351f561a5406b8dcf0ba61c045a58aff0ce62eb408e808f0d1226ac2618966811f01bc1d5808f141e02ac821808c8f2700bc0f88e328e0318fc2e94695a14a18043078db70d2919ce29285230ce51b560cd8fc08d331a244da469585ea0a32340c5210a46251231fc5210c7d19ce0a48df88cdf0e14814466b82aa035c0ac80868c7f18fc2b5855f137518fe28f8521211626d231dc6010c1e0854108828a8c73147c29281cc8c6f001c83545eb8a0e100a2e9c5210a3e15f428f89b30a4226e42e982a500123e3448285611636179e0e188d48ba717ac2e982f506fe0e241c28637114e147c4d9884f109614844dc86010c1e0a34004856115fe179c5b946378a3e26cc427884b0a4226e430085a30b52183c17b8dc71f020a2c4cf80fb1b9e027c1fe897719ea0d2c58a8b990a522dda2f5cb470011179e0bb816d14922b3c2edc0c11f59174e427884b0c02183c17a828d0b9f049c03645c98a3e14842be45998cde0caa2c8c38b1c79163e4c6898f0ad626222c3c689120d137605584b7822e06a220dc6850d0e00220f2c02703ca0d721d0c80b0d12203a158c645085a0ac21cbc3a10bb50d26031806509450c2e2ea8643219d0b9e6f28e891af50af62778e3085730dfc7b98479004a0d6a069c0d30016071a158c04500921232157c817102a00a20ffc1ff09b6135c44441ff912613744b5418f8c0a367a04cce59013106363428008829b01c4863413584d2076a099c0bd1d59026e0249016801305344d381ff114a0ac426a8009131604cc4a582e709821a644694009801224a4769809b0266252c10f82b103fe2294173814d134e135416985e705721c6c70086630d2e04d42c885970b9217ac25941358fb20ac40ff88a505ce0024494814d134e135409a8673057a446c2e7899d12ea37844db4135801224a4158814d134e19ac31b86390b3226dc4ce83951bc225d2099c0091cba24a2004c14d134e07fc45282b109aa211442082e90c7600244ba8eb7072a1f543e987050eba374c0c6894b055e063c4ce842101d237b42598471026204cc09a83491cd6240c10e862108e20dac13787b11c1e147424b876d001d0abe15881ff114a00244ba8eb70fa6374c0a690cd134d063e4c59121056207fc452800912ea3adc3e986951206063c75488d2831f262c24c814d134e130c4b1898b031a252c423884305b61ddc73e814b0f55063615881ff114a00244ba8eb70fa6374c2e9863b05d205344d38137044242742e482bd13160abc4ce4009856218ec0ff88a505d205344d384d50012) (q (ReplayFast.packedGroup 6 0x19401c82cf0cd62b7a167c60d0b5204c425d85ab0c1e0b3c16584c31262038416988e087bb0da40548077081e40e43a443258836023a081c0a90126168c2d485211b621ed41ea83ff081e11fc3a482990d6103be28f852307061a6204ecbab172611ac551408b808a030428a400d95fe2bcc2b18aee80172b9c04e8b85064a2afc0778a35001629a4053817902aa054c5a989fd001a01c41ee86b3011502760058a69064a2afc0778a35013a3f545738a9302e2054c081432581de28d404e86070a0e3e1c5738b7916ee05ac1928fce8c0f03bc51a809d0a42148c5c28ae70a1e0e2430383d507be1fca303c0a7030a160677a83259c524422081c9fd01de28d404e8b810a0e3e1c5bc87ab16ee0f6478240ef9702002c5348043107e2afc08180ef15262b9c08883250b0227f43d58f988b03040c1e440ef82062de4021800b14d202745c08035017a03bc6e78b8500de01e44fe87ab015a023435787511fb62ddc1bf8694820718342d48043001629a441f84bb157e02745c086010b46141c573867b170a023c253816f0ce22d940818a9303321a1444d4103813a2b9c021800b14d220fc55f8507170a05bc05d89751fb202de3649108813b002c534809d02b22d4c3328b80813b1604573800b14d200d44fe80ab016e2a4c05e89030b0217ec306845715ce27f405580b7152616a42ce83d1097602745c081030a1902de2c08abf0a262b9c5be80b71fe5040e0cd857e813b2b9c4fe80ab0b02058455f851316fa047c2fd860d08ae002c534852302ce05bc192816d170a2a4c5b28f19024602f46db8103204a0a0c5bb825304c22cfc592836b013a24822c0cb7d15ce047c0058a69017205540a98a3516a627f4053800d00e2410c045457f8afe1314261888c8aff2204260887c816f118c23480b68ac719442f1800886bf02ac7f9435d80863af2192c00b14d205a40b88abf017228d2162c8a3112a0d2c44542a3817a373a077c0bd0da9033e08881aa8173010c41f40b796ee020629085231d11003610180808017002c0068b3f03e20202005c00b001a2cfc08c80b9152602cc05b80cf0b0202cc01e8b79001a2cfc08c802d0a42148c35e86c30d92355c1b2836916ee0d7c23180ef04c209a435b40b980162de40068b3f023200b402280b905461b0c1628325146a00ec34d8e1f0c722c4411f8fc7019e2afc058835d0a2b149429180331b410d764fe8681203d0c9615186c3008a003459f81190c722c4411f8fc7019e2afc05885db0322019c31d8102858b003459f80a9146a158c16242a38016160415142c584222c92151c00b16f202e40068b3f023200b46ab803f00760d7459240b986ca0dd41b4894b16f9002e006800b157e02d459f8119016e033c362870f013a25aa05bc00d167e08fc040400b95ce003459f8119019a002c05580a713fa28d431c803302ae010c82885db160a2e14549897502ea3c2204ec51f0a4207d42bf8b888017003459f81190366003459f85150016020631c8b1080171b6c38586d90dca1afc08c802d03e208fc82280cf05460a74002800b017202dc31a86190d3e07140e3871d0b7a1e0c192400d8c0e003435f851f0a4a02044fe803300f607340ab8b1116a609045738117019e02c40598dcf008a2a4a040cae7133a00340408a35013a18e45888591171207cc16289490d7e00b42d185ab022e033c0598a93101e1a7c6ab86b50d9e3acc4b18945043502064ce82c5013a16445c48607001a1afc021863901022c440f98ae7022e033c05880b31b9e2a4c0338191101e040c108826112422c924cec0ab15cd252601f89490d6f202c5924607957e02d400686bf15ce045c06782c584723e3458882410d6d02765738607146a02745928581007e0b1401681170c722c440f5869f0db606ac0bb8b65128b059c4a2816b1526328455f46078792181a494c241019d0f262d4859d0791181e04e8b25001a1b9431c8b1113fa181c35bc31116a51a063d58b808c0f080c77845818c0e2de204ec2c516f20274054835d842228d2162c3650b01027604e880b04f62a4c0878949005a355c3678962813b202c13b8b6504f62a4c28f852512c61b3c35b8211146a061c04e83d507b207345bb8b110d0207cc5c4400d8d96258c59282c51526043c494802d007e1b2c1ae869b0c0e00345bc4607815e2b9a006c6cb058a0d745498b250dda1cc4303838906fa0e2c5be8b77171211a47a28545001a0d42303cb25058a2a4c36580b30c02183c30385210bf6269c5be8f9108622ddc798899d1f91269e59282c515261b2c4d389750a0e2e124d3c0b3021e1e14077899d84da25145b2435d9526148429183650b0216445c4836d16ee0d741af83eb07de118c5c28a3503121e122c0c51f0a421602162c2c5061e2d922c0c5811f390b1617086010b460b1433e808e858b0b8459286ed0db216ac30785210a4619c45c2831115ce0b1408b8929134e164478c899d1711269e75d8b78933b2ddc2a281dd05ca251a4c5c0af035524a602b892892eb118c290852308ce11ac5be902716ed25164a2817115cd258e290852503d2083c13d821104c22d945498a35030e23ea4a4c03f007a2c9413d8a9292531b640d98ae68ac7158c4a4892903da147c29282a10e0e1bac0eb81b5039a2c424a4c11d15cd248601f8b111f5206d473a45638ac6) (ReplayFast.packedGroup 6 0xcc6e780b1016e0f541f983ef01de183c2fd86010c1a12f4108805700160c8c2d185ab0a4204ec10a8683059a0284047823b0ce614a43ec8fcb161a151439b89470de60b940ee423b87de0fcc021803300f2373c300860d0a3e225c2668891090603cc80c413b8016147c2908a8511ba14a47cf89a28207002c018851f0a4206d4294868d0276268a077c60f0bf6180430684bd0422012c00580310b56147c2908b31162e2b2c5528b95176206d407783150a5215147e5889d13461cc40cc868d059a04ec4a140ef82da08545b840b7816e059c0b481751e060fcc56540b780f2010c0198dcf0c1a183c07280cb042a02dc0588211008601547ca80eb08c60204077826d04d22da459d8fc9025240645b740ef81622ca47e4901b16590276072805500b2002c1ea83f307de02745c980ed062a1b3c399834c810f2b3c52490511761003670f86bf0c6e0232005c59d0016021c2f683430b5200341e786010b46141c33d832481af02ac78d8ee71fed00362a58157001603bc04385ed070a003401c860d0c1e035c303804300f2373c2e780ca81af152c0ab800b01de021c2f683430756003411d8a6f14a2096c509816b01ae1aec71487510dae06ac02e840f02060f6453640d7801a05ac00580870bda148406b8ef50faa29b212dc5250a3e073400580870bda08ec52c80ef14de152c0ab825b06860eac1c2800d00721834307804300f208447538dcf14b6297c065803f03d6047434a8a6d06d21d3211dc54b02ae002c07780870cde10e41c285ed001a00e42d185a90c1a183c11d804300f23a9c6e780b101963ed4093869502ce028c1fc863b08ee042211dc54b02ae149428f81cd001603bc043866f08720e140068039067e384c11d863f0d4229f4005808700720e142e746a1816a05ac7da463f801a045c00580870cde10e41c28a2b143628ec5118a1703e21a5451c804106d21a8211dc00b010e19bc21c800d01ca08ea19fc00d022e002c043866f0872011402486b9067e08ee0598fb5047618fa19fc00b010e17b41a183ab001a2a5c50b8a7d06d20cfa2a5c5250a3e073400580ef010e0e142f6800d0072168c2d4860f0bf609742a586b31d4e384c303804500920ff435c86af152e285c5428a8f07b209043f746af801a045c00580870cde10e43578f248d730034303800b010e19bc21c8a3b153605c47f246b786d2355a359c00b010e19bc21c854b001a045c292851f039a17b458280d50d8a1c3c07786b300ae02bc3038b4304220a745958263042a2daa359c00b010e19bc21c854b001a045c292851f039a17b458286b181aa1abe35f8fe68a97002c04383850072152c2e4c0450b9d152e006800b010e17b40778a6f015e149428f81cd14b229342e485d3160a297c40581f114b609a42a545c9801a044400580870bda03bc537834307560e1401c8ea71c26284c024817114da0da42e446a1816a3c521ffc3790cae07d470b433f82d60ffa151c97b1301073e02282a281af05ac7e74087810e002c1c38e3c810f002c2898383205218342fd845b0072021c06e804500d9021e0058513070640a430685fb08b6037474a851f0a4a021c0e8800d014e148400583831f221ed435b86b312fa40a421c80ef0d5e035c5078a0713be28044f5846903e61a8206bc00b01de1abc00680a70a3e148c1c1833f075600e480f86ab0d3e365472340878a42002c28983831f221ed4814860d0bf6116c06b80dd1d2a10e4077800d0a3e149404380b903a21ac2043c00d001603bc1c19029087214847c887b50072147c35c86b1039e021a35cc00b070600e4021806c847b05a411e46b7906e2e3c1bc8b988d67047c0888a9e8d631abc4be8a49147e288c4eb8a1714720de408f81f3015611a435046af805e00ac4f5469982d623d2303c0af1f4d17265098a6d14de0ffe1ec86e084b700b40178a58847b02ec6ea414195c62b4c1088ad7036a02c452a860d0c1e2a04065826d02ae3d0c56f86bd125100360a0800b143e18e400683ff15fe183c2fd85c90bda3a9c56d8f7b04b6194c11e45c9801a0e0c8148043007218342fd845b01ba01b21ffc3831c7900362e48aef15fe00342f18ea715b6194c00442cf87de36c211ec521047a23da0a0c00b02820b3a1eec2e5011d050629083d51b622bac1ec83df15de2bec28f852307060cfc1d580ef13ce407c35586c1205210e430685fb0282295422d815d1e4a3f54540414181de279c052802b070640a401c851f0a4a17b40708af306d60504540905303a22b4c71e81f315fd050606b89e7014a00ac04980451b9e021c0a083dd1c7a2bfa167c00b0a3e148429182cf15d636c41bd833f0826147c291837b067e0eac7b885211b62012404985a30b5218342fd8aef07fe3e1c57983750c0e116c7bc81031559181e2d4859d079d0b3e00582cf0c0d1a0608788ee8cd71bcc35c461986d6411a303c51f0a462bbc1c180ef067e279c1d58071014a023481c86a68ac709ec40543dd86da1bbc01d860d0bf6123c824845b15b63e8c56981f320a62a04099826104f6404456b42cf859e2bda1a3c2d50ccd0b3e1b4800b059e0d1a1a1c60d0a3e148c2fd8343067e0e1422d4347955a0d1c05489e700e20ec4710808c868f055c3328ade859f16a41a385a3012610141fe83dd0c1a148c28f83ab068617ec19f838508b6))) (q (ReplayFast.packedGroup 6 0x3c00583230c1a183c28f85250196021c50f8aad01520a645778389039a16440a4804b006603bc0078a5500160c8c306851f0bf62bdc22f8441103e23e470988a4806f012c045809f001e01540058af314aa287c556843f016602a414c80d115de1af401b80810d923f24575409f8a4a147c0e6860d00160c8c2fd845d001e183c0ab8af314aa2b4c50f8adf04ba10fc04ec241015223a457785910291022e292804b0a3e0734007805500ae021c10a8140810f00cc292852306b900de300860d006e1222025c087014a02b4007800b064616a42ce85210096022c04e80810a0e2a0450f8aeb15ee2bec2c8821108d60ecc40a83d112b50276056800f15dd022e57786010c1a141c50f809d0919012e300860d0096121c27583248097021c007804b011602dc579809f150102de00583230b5216741e8409f814a003c02a80590016147c2908a1f15d61644108831508d220541a8895b132a1cbc19387630925022e0258087015a002c19185a90b3a0f3454d8b8b173611a45cd800b064618342fd8b9f08ae0ecc21d89528097021c05280ad00b2002c19185a90c1a167429085230bf602047ff8363079a2a6c51d8b9b17460fdc5d084670116012c56280b908ba29bc21f82a2811716a4290852305cd021e00789e68097119c005851f017606046ea8891064e21fa01bc37d1f21003e02c800b0156029c0438a0313ae16441088a0f13de027450083150a8a003c4ef803713c602ec0b4804b06a21b447ca404b813a280423584691416141c5034037801602745008315017241444ed8a0b02ea11ac8048784801f02ac0438a030b22283c05389d7042227bc04e8a010a8a00dc02185db001d00de005851f0a4200dc0258832801f021c05580a713ae08444f78a030b22283c04e8a010a8a16ac307852113c6003c4fa82cb128e0acc10a89f8809714a44f5400f801e00d40e780870156029c4eb821113de280c2c88a0f013a28042a2800b0c7227ac294830d13c6147c29089f902da027c44e400f8156021c4f180a713ae08444f78a030b22283c04e8a010a8a010c00586010b4616ac307851f0a4218e44f58529001e20cc10a8dcf13f20b340b68947113a066c07d868307ba247a007c0870156029c4eb821113de27ac0da800b14061644507852913b602d404e8a010a8a0c5402580590062147c290806f042a27e40b6800f0d1e227439c86d303363f2c1a8813d0996282a043c0870016181c19183c8810f149428f81cd014e002c2c880871492288c29480b7147203f40818a3f027e011c405820f04c228c40cf808b0ac6286c515813b02da195c4b8889f069604044cb419f946228fc51c800b0c02183428f8a17091211a47c98173142622447bc819e827f029c0438103147e02dc51c800b0b222924292851f039a288c2948521144e15144d685910ca2292209dca3f1492147c2908a2b0cae26b2081c0a7010e02dc51c800b0b222924292851f039a288c29480330a420e240818a1701de289c2a288351c26174c5158269123d040e1c480330b9103f604380b70b4616a420185070066021c292851f039a029c51180b701fa01141ea8a3900161644524852900b20c8c306860f0bf628fc20a8103144e158c0368a2b02461004509410380160c542948fcb0e621b943938fb9065a08e421c843f1b6e284a07ec3d5014e28e420a80a7142e002c18a8591149214a402c851f0a4203f451f8f9108d20d344ca88230e6215143938a27065a202c21f85d300da04a450940fd814e285c005852900ae147c29080ef144e3f2c2a28737106a1bcc7098f0b145503be023880b1c26174a05bc0a7010e002c2c88a490a4a147c0e68a230a5202041be81dd07d62914024800b0646183428f85fb148613d405b808b0d2a286c51f8457094e10ec4c140b7948a00cc300860d0a3e285c24381751c26174c515880b144e09a443781a1027e1452043c087013b0fbc0ee4087816e055c2fd800b0646010c7bc860d08be16a482884b5011604c401980791b9e02c410885910a4a147c0e680a700aa1804290848d01de0f54043809d01fa293453a8a5914b629b4294854508d6265204ecaa3175605d404e40fd80aa0164005851f0882034435e86c30e5e1ca407e898309860cba07ec00b06461f647e58672810f2aa458d808714f22d845cc817508d6090478440ef808600cc03c8dcf027e028a05bc043006601e46e782110b22149428f81cd0096180430780b701de028c10a8799027607740818f8b01fa435c58b885f1619040e058800b0b5218342908a7d150a2a2454b88dd036a0c547a289470976040c37641dd8a42148c81840fd801604ec294807901de028c02180331b9e0844300860d0c1e147c29085fb039e3e2c07e84bd21ae020404781dd14ea296c53689690a8a268a0eec00b0a52010c01980791b9e02c4108805500b202441d581dd0e561cb437986c701a211045978b93036a3d120eec00b065e0cac2208315172504ee03c80ef042a028c05b85910c022aa45b98f8b21ae217c5d840ef816e010c01980791b9e02c42c885250a3e073430085a307aa0fcc1f780ef02760854341885f16e504ee292851f039a164403c80430066373c05880b707aa0fcc1f780ef03ba05bc09d41dd8422002c55a8ab115823f2c0da87370de63d1209dc5250a3e07342c880790086) (q (ReplayFast.packedGroup 6 0x3f5c31c480f8bb2433a406c605070e433c31c83350b091fde08b87f69017038474a84590c223c7c12e480987863f421bdc04906f601b2403c17118d513766318bdb1972350c0b984dc832f065c77c480380762fd2200c40118911ffe08b90c101a90c7e18f845e8ff705e40b88c468fef046c0878c7e8fe7044408f8c448fdf05c40bb8c428fd33f7479347df81c205940af807b1e4e116226ec11712c213723edc0c1020d1f660b98be089ef05c427b440188022f9a358c1170d6111fe23f810a8fab04647a380d4846b08d435547cf8f0a3bbc79247b181b6092c309427984f243fa3d7c03b179232ac6598caf00e207d47fc8e1f079d0a4614880908f273cd41f04649823a1e4a11ac1f5212d063e11a818e8913192424447ab98ce33040b88c008f431e840c1816d02fe2faa3d0c06702d605a45f9413f807204fc0b4816f17f500e63d0813f00711e865ff8c65031233223ccc421099e12b23c7c4c11d8636e472f47838086176a0ddc1bb03951d6e2ff861108ad034e08c823f01a51d4608f8e268e9b0e2c20c47498a7233d2399c4271b6904fe0b5813e8e1f0d2c3d8875b1b751b5681b87a6846f007c11b46b78a72074a144c045008e0a2211bc01d046d189e311862711f914a610185290d6d1b4e0f4821a85db23b445f82ed12711b3e0c8815a8d8b16842cd89008d8331c40b88c068d77317c11f8d2a8d6f1adc467868511991ae611481cc8d6f39142758e4511821ae47228d6109de1ada35cc4e511891ade21088bb072a217426986b7096604c409b877711691ade46686170d6e1dcc3ae88cd0c66108426980e91e7211c445a834b060a381c46546b79d8e22c2359c55f0c611abe1938df50a5d1a86271863a8293087c0a4424d849a072a325c64d0c961ed21a0c38706360d0234cc0ab1f791a561e1833c8d2314641a587a08d07011c0dc863a84af089412b46818176119c20a44f7814a431427b467f89820e541598cff0b1a418a335cfd70121153e2a78d8e83af164433581d68cf70e0c20c4673a26e142a135c75d083a427c1358470813720e4344883c8023004404d466f8022394219cc011067108c600882308c8b0044838463f8022363231dc01120e518e6008903c8c6f0044709461b80223bb21d4c01107510cc60088330873f00441cf439980220e62245c011091518660088d948c1f00446c84029802200a2036c01100d9181e3069123001517b630686030c1217f47a545db8022406225ac04109690036055800c8ba702ac06745cf808218621f3c4cb07cd063e308818e8b9304740d945498c3e1522100c58d040116a63108dac888f187c223459d8c3e22aa21bc041086d0c9620383248097191402540fb83f203ea1a3c5c1068d155e2d2855686b3188c1ac4301899e3a6a01ac30100691646053903e89f7191433f439789f60e5a27bc0a51d65095e06d825684bb036c12e425981b60962158c4f70561163e06d8f208ac717e42fd85fd0bee114c128435386da0d4a2a5c61f0f9d151e325907a835f18940d741a7828a069a29bc61b18ed149618b8f2a8a47094c1194515897a10c62a88430897b036c7e144b5815e1ada149c2930516031483c440982ee061c63e40958722102404a83e2891b1eb47ab8690800704743d782a100063c343834483823e06aa230c0111b66379a22ec0111b0510de1b682e6882b05a4076440f814e1a82200c0a70d310fe608c823f05390f8618a836706590f7630985370b090f3e1b78031015e047434d43cd82f206aa1e4c02b014a1a4a1d9c3ef01450d76228812b060d0d3631985cd069615942a3878f07c10d0e0558ff6867f0dbc1bb8d48865f00b40158bb8864b0e442e683e085db26240fc858f01f50a6e10e829b04750b9e0178eea8457036c115825c859b00440228e3a8597099447d42b38c3e13047309088854700446ba429982e22eca12dc421096108ee3128ec4820716f408141dd81b635ca0e7c2db05d906d610e8148833f130430f85bf1cc21eb20c2c03d0d0102de32a86531a9d004620d8010806b07ec772822d1bc2079c325906708c100460088035016d052628b8e2e806b00d46c441418b7e399a09fc18502fa320a01ccc1703022faa01ac035007201a62fb860308bd019e6608c0f18f100ce7bb84ac8023004405b40138a0e0f2a008c03300ce004c0088d61227a0542033c033027e201c76387fb0442208431a8067002601a47268d61020e128c40d87df05c603a489e881d084204dc2678c6d1c4a195484d413f9d8e04fc40688031c9a358441587e90c82187c455913d106104fe763806700d239342518d61027e04e476386890ffd04fe0338013020e00d401c87f710121f6c24880e9188a32d42208cba827b086c70381e8806700d4019813b85b60592081c5170f3e1bdc69e40fd8c4637da07dc63105a2392a05cc21f0c4e13142df80b881df193406d82251afd032e1938d6681730b4c6fe82b6816f212c3448852813f011c02185ad0b4a086a04ed01f07b23882045c37d07de1062043c02b00763e6a040cdb70896114c30940558c8e10da025c2f90cfd00de2dd8f54801f003c540800f009600dc0ac8adf0cca2bda01bc04b001e002c191860d0bf600dc0ab8a5515ee117c220800f15be295400583230c1e147c29285fb039a022c569825d013a287a01bc0370096) (ReplayFast.packedGroup 6 0x3cec1b090770256019c17584a3070a0f2c84a867d0bee242416c815910960b141df81ad0dae38a42c88c3d0cca30ba1dfc4f719f20f6467e42eb8256127c228881b212a186410d42c599a630241ec8cd0848f0bf42d3815d0122057c16f84ef09e63c0c28383110da6381c1b08f030cb219a442587ab1e763b1c2ee8d890b563a642fb8229077e0b640e9855f10561aec205840d058a091c66c823f19c50b1630381ad08021b5c01688150e3e38cc175829702720b1469647ab8d1221a2369c0671f82049c74c8fdf0c8e0e1484a867c8b13187c2c4460b872a1e9a09ec59b2251024609e860b09de13cc0af816102563c0c251891705fa024476385dd003e01f4369453f8a7e1eac0b588068f5730140b48bf68c1704f40af812b09e6127c83b860b05fa20fa305c13d09e6127c1bf82fd07fb18dc189437f8d121faa09ec507027a04ac1fe84a309ca13bc2798917071a0e1483b85a71d8e0c3418882df1b12423c2fb8023003a072c0f480a30a82019c2af857f06fe32fc40f8d4487fb127c1fe8583061a381a1fec13d01c2056424f84ef09e641dc225845308a204ac283830d0622169c41f8e0720ee1eac16c860b0bf6101c6698cfd17b632e41fe86988f57381c32c905b037a148c32387ab06fe17ec425840719a633f465c83fd1f79212e344888a86ff178c1bf483f83ba019a2fdc689110504f60ae80911df6007c03e830d1d8e177409e43af898e2f4460a8cf719e633bc1d7809c8a7f31f4609817d198914f62fd883e830f32040c38c14877f171429f853d03760efa35cc1931dc1155e03d8090873b0f2c010839d1d150a166b58de30466155a006c00d0509095612c86b904a916ae2d588d2863b219c18e8e6d103520f605e90a08c0f00f43034831896a20c46f84529990233ac0bf8cc6863b245c18e4229845214a21bfc821107a21d21b0c37f06c120fe79783ca907b1594438431d8cb24264433831d1b3120e60fc8fa0906f3f7c7ee815087fb20dc6a1439f873e0ff241bcd2f04ca32e235dc6bb1a2120d664b8d2304da345a419c1171be120c61b9836d1a8d20ae6978d13047e318a40ec23f0fa9200e00f881c8fff00b4018802b1779159e2b3833f0fbf35341b38d4a8c0f010440145298fbe30fc0898c4a85970b2c3ff8c9d047e322a26ecc6309ba34bc11f8d12830b15a42b381850c0e327435f882a85cf044408e8bc7190e326c6518529192d08d611a82e690573c948228c8a90471afc0068f2517951fa6016802f00562eea2bac02119c115b660c856d19090b6616c889f0aca22722b6c18719d90cfe1b4833e8acf15b42ba8567135914c629881f103ea34522afc86310e221b442c886f0abe03ea303c69b030a1fa22fdc5fb0c0d20864108d29195e09a46904821904232741318c94904309941368d18903f09941368d1a8c17222c43b888710ca216c2b580fa80cf182c03342d98ad60b6240ec02302a110ae215842721d1206e2d08d5c902b12dc36c86bf1e4a3c6c63947ef82f22fa23d0c0af06ee38ca25ac0af03561b6c36e869f096a0cfa1adc031015e0d6a033c0670f422ffc0c38c6485973c9435e86bf0d921b640d480af014e0b2a114c11704511ab663e88f91899174e0ba85d286b70dbc719431d863a0d6a11bc23702a114c668181f31a650a660b4829886631b940e341bd9f1a06f40e5432f865e31740f98c56865f07c40fa8c5a85cf0b9c628832f17be30fc5dc8c4b06623152173c0a9015e2f7a026c04d06ee102c298823f17ae328c1738c288a632f5460f8c9105cf05c40a6404d8a62013435682e7194607cc64342e79e4a1b0c3f78c2905ce306a3f7c6bf0db24322356c1f103ea0a5c64887ef183d14c601681850a6208fc64f8bef178e408401d8e348a6306140168bc517da32341d8803b001a1a6a11ac405098e08d479286c30d5a20542988cdf179a408460548159a0230648108bd2846b1014263823517d5203e611817317dd2036210912e8fdf05c447c47e980762fda3efc119022e043c63a47af82e205dc3d78c988aef0dbc19645698aee15bc2b489ac8f5707742634639977e178c5e0460d979e178c5e9460b8f421eac0bb817317d114c61bb81f50309131e263860b0a6110262048c128c1702b40548bb48a632f3c0528c12898f02ac05780a7176d129e25384c689ef304c2f18c18846b00ec0168bc3190a320463a9021023208d2204c40919d10cd60bb817119622f248108cae859730945fb82cb18650cc68108377007a044c0fa8e3482c703840b1863884bb044427b4247989a178c62a4229823a044462041dd808601b20b1c16305be08a4306849f09420774123853100d9077607082df0c1a128406d825d04560774302861108be182c198850f206a1394874433181c20b7c0af822b04ba184403d82a310160cc2114c0e104aa3a34114833503991f663f787d917b918e616f81648c1b0b7c3ef85128c170e0c3f4443797da2ff421b8bf48a63038400c8eff066b372c15141638c720e3407080db05be16142c1816308be184430641638c720e3407082df0b0617642c280db0c0e3c7c298825d066a182c406808502c5183612e853303921832405c41b0d12215a31cc2df1015183630686030c121764407848b1fae02140ae457d9c0e19f42be859b21090cd6302860b0b0a160c19a85d9101e))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc70385dd03f607a229ec74f204514d609286188a6326a4267899e88a71a244b3444b8896114c69c45298d0a26a2290c41b1111147e31e840086af0d5c629430792260c1c49b440792ce101c4bc4515854a089227bc111219100a6021802889bb088489a42938c060a4a18cc3bb0631072e31181ca850b39541424003807e000a135c64104d5135e1c0851481a707c406944d18c461aba165c2cb0d25023e0b882bf0355003e20d800f011d131e1c48636838307044aa44b1908220f2230c11d0226048463f445786d20d3c73d841088a7112c32a8d268897194c3288d248437195415041e983d2086a0ddc1bb1b92074a21bc0090d0a229a215c41b12c9108e1e18ffa84c7098c41a8ca504d2347220ac41b0fa510361ef8ef484c720d4132826319250f262068e8e825304a415542c18cba0b02115c22b079110362fb85fd090d06f601e81bc87931fdc1e48115187d0d2608f834888170dd424a436383f242da1b0c36106c50c7e10f831e881318f431989ba86c7382c1b1440186961b52049c4cb0ba2024a1f3c621120d0c7e0fc913283ef179420040938696146421087c107ce0c7c3ba809303ee1e440ea821a880317bc2f485f10b2a12c21fec6891341078e2ec81e30ab50fee4bb868912f10fe64d4868913550f3628d84230f650f2e2ca84b2863f0e546e08d5e83ab07542cf4289a04e1ed418f4231851208c21e4c22b0fee313a1dfc3811f890ebe1c18e8086330e0c18c402980f20784014435b88b20e0c7494225844a09621abc7fb17c90bae7158ef4830f0bac0c390e6869304540908c74867f3074647817119ad0cd6301845685d310ac22d42e585ca11b475288a685cb11b417282e8865f036c7a842e985d221e218ec0a7218d0a9e153806c860f1a143dc42f985e2068a173c2e70a510bae175817302e230d2175ccb102ee2fe2173c2e702e605a466742e798de05b4658409d870a027216cc04300920fea10bc3570051082e10582170b5d05e66168179197a05c461d42cb8e5e0d4209fc13f182231ec0be8cc2827f04fc601817118d104fe0b5816917e900e609f80390d8205d43f742bf8dae1b643648e1f1e2603b2146c0bb057d08c6118828c858b029c1e642938c220a4a0a6c117029908b65f88c0c827f04c409f418f845a063a161c11f0d010afe088841484ab00ec1e4424783e20fe211bc1eb1e1508d60c88f8e8457045c3f9422987061a52113c28908c1072e2dd85e0837b0454673414d815605320cbc6c90f0905e60ba817917f104ee16f8db68193421c06484d1099a25b2064c96f09ae264a048c2331cee0a2a026c25503a5002e0058e4480270e4c159400b812201340a9800b009a04ac00984a320b2091a009c451002502761c483ca8017024402681530016003e2d1860105fa19f2005c04d0122002c27980bf0256038c06d84a3070a0e340aa84e50cb2362433a867706263cf42a0822702a2171c042400b8122013405f800b09ca065c0aa87a480171394026850701223f540648f87037a0554228851f0c02168c33e813b041e391c0058031001e25f4187809d05ce0d6a04ec09d15dd06f60708f8c8193032433b8647009a072c070900506250326026844b08a6114404886590c2613cc24f80c9045215f2064c091009a112c32c845309e611440de85411d9a171c33c80c884530b0c17c82c4837b0134229844b0cb2184c12581bc813b178c19f84c70c1a103427b8cf9080202720e5c09102aa01320c2cc2b02e2329a064c613058632a2043c24b1e45013611a809109e613940648087009a0d240ab82fd05d60ff476387a5200a0e1487488031d7e073411540c9812201340b180c905fa0baa064cec72009021e0488557009b02441658087012213cc0268f3b1c0e059415f85071e76190c2ea85210cb20f2c064813b09de39b2064c3cb0b8a14d48728ca8809b141c0488087039613cc32c816507960c8c00584e5009a19dc15f85752126113c0b1853d01920be411b404d810e0f2c79b867d0c8e0134096830702c64012026c0911faa021c1d584f303960f2c2778e6d10ce3cdc33e85f709ca0e140b2822905b20ebc3ec804d21260b6c2ba404d875e00b443384c70872058c0d986b103a61b64026818510450b66114860702ca131c16c884b077e0b7c16d87ab03a615d441587e9203a102c6f88439009a0cba123c3850795072e04385c509de141c18e81651e7e3cdc18681ca83d33b1c0f441cb8cfa3b1c2fb8d651b1e086a09dc38d1219021e048813b09ca13cc40184ef0aea3fa40b285071faa0b7c16580871dae0bf43ff81cb0c0e131c27984e51c0e102418882291d8e36240f485f70a82159c12383af0f5e38cc40785690c92307a165c4ef209d021e21c816505be024409d84e509e613bc2ba8fe90a0e3f54043823585fa1022043c4c710060c3418881cb045208d40d986d90dba387c35f8335109617ec20384dd059618e45f18c61065e0db404343358fb20cd47928436846b08d41d78ce90d5a31f4188826519b5103668085e319f510267038f3a88030eb41d885e317b10ebe2b685e30811091e30384c70afe157c2988821048e0eba1adc00b1c660d6c1b38b8a85d7055c18942c5818e058c11b409185fa0242123c4b51be220c43ef409189e6091c095850709de02441628f030796114418342c59c0e) (q (ReplayFast.packedGroup 6 0x5416d8527098603d60e98d08802b01d429389591172070c16d84c105ae00541638f231a11005616d887309823aa43e1876f110a1f144a882d70f1e132400a80f4806f00dc22980fc838b133c316403780ea00dc42280fd931a03f44b241b79bde3aa207ec075006f12fc20f8625091a03f41c98037080a1d6203ac52711be23b41c984bf0c4e107c0e284c900ea03f401b848f0a2101d646f85bb072623b425f832704020ed439d877b083e01d43ab81b6840323b446f80750eea35443ab83590a4e189c19c90c30d8e1db436187350d7e0c9c20f84bf08860de43f887f504021a6c2b785730822357c205420191da237c193841f097e01d43ab85bb015a3b8c39d877b036f3d6c02a407591da16ec25f83270726390c39e852f076a3b8c0f980ad06ee080c03a82010dce06da101c8ed064e16ec39e8ee3072612fc1da80ad1c8614bc0e285270c4e1fc43fa851711c616d41ed84111c2a1d2c70f83390ea61d543b787c92112199c1018a628673107c25f832706b2046c22141c58b7623b425f832707261fc43fa87ad091a1efc83a87750ee607cc1bc873d0eaa0ed47718359015a046c34d80610dca1e6c0db85b51c2a438c30a857a836f06dc10081c4866f3a640998e728617188430b805502c60022035d0771d32042c08485ed08b61164012806b1d210c1603683b9066e006217fc41d0a3218f438742f38c9a0cba16cc9550d12255a0a5c14b130903c608886cd01e1051e09381e8802b00540a342b1802a131a157c015073d0a9e00a82a684b3005435041e9802a176a0bec0150a85054600a866e827f005419c409f802a1912036c0150c7d019e00a863a80cb005422e4063802a3742024c0150c35011600a83a8808700541cc4039802a122a00dc0151b39006600a806c802f11841a48cdc802b106c0318049002e00540218045003213bc15e83970a060bcc0a8803880330c2c00d8405002e005400c8043008a0bf427d81e91ac2391426484e502a2019c3ee87e50fc61fac3f3834d0fc100e601c87eb0d121f9a031c80b109d011e28c84010ee1006e023801b0836213a023c80b0037144c00d8047013e0c2c00b801500c620ec28784eb09ca13cc41387e702a20d2c09f406380160ac427582ff002e0054021804502a200e41bf401b85b2005c00a801900360abc2898e4d0015011e04f825909fe13ec16c830b002e005400c801b008a01942c18047055e204c3ee881110323b1c2b28e970ff1011e18580650b0613ec031804900860114023830509520e846568c3102fa0624666871309ca20da1d0c545074112a627d830b002e00540228947104a3b1c71887fd09ca03a40a8882d026e319a1d0cc3907b2350a182c0650b0601243f387e10fca1fac1a585651a7d027e182809e84b30b8412c809f813e1b142b4425985c2027c0248043209a12a41d082e11d9a18bc763830b04b2201417184ff0fd5096626e825905aa1a243f644dd8d1220ea12cc61705c21a2440087ed05c608843f3825909ba20ba254c8170d122062023c049008e010c25444ff89e6143a16cc4ef05b113760a291028953308468f83d91a4111ee2e290e4827f01240218045027d0d0625e855a80ab0154479913d1bad01566eb80551c9a23c202acdd71ac221a426e834111b612a433188ad03f2015423d88d880ab1e2402a88ff11ca182c00444a99ac221a426e834111b604dc3cc8775006623643c4805511fe2394004863d072a16cc2004033826e108411082e30952198401944dd89a6133c47284ff11e111ee1a088db026e137438b871b0eba1a5c76188eb0b5611ec478850d1ed213bc1ca88e488f7123c24c830111e10d067588dd6802716fc009424b8a72092c2ca844d0681094605e810708f6094219ac5f7066917ee3c980d08bf304ac83b8133017a36dc6d18473065d17c6368828c8bcb09a40888ef684a311cc12842eb814e0bac16245e1871618621adc42506b517561f58e6c8b8f0c5c78c4563826602f483b827d04ea158c239855a8b5f131475a42418f5a1dcc3aa907504820d6207ac0f5099e2212136c43d092503ae05d826d01d516ae2758e4e8a6303a42d544a98c82203221ac3eb20610fe6059844101a10d1e24c898e84b3174428c83950b8207e441c83631eb21f0c254834681eb0fe44af40c38216030c12c40e3a17a10d407a80e322550e8e1d182f1114d136e2e6879e89ab17e4304845a822b04540598785087a3c5a1fec1bb08360ff417844cd842a0c4a178c2f10a610e8e178889309b6133444c42f982620e8a178c4d509b6264212cc1331ec2096210bc14321a907f64c2893f001204e448d418f82860be416d82f1210243820a5c689130d051e16d82ef0eee39f40fe81470296085c0c745ab8c6a3b7a2d3c1370c3e087c169866705661f0c2cb90ea8b470b5c46b43fd899e0ff22cfc45312c90c1e183800887f31a244ae41bb88360fe2007c00f03750b0600782c084ff003c13f4595801e1ec2197c00f065d082e007820a8b23003c7f54291801e0a422bec00f0cd5089e007822687bb003c1ee4575801e3c72040c00f010103be00780ee8adb003c6bf4085801e02122b4c00f1bd11136007844c8433003c10c4251801e09422b3c00f1ed9157e00785ae8ab7003c30945298a5200222abc31506a1150630b861f131d0d361ca834c83d3) (ReplayFast.packedGroup 6 0x2d5c008847d085e2d5402e80a9015a28b401489f280230204008827b166e0a1c1408261139a147428b82f30122156a040c01104f62cdc143828104c2273428e85170102156c1978091897a36dc5838a61047e071c3728709048d02061438281139a17f4040805d16aa0e04218408195ba029c1088a2c80bb001c5ac836b0082004413d8b3700b6147428b805d16a21d2412b8b071b6e00bc530869b047e0cc202ec00716b20dac020826100b6146c28c851700623ec4030870d0e721cb41a8832d092210fc14f8a61047236da008c27b166e0a1c1418281139a03f40f885fd018a2c1c0dc874904262d4400884d70f5202440e681230a6601941088d41055e089c2af817d064100460038b5900b6146c23180f900ca2d5c1948b5a800f049c0088007163e09ec59b81f516be0e3430c40078022001c4e681ed03d607bc02e8b37160e2d7c326847304ea0e341ee405d83da07bc59b8ffd16bd0046003801114c200b4093826100b6147428c805d163e00fc0ed86eb15ba02040658a2d014e1a4c1b284a2819702040088fe302bd0206130851d0a32017458f81db0dea1ce4008851b08c611dc080847916ba2d541aa83d507be28b47818e5302b5017656e8283169a004413d8225166e001c530812704c203540408b51070a06a423b8b5d02f612dc36b86db0e5e1c2c1238b0700ba032a0d4c12709450206040801114c2062e2208b5a81ab02bc04bc1e916ad020613d8b370022089453082610faa08fc1198b06800f00445308261139a147428c843915ba001c22784490aea09fc59b8225169a03f43ea823f160e025c0ed8081163e032e8258b5e812f1bb437586bf0dae3c6c55c8fd516ba05ec0d6400795ba10e40088a61024e098428e85190a2e2d4404b827b000e2c7c06a81db0dda1afc393906b07c202c41e98b54812f2d4404b80cb15ba10e40088a6104c2147428c8517166e03f40c585f70bfe18a40d48b1f0516076c37686bf0e4e3c6c1f08ab916aa11e435c41a984c2097c40e8b0683172d4404b801108bd03f64e681ed03ea07c458f8b5f160e0a041438340812f2b7421c812700b6146c28b80c508e642340b3809700be0cb439381e90db2262c5ab409788e6031484680070852180c30885fd15ba10e40088a61005a016c28d8517012e0cb4393872d0d8e3c6c8358ab9000a064434d80a71459025e130851d06de0dcc1b38b5716be2d5414490130aa228b458f828f03ae2ae2003c16715ba10e40088a61024e098428e851b0a32145c13d8b1f01aa076c37686ef0d7e1c9c35a8f1b20d60cb455c800700b2064404b8a2c81ab016c28d851700be0cb439381e90db23aec5ab40cb88720044530826100b6147428d85190a2e08e4112827b163e035435e86c30dd61ca40ed805f0659020613089cd0a3a146422784490aea2cdc0fa81db163e0a04143855a80bb146c28c846308f22d541b683508023004402e8adc8023004459b812703ea2d7c1c6801880bb02f4130805b139a147428d85190a2e01746db843908a22d440408b1f03b61bb437587270dae0cb41f0805916aa06a40b383d281030a04143808080bb004459b826100b6273411c80e1053a17e438581670db606b2008c12700b627342b1827504f609f40b3810101022c7c1ae824f01c200fc5a88011160e3ff482c803103d62d5c25a8adc80b7273428e851900b62b7408b811f023a04445308b59166e2a3402e826104ea09ec13e8081163e1b8c065405d95ba0444546811714c202f408e8b37023e2d6402e810d139a146c28c8517107a09447b98463087211445aa900316a1032e28e85170472093c0e38b0680eb14040058d8a806b1aa44c5401581fa005406580350982253445b81b70ad6253a01ac5b9006a03f406587770262062c46a88bd0d1201d20c5c131098216e420f852703860b5c75481b705661f2c3e4855d072a390c4bb86b312e63ccc177891103a608740da85a904ce343a03ac3950b460aca01ac1fb01fa149c0658627006a073c20f85170d12235c49681c305ae130410e8245036e3d8c2ae80751dba268201ac41f0a2e235400484c11d5206dc2b087c9137214dc01a892a81fb161c48240158196005407e8905115e07e42d882ad0a4e189c28b84a50f3a130433387c30ede35e40d788e70bbe072c09b854b0be613240bd818b078e331c11a8c8083970c0c43541af872a136a07ec0cb0a4e189c07e88d50bce16f416881f90982199c3e586fb040903f600a85b1043e0ab429380cb0c4e1e7407e84c1031e199c43087c30ede35e40d781310396230c17d90b5116604e446b41cba1b20c0c45e40fd898203f20d7d0b30565063e26085a681fb16c433387cb0df6070c0fc82048197032c29382ec819723b472e8915043a22fc16b80cb035e0a5416d82ef0625032e4c6856b131d01d642189ba806f1a3c5844015806e01d4293801505da032c45c892f05a207e469e82d1043e070c20f86250df21bfc0a482430c9e259a065c527002a0bb420f8075072616ec19384bf01fa070c065907509a21e2c264848f0e7e44c207ec015116e00dc29382ed11ae15742b0813911a23ccc4594015802a0b6c01b855d00ea189407e88bf03960904264818f10c2133c26988c3117a3b74468856111ad072e25f85bb0cce004c3e587c902621cf43aa81ca81fb01d416b80750386))) (q (ReplayFast.packedGroup 6 0x4ac06a8add01421c9c36c8007019e2a32058c51b0a320f641a740ad8e5a1b1c0038a8d00b60fe45ad40a1800e2a34039c17102e628b401cc2151699004656e872d0d8e001c546801114c202cc21f906a8063054c4f9401180621c9456e801115722b7439386d900b6054c4f98029815606ca008c6c9000e2a3401e805b0a3a146c146816901760b0c234868b16ba2d5403b8073145a27cc1fb8f03033a2d340758211163d003603980bb0d15001e056800700722ae40ca8b5d001a298441e801108c6035c5aa400d815a00e455c819516ba0644516800d16a202845ac837115ba016c01487270db20b1201cc00d16a202845ac837115ba00e4530843f00523cd478d4039801a2d440508b5906e2001c28d85190a2e20f4231801116aa155c39887270071004656e8011015e2d5c1be80ca8023001c41e847d0902118c0068b5101422d641b880ad02ce2b7402d89cd0a3a145c008823901b616542b38b0704922cdc0f886df036102860568add001a2d44018800700b6049c07987db157202845ae819b145a00ec053807701a50286093800701e61f6c55c8add107a298408380b1015a059c0068b5100b603dc5aa82b907aa0bac0508a2c81ef016c28b818b0bf503ce056816715ba00345a8851b0a32145c231847708f22d745aa83670aae1cc439187270d6a1df419583ab01ae2ae40798a2d03322d3407b867109bd03de5aa83d507ae053c5ab40f3814e103206bc00d16a20d9c28c85570e4602b456e8191032628b45a683df205d02b656e8007026602b45ac8fbb02bd02b6003813314c200345a8805b06e210fc01487270e5a1d9436384931e36118c6ef8ab880c7146c28c836b0595013618b854d1e8240042a881bf07d2157a006cadd00c600340a38b58801b018c003804d107a298402d8b5b087a02b41d583c313e602ac06b800d1572059c6ef40ad80c602f459b8007009a20f45308b5b087a02b2062c1f1018a3c3c82240ad891e016c28d85190a1a19542ea8b5506d6125c3b587630efe1cbc03d834f16be0f543a6404d80c602f459b814716b2018c1c180cb14c2118c05680fd06f22d7c03280f701e6013207ec05b04da2d6a026c29514c2018c003805b139a147428b805f06d62d5423f831716ba3d040268b07018a08fc3728f110db210e41628319043228b2026c539009902b624780630706032c231805b0ed61d8c71686e90efe1cbc36d807b16be02b402c81b2815b2984031851b0a3202b41a8805701562d5406289f3062e202458340cb82460062060c65706f214f403d408180f6115480a40638102018c2318add16ae2d641ba80af000e02b4258850a815b2d6456e805b14c22d6c3b3826c80c72b745ab80af000e016c28e851b107a298401680ad145a00ec03180b101822ae403b816b0195018e0568a2d0076001c41e8a61005a2b745ab808116b20dd40578063166e016c08581671c46016c824869f16be07c40f68b0701f31d2458f40ad800e20f45308add16ae02045ac8375015e018c59b8215169a03e4056810a81f300b4060821115722c7c0b6803f03da20ca069c51d0a36041c08480b102ce032e345900e81030e14093801880c7049403182cd06f62d7c1c28b5515ba2d64166836516ae001c28e851b0a32145c057808114c204cc41e846300220d4411c824f0e622c1c37281f3038d02065ab80af024a146c28c808113e6032c51683d90bc6115a065c0070a3a01e4056810908c608441a98b1e815b066c2854081819a2d5c0928089010228b43678125000e1ef40ad4081800e0f640a6816702d61ef455c401182ce36dc21c8750800f004458f80ad024a02045a8800703de018c5af40bd87060b32003c0ad024a001c5ac80bd06ea0de45ab806516bd02f6130851d0a32004458f81db0a2e02b437a879b01022d44092800716b2018c5af86510af102060568011163e001c5ac82610a3a146c28c851706e2034c53080bd010207ac5838f3d0872032c19640d3800e2d641b88011163e098428e85190052032e39586f303bd02b60088b1f000e2d64130851d0a322cdc0f681db0dda1c9c0568a6101962d441b8802881972cdc0088b1f03da098428e851903b61bb437280ad14c203145838225000e2d6437a879b00f61adc5af40c58a3a145c11f81c6815b001c5ac8b3704c2147428c8011163e07b40ed86f50f3601ec5af81230102018c5a84091870e095c1258539200d0206130851d0a32004458f81db0dda1c9c0038b590a36145c02ec37100730cb421d8b5a8023001c5ac89cd0a36146428b827b05020a1c59b8011087200e4091844d16a20dc4196872b0e4a1c9c3bf872f0db201ec5af805d097a156c212859109ae059c5aa835108ca2d740cd8add145a029c241405d800e2d6413d8b37002210e428b851b05020a1c4e68039089a2d441b8832d0e561dfc03d8b5f0e4e048c58381f115ba183c2f08b5516ae01041e74039802209ec59b82870502001c5ac826114c2089401c87090f2e01745a8807b16be412c1238b0680f7146428b865703ea0de42bc405d800e39e4008403994c210e459b89cd0a2e1afc37280d3160e06e412f86290ab600e45308b5916b63bcc55c807b02c9004613d8b37000e2d64130805b0a32145c0088b5f0cae07d41bc85790f361c4415040298a36145c21f832c8023020407f80f900ca) (q (ReplayFast.packedGroup 6 0x244314804f018a00e402d844900fe00dc0868117021e021c53f82a7020d01fe01e803b142a270451481270aea041a008c007002201fc04b802d0a3a146c5728157157a02d478d86bd0d7e1b2436c828d1522026c5c18f8b1466026601d8098813705bc0d6409980ee00da04bc11715c901fe1c183c302ae3c9c010801f003a01bc03f807d00f20cf47c2809100e6031401c809700b700b428e851b147a016c578409787860e0c010833d08923e14066813e807318a41e180b3016a29ec4e28ac700722adc2248ed90aea166c33d8f730bd502461e1862902ae00b428e851b049a14ec0438091006e02cc05a8a7b138a2aac5638a19024e029c22485070932034c082827f03490246020803b147a270451b855f07da3cb2043c11702322b62039c02d0a3a146c5578a2115a202d402dc03b022e00da02cc809009f2abc510840f15a100e656384a100c900c65bf815715ea2b2408b80308023001c08d801116fe055c5648031816a3c9c016851d0a3601bc03c803700762902008c007006200445728b7502ae2af405a8e39081e01645198fb500f2059c1d940318236146c28c836b06a23dd41364011800e0f0c0ab801106320ebc16c84bb0986052a008c3c30706123c0668e7309aa449c20c84e907e20fac2778f270afa00847a085550a32266c3428998800f00445ac804f000e2a340438a61007204545ad4011810e29840188add013227cc055803900222d540038a8d00b6141c0d58b5d0dae11ac0cb4039813600c2008c09913e6001c546808714c202cc01c803100222d4401e851d0a360c5c23a8b5d00e63fa42318091145a01c40c48e1c812302440088b51062e02644f9803108ea2d740398fe908c6001c5468f2d0756025c0b381811ca62ae2048c099012227ca04bc007151a016c15f809680e7001c546808714c202cc01c8031007a0f541f78a2d014a01c40c48072813302840088b51013210e401883c3010e29840038a8d0a0e2b745ae846b1fea2d540538f2d07de28b2050c0990872021c5308031000e2a3456e80cb0f9d026e0658adc813300445a880310452008401880111e4e2d4204bc5d315b902460558adc810f021c09581e90061021e5ac8091010e27ca048c097009e00c40088b51000e2a34211815316aa2b7455c836b0be20172043c09701120264583809b012e022404c8b07014200445a88007151a273428e8519166e02a45af8f290a72009c18d8317010e07442c78b550ab602441b5805d0a9e1cdc58f86f3026902a6027805b018102860088b5101362cdc0fa81ed01f22d7a04dcf3d017e058204cc01116a200c41c1809903e2006c59b4099809e016c04d8b5f0182026459b409b81322cdc56e804f007200c40088b51000e2a3401e805b139a032c055806301e22d541308269009a2c7a04cc01116a200c41c1801a812f013c018801116a2001c546805b139a147428c85170872025c4f98add019602ac029875101e206ac5aa805f06f2098436b86d9057e0c5c5af804d0dd61b941d58fd1163e2c1c11b81c7166e08e409440978872013c0038a8d02a62ae404b8adc809f118c02740979fe6016411e405386d6415402e405187860c5c736903b07da15f2027c03100222d440038099151900e6018801116a2001c546802d00a2014c0278a6115ba032c01c8b59012e10e40de84630133119c2348b5d0baa2d5204bc01116a200c40168a61005e2c1c01589f300722d641e1851901360e0c0038a8d08460ebc77e8b55003612245af8469166e195c4144039870600d60958018806300445a88007151a2d5c0188b59070a2b740578035005a00ac53089f3025611440a98ab9201a3fca01ac035012e27cc5ab8add015e00445a8803116b20e140038a8d00b62d6c1d8898b057e0594231812b08a2128a01ac03515ba001c01c8a8c812f00d456e8007151a025c01cc1730071025e5ab8add012e00d40a98a61000e2a3402d898b0dae1b2404c88fa806b025c516803514c2001c54680b315ba28b40b88b57015e00445a8803116b20e1402d898b1f6a1b5c21c872f0d923e5423180a116aa39b467884ef09e21482050c369016100d656e8007151a05c45ab805b02a627cc5ad80352041025e56e8b57000e2a3455c80bb02d202845168077012d028656e8007151a2ae45ab80af1f7a02660088b5100622d641c2800703ba04b410a821104c500c60188adc812f02a40088b51000e2a3401e805b0a3a146c34680730d960f541ec80ed16aa118c73640738a3a146c04c403196ae02bc0188a61014201cc21e8b5a80e7001c7f28a8c8063001c546807316ae123c28580af06ea00445a88007151a025c21c875108c611a45aa8fb31cda28b41ea80311c521b5c2414031800e2a347e68fef0061025e057837500222d440038a8d00b606ac36b872f00ba2d547fd83ab0dc20f5473684631fe60afc018c0311571017628d851908d20d42008c09716b2145c28d801100b9025e56e80cf16ae001c546809714c202cc008851b0a2e032c5ad84412082016419640cb800e032c54640cf812e2984008851b0a2e062c2bb40978a36145c00880cf16be0dcc195812b01aa025a067c12b019e01945ab40cf8a2e146c00880cf065603561d68b5a819f0dbc0568b56819705a40b88175157228b48288b5c815b04ac032401195ba00445ac80ad14c2) (ReplayFast.packedGroup 6 0x125c24a843908c61492001c02d002e0de4328850d024614642588261006e2dd45a08ae9070607d4055861900062c9a01bc37d003100b600b8b7b171a0c5c78c850c802f00ac00b8b8d16822a545748379069200f4055802c802f00ac01b8ae514fe2bc456c8017062e00f401f80a5143a404c1678211222d00de01b803b16f62a744e9803706fa01040248a3c808302ac038817103561b5c36c8e291c3e3fbc04683d50756106201dc0ab0056010418b803b1516013c12e8a28809f272c024c08b07820eec10c403b807e030401e803b08c6404c50a4041967a2a4401e803f86f200b2012c01d062228345c38ba516922e5c090804115fa00940918aa7007e06ac36b800d02aa2b3201fc17502d205c45d78acd20a2291a006c03d0056147428d800c804b2e9457e8317007e04841c1851d0a3218645998155159a00940d58f990dae0eac36486eb0bca076c5538261107a3c647278ffa804b05bc0b48baf0b8e2a9a00ec311003a28345c38ba5169200ac1c18121007e0094020c0ab15f900fe0f881ed1632148c599402586d6010428e85190d3a018c01c86f308c62a9c091883d0c3209840ed8b32803b0c4428e851b0a320db400e8383004a00fc4f88a0503ea01ec3ca872f0dd60d4402e846313ba048c41e861904c2076c4f6403f806e0db4020802b015600fc016804903de07cc58e852316050126020836d005a1474031803908c62a2c091883d0c3209847df8b1c807f02ac015803f006f047408f8b44804b00944f2802b006e2bc40908ad8806f00dc01fc03f168900de1b6804115b200b60fa8f8900f500964f280a515e20db428d851915b2287403d87950e5e0d4402e846308ca29fc83b819b15f100761b6804113f62cf45bd802b03ea048403d879b00c202ac572401194ce276400e802d14ce00441888a5c80233fec5358319004a29c41b58121009229dc1a28efd0e9a295c1ea81f100221cbc01b404982420dac020802b03ea01ec3cd80610156294a012cffb14d600ac52980ab023a009453b803f83ea00fa012c383067a009c0128ffb0632270c1a2874d0a0e3cec2eb8049041a100a01fc0410a32145c1b68058807300f42348062806314e47b78f28805b0f0400e831913b200c45358a53007229c41588a5d01560eac0168e1f0db2172201cc9d914a602ac1e083ab06d600b43558e1f0e461b6401c85c914b900c61e083ab06320c5c01f8475056229cc52e8a530156047401686a9006100fe18b83ab14e2013c52e812100ae29cc78c8a4b007e294a02bca71009e29741e083ab0632015c529402d938600b202bc121138602ac01886d91c3e00b680f802c809f29c41d580bd14a608ac52580ab007e29cc018817508ce0afa01fc0ab0baa118c1af8a4f1f6e023c508401d93b200ac21c801d067600fc535804f14e2016c03780bd14a608ac5258073015600f42ea84631daa015a037ca71067601ba039c3c9082639b2037ca5d087241740408a7680b70cec1888a5d03ea015e82e8a76809f007401f8a6b08261264736403f803a0eec1e089d90056146428b804114a602ac027803f14ba047402b8a7706da07d402cc0610f36194c2bc405786764172029c4a1003100fe3978383007e29dc03282cd025a292c538805186d60172027c3ab0dae1a9c1a1901f149e28448288a731c06174c5259057058208d201fc36d0e5e00e615880bd14e20174525403793860954016c219142100764ec8439005a1d3400e8a7714d601041b6802b14a602ac01b8a5d056202f45388a4b045611a40294037823a07d4719402d93b20f54529802d07e628440388311061a2974532811d02ee0c72018c2c5035628440bd821514c900b628684a103d1007618b8e6d09320d6a008c51b0a320dac1a74005800e001400883c302ae05645278383003a0f14508841907aa294c0b580a70b0100760ac89c307860e0c2be85df083100460ac8a66800b001c0028439003a00c404b802d016a2b940088a3313a20ef41e282188023147428d803b00ee1a2c36b80108063055c55e4011814e05ac0d54005800e0044002803700622dec04b8157157a02d406886c70e4200e45198efb0756129c2838b82807302d4016851d0a36026201bc02d0a3a146c28c811b02ae2af405a80d10d7a1afc37586d90072013c5ba8051164600fc01b806f00ee28cc1d98ae502ce120c02b81d880a3013c5ba837d023602d406886c30e9e2744231802d0a3a146c6cd8b8700f62cf41668d931522154c01e803700de01dc148820d1465013e05a811b005a147428d804108d2119401b8a91170601dc7c58a328073046c0ab8abd016a0344361874f0d7a1bac36483bd13a209840278b2300722cf4062807b161e2e1c67a85330412084c2af404f8a3a14640ef403984c209ec13b8a9116c605fc47d4005800e00442318039000a007611480211e4d00161e18efb1e4e123c06684d50042007c00e806f0236055c1c1802d0a3a146c02d805900e60934028804f000a00dc020803b146d001608d802d000a02d45558a19159a029c1ff404f805a147428d804f156e02d401b405b87860e0c016851d0a36031433d804f006e02cc05a8ab714f609e40928dcd0209013e01f803d007628545148535144900e600383c302ae0e0c0088463005a147428d8f271df636bc82f8021003e0074037807d067a)))) (q (q (ReplayFast.packedGroup 6 0x145c4918f331259008e34480151bf6253c10f801f007207e42d987b71ab226d409881c30c3a0aea00fc689001e141c00a84e3005a173427089a109ce14846fd894f0b6600a4203801f00220c2c0b180550072087c1c884c903f2008c8698fa10d4a1c643a38f4f03060f8a011c48f099217bc2f48aed00460f8c3a187410eba1c5416e846f02fe0aea011c16b02e22b0c7ea8a98803f1a2400a800f09c6101c014802d0b9a37ec4a784c50b5e2e743e585c30071003e34480151bf6253c286800f00823d747af834701de00a409885af00aa1f0c10f8d791d0a00e2007c689002a143c2868389001e007c3998418803f003c01489a100ce007c287850d1bf6253c0089059223213142d78127226e1f2427e8d6d0a42180c0bc84cd0766078c16f89bb21da0152007c9a100ce008c00f850f0a1a0e242478dfb129e196c8548f6b0f4641a41cd8e030a42028c84686031c1a00b40088541223213641168155184e0b7c0ab802b00aa087c11f82ff067e26ec341800f0ab200c409e4015802a004402e80610052015c28684a100d9015e34489ab00ba01840148413005a0e542e68015002200e420b805f02c6015428380590a0a395c4da810303f2253c16d801901ba015a02cc68900ba141c26489ab00c200a4209802d072a0054008803900be058c02a84ed1342108402c80630262050c259894f063e1de202cc6891356108402e80610052104c01683950b9a0054008803900be058c02a830b0b660f0c3ad8459058e056406e894f000e087c0fc86a30f66016420440638d1226ac02e80610052104c01683950b9a0054008803900be058c02a816102ba0b6c06e894f02a207e408189b480c3017c02e84050d120054008830b135616cc26183930cce1f2c3e1873d0ede0edc0448061129e018c26484af1d5e04dc4d084ed1151018e3448015002226ac02f85b309860e4c18586670f861dbc72789a10fa218ac12d80c905f222a2030c30b05b605840988143028214842648e4f07f9017e34480150022058c02a82d70071017600a80110a260116250849f0031005634489ab0b66187c20f84c1002a148402f86670a921f243e1802d0eaa1d743b780450a26143c24784c909d2110c3e384ad13420c8c02e8028808b10142098029008a067c24788c680bf1a2401c82d505ae253c751805480bb04dc180881b129e073c49640158d1226ac2d98dbd129e005401684f1224a14342028413091e00a402d80458726130420f861f0566199c09887cb0f921cf43aa83b70cda111200ac689087236f44a789ab0982107c30f85b307aa17341ca805d0566199c22381310f961f243e184c90192132c39e87550a1a143c2478405088a110c066815f02ba0b7c0449111002a00e470d84790b6e0d8c0228b9080bb1a246de894f00b70b5401c405985f60c4c0328f330555015e22c8165078619ea028c49b093a0062027c36119590136308822f018e027a024c395084216cc1a5851f0ebe11c201ec4cf00671904019865f007901161b383150b310106020842d1ada3d74022814f0ec1011627083a509ea10b4886848520621422020c4f909c23d7427a8f5f1f7619cc3de403f8c9a15b201ec22105c6108487d81c508423ce201dd0770a2a030a01cc68711ad00de1548018805f1944699402d88360fea015cc530ff62f740ba83568053106c2cf4025823e386200ec77b0dfe18c4329823a8037171418240178b2607da008c41b108d00360368de2800b1904139400380f20e72000c005000e004400180370002003400b802515b1005e00b838b00360074012803d1605006e00d89f0803b0e2c00d80ab005e04441c5806502562d140208a29009e2d0401c81eb04222c7200bc38b00362a2a000c0370002005c0068a7e802f005c00689dc802f0074006811d150e07b40558016803b0074055802b023a00b4014800d03661b6c2e783bf152900a60f8800d150500760568a9d001b048c0324001806e00a4000803b015600340aa8ab3003a172201ec2530d6d003601b820f00ca04ac0168001007600345b682650d320554563400d815600ac08980450e5e003401e8039007e084438586db077e13dc51b403d81ca0a5402f81f100ba2724557803d16250116055802b02261c1c36b803f03e22c2c0b98da6807f044c01c86550542098413289cf009a2d9a01dc0290002044c14a8ad5005a2b440f8806502562bc41078ae104ca00ec4e380e50e5e0034555803d00a22ba201ec3170a9a01347a080850c9608c2000c9e501ca0004502812b08a21e0c036831902aa141c25c8299034215fc5044001805227b401689e903e2044c10789f704ca0004053821113a900b6129904a8003123c28d8519005a27fc1b5803908d20004805402d937e039418b85510a9a01347a087b507d210d43258fbd0abe121c4f08083037e0112014c065025600f45028af1005a1bac36b8113005100f601686eb0e0e09a40f68113043500de4fd802b004a2cf4032810d0256048c5bd8a9115ca02ac01b8b2303da09a401686eb00771c1c10d403780ca048c548812b16f6043459e8523161e07c401c83bf16e900b60f6851d0a3204d2012c38b0035000e00380050005007600686d6802f147428c86f10365000e0088003025607a2001c311003a009400189f1140a27ec4ff812100f6195c1bc874f0ed2) (q (ReplayFast.packedGroup 6 0x1c5c1c8842b001a26cc00e88d4801f00040078ee91225003e77480228003000c20d800108723a8c00c4001800226a4009800f05e22414016894d00423b9446a813105ae1e3a010c013000226a448284c1001e0bc44cf841d02ce187c2368641043a12ac01940019bf6000421c801985be00ac15280248003003c4cf894d120a00640138965004226e40008433087241a483784148043087c84f87171e9e235200cc001129a241410f800f133e004c0b382e105ca0a4c0f381e11372019c12c84c9004225da000c94d120a087c007899f0026059c00c8d6d12ee000417082e5004226e4799800711aa157407d89b28043187c17f84910011001e8378d5503ce151c2ec80208003003c10f82d30cb6267c20e861f004e25941cd87a31d0e04c415b8717005236043d98149000e26cc0ab85c508f60f442838323000210f41058b6c805318cc0044027843e0b4c007899f0026059c30f8271005202e4236863d026226e485f83f4801f009c85280271c9a003c7678e4d002600b40c68e5d129900b609b818f05a6087c2c6858b05763824844400f9c9a004c0b3841b001e26a2013c02f006200b4260801302ce11b472684e9004e1f1434b87cd0fae3adc48280339d522352018c0510a1900be726841b08723a8c3e9402d808239340dd402b805a0c4a013ce4d1d71008e17b802709ce05140d1802301c60a940d34023828a04ec0154013804636f420d8439005e35843e98013129900be27382b4802735848538905043e0b4c4d482f70012358421c8013026242d44cf86330b12132488a850d024e068a009cd61002619fc4b2830312ed008e0118eb10a41008e21c800900461482006c02f001a395c6e5833b00d211642508f3b00da0a12017cdcb001a395c017849f124900be6e5833b0b0600bc01a8334805f0a1406e806c801b372c19d800d08b20e34029400d9ad6072406c80df00860032013c4e7005d00867368021004e17fc84185a11b5500be0a281a4805b00c4289800500120bf4186830f005e417403282fb005900c617e82ef008a0bd4012402f8896199405b802f1a6100b600282ef05ea105431480dd05d100661d18d6d03fe0062015d0a9214500a620e8da8803f39342904019914e267c26c8976802b15cc2b7800880070bf476680291c6213942648d611d8e381c27d82bd000a000c004846d003e008c00a8947126624ec7378936802b04e40154003800600647664003808a3b1c6b0800508da002427d8e991c62141c766802909ca0af400a801f0006061c2608937005700f44bf40039e06028c82782e70986070404e80028053181416d8e68801f010417a800e8037006c0204025800a1052011c0151d91007e32381fc80373d7c270804d007d005643c8139111d003e270842d0f7613d403390f721e9002e2728308800b002c231800f00ea1a2472282fd1b123b1c16484c909ca381c2fb801b003e008c4b78941123a26941a582e301d200942cb88c905aa37fc002871704d600540a540258d12003c72284e505fa381c01189a500362504164896f0992002c2d987a703f22322011c01f0036003c17e8e071c8a13241648ec700161a240128023126a00cc4874025924e00cc4a34023872a007c00d800f1b1218bc72284c91d8e002c2d986890092147c0748775038a242a00fc01b001e362431782fd1c0e391427284c905921774763800b00ea16cc344887b1116226c43a88a30442024c1ca84210cbe011a00dceb1001d002e00780750d1239147268d891d8e13940058eb1132618bc48c8895127a16744c080199ce60cd428980dd0706006200ac337009d003e3438689002a37ec4a7805b0d12007c02a82df000e058c0088015001e1384273803b0036144c271802d0b9a37ec4a785b3007207e40128023005100961c88dd90b5d008e20b8037025e01b200fc6890036005400784e3005a173427089a109ce14842648dfb129e214442a821f0046004401c802b003e09841718dff0c8203a438c87170df61d14382826f052e00c44da87b7005201ac2e18325012a29fc0128a9c806307e469e402b8d1200546fd894f001e138c016801b0046004401c81f909c2268426486910052396c4da884301f5008e34480151bf6253c10f801b0a26101400784e3005a173427089a109ce1484264803903f2008c015801f213e0d2c38b874307ca0aec0c18f4e8057107410f8621220e37fc320843d0876380400085f480471a2401c8015001e13844d0841d1bf6253c10f862109c600b4273852109920bfc00f8dff0c8203a47608716803f1a244dd82390036144c00a800f09c613844968f3320de1d3479982f5082e0a9c00c90b1066642b200dc689002a003c27089a109c600b42738521099237ec4a7848f0a0e007c01c81f90036178c015805507ce087c01180fb002226d417f85c521ca0ee40448e6d040e1bdc6bc8dff205900ae344800f002a123c27089a109ce14842648dfb129e058c16f80110a82001c20e89231b0e24b200dc689001e141c00a84e70a421384271801b00aa0b7c01d8ce5194e06140b4904f1995006e344800f0a0e005400f848f09c22684271802d09ce14842648dfb129e188410f80230022107417f89bb0056171400d910f21ca049c051853f02ae0614672402b8d121884247801509c226842738521099237ec4a789b51db6) (ReplayFast.packedGroup 4 0xb4c33387c9079a1ecc28e8af52202005a00dc01d00363ae200ecd610031006e00d80190836358446a40198836006200dc01b003a007c449401d88363584000898d0446267a00dc013083600646b082fb1b7a253416a81f9000e132c21085c1072a002418586331542002c28b801b0ba226e400e892b04420f2c38e81310dfa35c414d8904803b149c857401b8a2e3d64110821f125643c448240198006229a009c001111e3584007c18d1319002e000898d12ca00344d94007800e000c29440079bf6003c774800704c244f417284370016106c4a680070012004c48285310e061c546ff88d48027003c2138e9505be127c01b802a801700240058685133d003e00382610002052c007913d060d003e0008eb10021002e005800f1c9a26a2007c6690376002e00382610081001e003800b001e13e4236864d09ea138424c87bb1bba019c00d85cb0b4a0fa41be81e50c5214aa007c4f908da012c0008010800f001c005c91b1d8e06ea003c001001e11b400580110836356c00590ef1afa25dc482800705ea253400c800d12ca16fc4dc899f11aa07e40094019933e26e400489b30f0e1e343c088a111a9001e17a8007215d004e6be89770a32174400981311fe20e3c2d685a5074e358c6d5878d03a9004e2e8851905a6087c00482bb1f42))) (q (ReplayFast.packedGroup 3 0x9476882d5003900967518ecf05ae0072011c41b0bcd008617880108017106c005401f8836267a00ec41b11a9006e20d884c8033106c4244013802e000420d898d0022059c00384a500320e8c4cf80130cce3abc3e189650ede00343cc8131026e35c44a685e705b603d200cc017083600044c69121120a188433387c30ede126400880070a1a13a44bb8701026204dc3bb894c802f106c2df85b90015004e000841b06162632008c01b0032085c008801304460062008c01d1da2007400080110032006c27880090c2e007420d899f0c663994003801d109a21244b28017120a038416f82a2802f130c2df8421043e) (q (ReplayFast.packedGroup 2 0x440b384a50046074c66a801d09323b6c010801f1a1a342c00a85710a0e341405787a11fa6039c62c9077191100762898d07082e19442c28d0c802f001c0128013098610ac000800f003a00340058017002207e40138ecf0046087c765852d0011009e0038001001e00440b38d5b224211b401e801e804b) (ReplayFast.packedGroup 1 0x1400180171da23a8c00380250026130c2158001001e005c768800905b60034005801b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22507 : (runProg 6 (evenMask 217) (s22507,get4 s22507 0) p22507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h88 h96 h110 h112 h124
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u96 (R u88 (R u87 Z1210 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1213 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1216 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1217 87) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22507 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4356 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z6002,Z1082,Z1082⟩,⟨Z2028,Z6923,Z2028,Z2028⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z212 65),Z4994,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1381,(R Z6174 u80 80),Z1381,Z1381⟩,⟨Z2235,(R (R Z7198 u80 80) u110 110),Z2235,Z2235⟩,(R Z3261 u128 128)⟩,⟨⟨Z538,Z5411,Z538,Z538⟩,⟨(R u87 Z1590 87),Z6350,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2446,(R (R Z7484 u80 80) u110 110),Z2446,Z2446⟩,Z3568⟩,⟨⟨Z718,(R Z5758 u124 124),Z718,Z718⟩,⟨(R u68 Z1854 68),(R Z6614 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z2716 u84 84) u124 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4578 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),Z6045,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨(R u87 Z327 87),(R Z5047 u120 120),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R Z1419 u32 32),(R Z6217 u110 110),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2281 112),Z7245,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3355⟩,⟨⟨(R u4 Z566 4),(R Z5496 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1703 65),Z6410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7599,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩,⟨⟨(R Z753 u80 80),(R Z5815 u124 124),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u117 Z1911 117),Z6662,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2741 117),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4709 u120 120) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1305,(R Z6085 u110 110),Z1305,Z1305⟩,⟨Z2154,Z7042,Z2154,Z2154⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z424 65),(R Z5159 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,Z6266,Z1481,Z1481⟩,⟨(R u62 Z2354 62),(R Z7298 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3415⟩,⟨⟨(R u78 Z627 78),(R Z5563 u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1762,Z6505,Z1762,Z1762⟩,⟨Z2610,Z7784,Z2610,Z2610⟩,Z3682⟩,⟨⟨Z875,Z5878,Z875,Z875⟩,⟨Z1962,Z6746,Z1962,Z1962⟩,(R u62 (R u53 Z2762 53) 62),Z3868⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4920 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1341,Z6129,Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z7152,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R u78 Z485 78),Z5365,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1553,(R Z6313 u80 80),Z1553,Z1553⟩,⟨(R u112 Z2428 112),(R Z7441 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3475⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5683 u120 120),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1816,Z6562,Z1816,Z1816⟩,Z2668,Z3722⟩,⟨⟨(R u87 Z954 87),Z5965,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1998,Z6892,Z1998,Z1998⟩,Z2865,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4386,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z6013 u110 110),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2034,Z6930,Z2034,Z2034⟩,(R u121 Z2940 121)⟩,⟨⟨Z228,(R Z5008 u120 120),Z228,Z228⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,⟨Z2239,Z7205,Z2239,Z2239⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z544,(R Z5427 u120 120),Z544,Z544⟩,⟨(R u87 Z1597 87),Z6362,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R Z7527 u110 110),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3582⟩,⟨⟨Z723,Z5778,Z723,Z723⟩,⟨(R u68 Z1862 68),Z6622,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2722 53),Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4609 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1270 121),Z6057,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6990,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u4 Z341 4),(R Z5055 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),Z6226,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2302,Z7254,Z2302,Z2302⟩,Z3373⟩,⟨⟨(R u68 Z586 68),(R (R Z5503 u120 120) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1734,Z6422,Z1734,Z1734⟩,⟨Z2576,Z7699,Z2576,Z2576⟩,Z3637⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5834 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1919,(R Z6689 u110 110),Z1919,Z1919⟩,(R u117 Z2747 117),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4717 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1317,Z6094,Z1317,Z1317⟩,⟨Z2164,Z7066,Z2164,Z2164⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5169 u86 86) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1497,(R Z6277 u110 110),Z1497,Z1497⟩,⟨Z2401,(R Z7304 u80 80),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u78 Z632 78),(R Z5578 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1776,Z6525,Z1776,Z1776⟩,⟨Z2635,Z7801,Z2635,Z2635⟩,Z3689⟩,⟨⟨Z899,Z5898,Z899,Z899⟩,⟨(R Z1971 u110 110),Z6755,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2807 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4949 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,Z6138,Z1349,Z1349⟩,⟨Z2198,Z7181,Z2198,Z2198⟩,Z3211⟩,⟨⟨Z512,Z5376,Z512,Z512⟩,⟨Z1572,(R Z6321 u80 80),Z1572,Z1572⟩,⟨(R u112 Z2432 112),(R Z7455 u80 80),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3495⟩,⟨⟨Z706,Z5719,Z706,Z706⟩,⟨(R u4 Z1825 4),Z6574,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2673,Z3729⟩,⟨⟨(R Z967 u84 84),Z5973,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2004,Z6901,Z2004,Z2004⟩,(R u57 Z2920 57),(R Z4110 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z6029,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R Z2055 u48 48),(R Z6939 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z5023,(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨Z1392,Z6201,Z1392,Z1392⟩,⟨Z2245,Z7213,Z2245,Z2245⟩,Z3325⟩,⟨⟨(R u4 Z551 4),Z5463,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6370,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7537,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3587⟩,⟨⟨Z742,(R Z5792 u120 120),Z742,Z742⟩,⟨(R u53 Z1874 53),(R Z6637 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2729 53),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4638 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1277 121),Z6066,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z7002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z387,(R Z5096 u86 86),Z387,Z387⟩,⟨Z1449,Z6238,Z1449,Z1449⟩,⟨(R Z2320 u61 61),(R Z7261 u110 110),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3382⟩,⟨⟨Z599,Z5534,Z599,Z599⟩,⟨Z1743,Z6438,Z1743,Z1743⟩,⟨Z2598,(R Z7723 u110 110),Z2598,Z2598⟩,Z3644⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5857 u120 120) u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1939,Z6702,Z1939,Z1939⟩,(R u53 Z2754 53),Z3835⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4725 u124 124),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1330,Z6106,Z1330,Z1330⟩,⟨Z2177,(R (R Z7078 u80 80) u110 110),Z2177,Z2177⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z462 u14 14),(R Z5186 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1505,(R Z6293 u80 80),Z1505,Z1505⟩,⟨Z2415,Z7381,Z2415,Z2415⟩,Z3430⟩,⟨⟨Z651,Z5662,Z651,Z651⟩,⟨Z1789,Z6537,Z1789,Z1789⟩,Z2649,Z3696⟩,⟨⟨(R Z915 u86 86),Z5922,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1975 u110 110),(R (R Z6789 u80 80) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2818 53),Z3881⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4961,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1365,Z6149,Z1365,Z1365⟩,⟨Z2215,Z7185,Z2215,Z2215⟩,(R u64 Z3221 64)⟩,⟨⟨Z518,(R Z5387 u124 124),Z518,Z518⟩,⟨(R u96 Z1582 96),(R Z6329 u80 80),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u112 Z2436 112),(R Z7462 u80 80),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3503⟩,⟨⟨Z710,(R Z5740 u124 124),Z710,Z710⟩,⟨(R u4 Z1833 4),Z6590,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2680,Z3735⟩,⟨⟨(R u4 Z984 4),Z5985,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2011,Z6907,Z2011,Z2011⟩,(R u57 Z2927 57),Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4544 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1165 87) 88),Z6037,(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6944 u80 80),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u57 Z2949 57)⟩,⟨⟨Z303,(R Z5032 u120 120),Z303,Z303⟩,⟨Z1397,Z6209,Z1397,Z1397⟩,⟨(R u112 Z2269 112),Z7239,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨(R u4 Z560 4),(R Z5478 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1692 65),Z6393,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7582,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨Z748,(R Z5808 u124 124),Z748,Z748⟩,⟨(R u117 Z1903 117),Z6646,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u53 Z2736 53) u61 61),Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4693 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1288,Z6074,Z1288,Z1288⟩,⟨Z2136,Z7007,Z2136,Z2136⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z396 1),(R Z5137 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1471 u61 61),Z6253,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2345 u110 110),Z7281,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3388⟩,⟨⟨Z618,Z5550,Z618,Z618⟩,⟨Z1752,Z6494,Z1752,Z1752⟩,⟨Z2602,Z7761,Z2602,Z2602⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R Z5865 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z6733 u80 80),Z1949,Z1949⟩,(R u62 (R u53 Z2758 53) 62),Z3841⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4906 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1337,Z6114,Z1337,Z1337⟩,⟨(R Z2184 u110 110),Z7085,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z476,(R Z5324 u124 124),Z476,Z476⟩,⟨(R u96 Z1527 96),(R Z6305 u80 80),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2419,(R Z7409 u80 80),Z2419,Z2419⟩,Z3470⟩,⟨⟨(R u78 Z695 78),Z5671,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1808,Z6549,Z1808,Z1808⟩,Z2663,Z3713⟩,⟨⟨(R Z940 u23 23),Z5957,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1984,Z6861,Z1984,Z1984⟩,(R u117 (R u87 Z2845 87) 117),Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4975 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1373,Z6162,Z1373,Z1373⟩,⟨Z2224,(R Z7193 u80 80),Z2224,Z2224⟩,Z3257⟩,⟨⟨Z529,(R Z5404 u120 120),Z529,Z529⟩,⟨(R u96 Z1586 96),(R Z6337 u80 80),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2440,(R Z7472 u80 80),Z2440,Z2440⟩,Z3530⟩,⟨⟨Z714,(R Z5751 u124 124),Z714,Z714⟩,⟨(R u4 Z1838 4),Z6606,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2690,Z3741⟩,⟨⟨(R u53 Z1032 53),Z5994,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2024,(R Z6913 u110 110),Z2024,Z2024⟩,(R u121 Z2931 121),Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4358 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1093,Z6006,Z1093,Z1093⟩,⟨Z2029,Z6925,Z2029,Z2029⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z218 65),(R Z4999 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1384,Z6177,Z1384,Z1384⟩,⟨Z2236,(R Z7199 u80 80),Z2236,Z2236⟩,Z3263⟩,⟨⟨Z540,(R (R Z5412 u120 120) u124 124),Z540,Z540⟩,⟨(R u87 Z1593 87),Z6357,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2447,(R Z7518 u110 110),Z2447,Z2447⟩,Z3574⟩,⟨⟨Z719,Z5762,Z719,Z719⟩,⟨(R u68 Z1857 68),Z6617,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4600,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1250 57),Z6046,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),Z6983,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z329 u72 72),(R Z5048 u124 124),(R Z329 u72 72),(R Z329 u72 72)⟩,⟨(R Z1420 u32 32),(R Z6218 u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u124 124),Z7246,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3357⟩,⟨⟨(R u68 Z574 68),Z5498,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,Z6417,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7688,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R Z754 u80 80),Z5823,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u117 Z1913 117),Z6666,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2742 117),Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4710 u120 120) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1310,(R Z6086 u110 110),Z1310,Z1310⟩,⟨Z2157,Z7044,Z2157,Z2157⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z427 65),(R Z5164 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z6269,Z1485,Z1485⟩,⟨(R u62 Z2356 62),(R Z7300 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3417⟩,⟨⟨(R u78 Z628 78),Z5572,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1763,Z6510,Z1763,Z1763⟩,⟨Z2611,Z7785,Z2611,Z2611⟩,Z3683⟩,⟨⟨Z882,Z5882,Z882,Z882⟩,⟨Z1963,(R Z6749 u80 80),Z1963,Z1963⟩,(R u53 Z2763 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4937,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1346,Z6130,Z1346,Z1346⟩,⟨Z2189,Z7161,Z2189,Z2189⟩,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨Z490,(R Z5369 u120 120),Z490,Z490⟩,⟨Z1565,(R Z6314 u80 80),Z1565,Z1565⟩,⟨(R u112 Z2429 112),(R Z7442 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3488⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5702 u120 120) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1817,Z6569,Z1817,Z1817⟩,Z2669,Z3725⟩,⟨⟨(R u87 Z956 87),Z5966,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2001,Z6895,Z2001,Z2001⟩,(R u64 Z2876 64),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u87 Z1157 87) 88),Z6018,(R u88 (R u87 Z1157 87) 88),(R u88 (R u87 Z1157 87) 88)⟩,⟨Z2036,(R Z6935 u80 80),Z2036,Z2036⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z249 u14 14),(R Z5009 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1389,Z6189,Z1389,Z1389⟩,⟨Z2240,Z7209,Z2240,Z2240⟩,Z3317⟩,⟨⟨Z545,(R Z5428 u124 124),Z545,Z545⟩,⟨(R u87 Z1599 87),Z6365,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z7528,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3583⟩,⟨⟨Z724,(R (R Z5783 u120 120) u124 124),Z724,Z724⟩,⟨(R u68 Z1863 68),Z6630,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2724 53),Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4610 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1271 121),Z6058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6995,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5084 u86 86) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z6233 u80 80),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R Z2316 u61 61),Z7257,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3375⟩,⟨⟨(R u68 Z587 68),(R Z5505 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1735,Z6426,Z1735,Z1735⟩,⟨Z2581,Z7703,Z2581,Z2581⟩,Z3639⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5836 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1924,(R Z6690 u110 110),Z1924,Z1924⟩,(R u117 Z2748 117),Z3823⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4718 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1322,Z6101,Z1322,Z1322⟩,⟨Z2166,(R Z7071 u80 80),Z2166,Z2166⟩,(R u121 Z3040 121)⟩,⟨⟨Z436,(R Z5178 u86 86),Z436,Z436⟩,⟨Z1498,Z6282,Z1498,Z1498⟩,⟨Z2412,Z7356,Z2412,Z2412⟩,Z3424⟩,⟨⟨(R u78 Z633 78),(R (R Z5581 u120 120) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1782,Z6526,Z1782,Z1782⟩,⟨Z2639,Z7806,Z2639,Z2639⟩,Z3690⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5910,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1972 u110 110),Z6762,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2808 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4951,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1355,Z6141,Z1355,Z1355⟩,⟨Z2207,Z7182,Z2207,Z2207⟩,(R u64 Z3216 64)⟩,⟨⟨Z514,(R Z5379 u124 124),Z514,Z514⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z6322 u80 80),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u112 Z2433 112),(R (R Z7457 u80 80) u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3498⟩,⟨⟨Z707,(R Z5721 u120 120),Z707,Z707⟩,⟨(R u4 Z1827 4),Z6578,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2677,Z3730⟩,⟨⟨(R u4 Z973 4),Z5974,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2008,(R Z6902 u80 80),Z2008,Z2008⟩,(R u57 Z2921 57),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),Z6030,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u112 Z2058 112),(R Z6940 u80 80),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z2945 121)⟩,⟨⟨Z281,(R Z5025 u120 120),Z281,Z281⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨(R Z2264 u48 48),Z7217,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3327⟩,⟨⟨(R u4 Z554 4),(R Z5469 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6373,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z7555,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3589⟩,⟨⟨Z743,(R Z5793 u124 124),Z743,Z743⟩,⟨(R u53 Z1879 53),(R Z6638 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2731 53),Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4674,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1279 121),Z6069,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z7003,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z389 1),(R Z5101 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1450,Z6241,Z1450,Z1450⟩,⟨(R Z2321 u61 61),Z7263,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨Z612,(R Z5538 u120 120),Z612,Z612⟩,⟨Z1744,Z6441,Z1744,Z1744⟩,⟨Z2599,(R Z7728 u110 110),Z2599,Z2599⟩,Z3645⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5859 u120 120),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1942,Z6715,Z1942,Z1942⟩,(R u62 (R u53 Z2755 53) 62),Z3837⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4726 u124 124),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1331,(R Z6109 u80 80),Z1331,Z1331⟩,⟨Z2178,(R Z7079 u80 80),Z2178,Z2178⟩,(R u64 Z3070 64)⟩,⟨⟨Z464,(R (R (R Z5187 u86 86) u120 120) u124 124),Z464,Z464⟩,⟨(R u62 Z1507 62),(R Z6294 u80 80),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2416,Z7386,Z2416,Z2416⟩,Z3446⟩,⟨⟨(R u78 Z683 78),Z5663,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1790,Z6538,Z1790,Z1790⟩,Z2658,Z3707⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z5934,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R Z1976 u110 110),(R Z6791 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2820 53),Z3882⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4962 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1367,Z6157,Z1367,Z1367⟩,⟨Z2219,Z7186,Z2219,Z2219⟩,(R Z3237 u61 61)⟩,⟨⟨Z523,(R Z5394 u124 124),Z523,Z523⟩,⟨(R u96 Z1583 96),(R Z6330 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u112 Z2437 112),(R (R Z7464 u80 80) u110 110),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3505⟩,⟨⟨Z711,Z5746,Z711,Z711⟩,⟨(R u4 Z1834 4),Z6594,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2681,Z3737⟩,⟨⟨(R u4 Z986 4),Z5989,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2012,Z6908,Z2012,Z2012⟩,(R u57 Z2928 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1181 87),Z6038,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2083,Z6948,Z2083,Z2083⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z304 u23 23),(R Z5033 u124 124),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1398,Z6210,Z1398,Z1398⟩,⟨(R u112 Z2273 112),Z7240,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨(R u4 Z561 4),(R Z5484 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1694 65),Z6394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7584 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3595⟩,⟨⟨Z749,Z5810,Z749,Z749⟩,⟨(R u117 Z1905 117),Z6654,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2737 117),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4696 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1299,Z6078,Z1299,Z1299⟩,⟨Z2147,(R Z7031 u110 110),Z2147,Z2147⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z398 1),(R Z5142 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u61 61),Z6254,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2346 u110 110),(R Z7283 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3390⟩,⟨⟨Z619,(R Z5555 u120 120),Z619,Z619⟩,⟨Z1755,Z6498,Z1755,Z1755⟩,⟨Z2605,(R Z7763 u110 110),Z2605,Z2605⟩,Z3674⟩,⟨⟨(R u65 Z843 65),(R Z5867 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z6734,Z1951,Z1951⟩,(R u53 Z2759 53),Z3854⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4910 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1338,Z6118,Z1338,Z1338⟩,⟨(R Z2185 u110 110),Z7093,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z478 78),(R Z5337 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z6306 u80 80),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2420,(R Z7438 u80 80),Z2420,Z2420⟩,Z3471⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5675,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1813,(R Z6553 u110 110),Z1813,Z1813⟩,Z2665,Z3718⟩,⟨⟨Z941,Z5958,Z941,Z941⟩,⟨Z1985,Z6872,Z1985,Z1985⟩,(R u117 Z2846 117),Z4066⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4976 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1375,Z6169,Z1375,Z1375⟩,⟨Z2225,(R Z7195 u80 80),Z2225,Z2225⟩,(R Z3258 u128 128)⟩,⟨⟨Z531,(R Z5405 u124 124),Z531,Z531⟩,⟨(R u96 (R u87 Z1587 87) 96),(R Z6338 u80 80),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2441,(R (R Z7475 u80 80) u110 110),Z2441,Z2441⟩,Z3531⟩,⟨⟨Z715,Z5755,Z715,Z715⟩,⟨(R u68 Z1848 68),Z6609,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2691,Z3749⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5997,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2025,Z6914,Z2025,Z2025⟩,(R u121 Z2932 121),Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4360 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1098 u24 24),Z6009,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2030,Z6926,Z2030,Z2030⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z219 65),Z5001,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1386,Z6178,Z1386,Z1386⟩,⟨Z2237,(R Z7200 u80 80),Z2237,Z2237⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z541,(R Z5414 u120 120),Z541,Z541⟩,⟨(R u87 Z1594 87),Z6358,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2453,Z7525,Z2453,Z2453⟩,Z3575⟩,⟨⟨Z720,(R Z5764 u120 120),Z720,Z720⟩,⟨(R u68 Z1859 68),Z6618,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1265 121),Z6049,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z5051 u120 120) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1421 96),Z6222,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2295,Z7248,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u68 Z580 68),(R Z5499 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1726,Z6418,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7692,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩,⟨⟨(R Z755 u80 80),(R Z5829 u124 124),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u117 Z1914 117),Z6681,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2744 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4711 u120 120) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1313,Z6090,Z1313,Z1313⟩,⟨Z2159,Z7048,Z2159,Z2159⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z428 65),(R Z5166 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1495,Z6270,Z1495,Z1495⟩,⟨(R u62 Z2365 62),(R Z7301 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3418⟩,⟨⟨(R u78 Z629 78),Z5576,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1764,Z6513,Z1764,Z1764⟩,⟨Z2623,(R Z7792 u110 110),Z2623,Z2623⟩,Z3684⟩,⟨⟨Z885,Z5890,Z885,Z885⟩,⟨Z1966,Z6750,Z1966,Z1966⟩,(R u117 Z2785 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4941,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1347,Z6133,Z1347,Z1347⟩,⟨Z2194,(R Z7173 u80 80),Z2194,Z2194⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z493,(R Z5370 u124 124),Z493,Z493⟩,⟨Z1566,(R Z6317 u80 80),Z1566,Z1566⟩,⟨(R u112 Z2430 112),(R Z7447 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3489⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5704 u120 120),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1818,Z6570,Z1818,Z1818⟩,Z2671,Z3726⟩,⟨⟨Z958,(R Z5969 u80 80),Z958,Z958⟩,⟨Z2002,Z6898,Z2002,Z2002⟩,(R u57 Z2916 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4410 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z6021,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2040,(R Z6936 u80 80),Z2040,Z2040⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z250 u14 14),Z5013,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1390,Z6193,Z1390,Z1390⟩,⟨Z2241,(R Z7211 u110 110),Z2241,Z2241⟩,Z3319⟩,⟨⟨Z546,(R Z5460 u120 120),Z546,Z546⟩,⟨(R u96 (R u88 Z1634 88) 96),Z6366,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z7529,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3585⟩,⟨⟨Z728,(R Z5785 u120 120),Z728,Z728⟩,⟨(R u68 Z1864 68),Z6633,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2725 53),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1274 121),Z6061,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z5085 u86 86) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,(R Z6234 u80 80),Z1447,Z1447⟩,⟨(R Z2318 u61 61),Z7258,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3376⟩,⟨⟨(R u68 Z592 68),(R Z5507 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1736,Z6430,Z1736,Z1736⟩,⟨Z2582,Z7716,Z2582,Z2582⟩,Z3641⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5854 u124 124),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1935,(R Z6694 u110 110),Z1935,Z1935⟩,(R u117 Z2751 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4719 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1325,Z6102,Z1325,Z1325⟩,⟨Z2171,(R Z7076 u80 80),Z2171,Z2171⟩,(R u121 Z3041 121)⟩,⟨⟨Z440,(R (R Z5180 u86 86) u124 124),Z440,Z440⟩,⟨Z1499,Z6285,Z1499,Z1499⟩,⟨Z2413,Z7363,Z2413,Z2413⟩,Z3425⟩,⟨⟨(R u78 Z634 78),(R Z5583 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1787,Z6533,Z1787,Z1787⟩,⟨Z2645,Z7821,Z2645,Z2645⟩,Z3691⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5914,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1973,(R Z6782 u80 80),Z1973,Z1973⟩,(R u53 Z2809 53),Z3878⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),Z4952,(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1358,Z6142,Z1358,Z1358⟩,⟨Z2210,Z7183,Z2210,Z2210⟩,(R u64 Z3218 64)⟩,⟨⟨Z515,Z5381,Z515,Z515⟩,⟨(R u96 Z1580 96),(R Z6325 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u112 Z2434 112),(R Z7459 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3500⟩,⟨⟨Z708,(R Z5722 u124 124),Z708,Z708⟩,⟨(R u4 Z1828 4),Z6581,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2678,Z3732⟩,⟨⟨(R u4 Z978 4),Z5977,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,Z6903,Z2009,Z2009⟩,(R u57 Z2922 57),(R (R Z4176 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4538 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1163 87) 88),Z6033,(R u88 (R u87 Z1163 87) 88),(R u88 (R u87 Z1163 87) 88)⟩,⟨(R u112 Z2061 112),(R (R Z6942 u80 80) u110 110),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2946⟩,⟨⟨Z290,(R Z5026 u124 124),Z290,Z290⟩,⟨Z1394,Z6205,Z1394,Z1394⟩,⟨(R Z2267 u48 48),Z7221,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3331⟩,⟨⟨(R u4 Z555 4),Z5472,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z6374,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z7562 u110 110),Z2507,Z2507⟩,Z3591⟩,⟨⟨Z744,Z5802,Z744,Z744⟩,⟨(R u53 Z1885 53),Z6642,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2732 53),Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4676,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1280 121),Z6070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z7005 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z392 1),(R Z5109 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u61 61),Z6242,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2342 u110 110),Z7267,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3385⟩,⟨⟨Z614,(R Z5539 u124 124),Z614,Z614⟩,⟨Z1746,Z6442,Z1746,Z1746⟩,⟨Z2600,(R Z7737 u110 110),Z2600,Z2600⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R Z5861 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z6716 u80 80),Z1945,Z1945⟩,(R u53 Z2756 53),Z3839⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4727 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1335,(R Z6110 u80 80),Z1335,Z1335⟩,⟨Z2182,(R Z7080 u80 80),Z2182,Z2182⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z466 u14 14),(R (R Z5189 u86 86) u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u62 Z1509 62),(R Z6297 u80 80),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2417,(R Z7401 u80 80),Z2417,Z2417⟩,Z3467⟩,⟨⟨(R u78 Z684 78),(R Z5668 u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1791,Z6541,Z1791,Z1791⟩,Z2660,Z3710⟩,⟨⟨Z917,Z5953,Z917,Z917⟩,⟨Z1977,Z6804,Z1977,Z1977⟩,(R u117 Z2843 117),Z3883⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4963 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1370,Z6158,Z1370,Z1370⟩,⟨Z2220,(R Z7191 u80 80),Z2220,Z2220⟩,Z3254⟩,⟨⟨Z525,Z5396,Z525,Z525⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z6333 u80 80) u110 110),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2438,(R Z7468 u80 80),Z2438,Z2438⟩,Z3506⟩,⟨⟨Z712,(R (R Z5747 u120 120) u124 124),Z712,Z712⟩,⟨(R u4 Z1836 4),Z6601,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2683,Z3738⟩,⟨⟨(R u4 Z990 4),Z5990,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2014,Z6910,Z2014,Z2014⟩,(R (R u57 Z2929 57) u61 61),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4558,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),(R Z6041 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z6956,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨(R Z306 u23 23),Z5042,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R Z1415 u32 32),Z6213,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2275 112),Z7242,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R u4 Z563 4),(R Z5485 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),Z6405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7588,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3596⟩,⟨⟨Z751,(R (R Z5811 u120 120) u124 124),Z751,Z751⟩,⟨(R u117 Z1907 117),(R Z6657 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2738 117),Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4697 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1300,Z6081,Z1300,Z1300⟩,⟨Z2149,(R Z7032 u110 110),Z2149,Z2149⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),(R Z5147 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u61 61),Z6261,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2347,(R Z7287 u110 110),Z2347,Z2347⟩,Z3412⟩,⟨⟨(R Z621 u14 14),(R Z5556 u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1760,Z6501,Z1760,Z1760⟩,⟨Z2607,Z7779,Z2607,Z2607⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R (R Z5870 u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z6740,Z1954,Z1954⟩,(R u53 Z2760 53),Z3861⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4915 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1339,Z6125,Z1339,Z1339⟩,⟨Z2186,Z7126,Z2186,Z2186⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z479 78),Z5339,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u78 Z1532 78),(R Z6309 u80 80),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2421,(R Z7439 u80 80),Z2421,Z2421⟩,Z3472⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5676 u120 120),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1814,Z6557,Z1814,Z1814⟩,Z2666,Z3719⟩,⟨⟨(R Z942 u23 23),Z5961,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1986,Z6884,Z1986,Z1986⟩,(R u117 (R u87 Z2847 87) 117),Z4080⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4992,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1377,Z6170,Z1377,Z1377⟩,⟨Z2230,(R Z7196 u80 80),Z2230,Z2230⟩,(R Z3259 u128 128)⟩,⟨⟨Z532,Z5407,Z532,Z532⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z6341 u80 80),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2442,(R Z7477 u80 80),Z2442,Z2442⟩,Z3563⟩,⟨⟨Z716,Z5756,Z716,Z716⟩,⟨(R u68 Z1851 68),Z6610,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z3753⟩,⟨⟨(R u117 Z1067 117),Z5998,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,Z6915,Z2026,Z2026⟩,(R u121 Z2933 121),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1100 u24 24),Z6010,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2033,Z6929,Z2033,Z2033⟩,(R u121 Z2939 121)⟩,⟨⟨Z225,Z5006,Z225,Z225⟩,⟨Z1387,Z6181,Z1387,Z1387⟩,⟨Z2238,Z7204,Z2238,Z2238⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z543,(R Z5416 u124 124),Z543,Z543⟩,⟨(R u87 Z1596 87),Z6361,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 Z2485 112),Z7526,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3581⟩,⟨⟨Z722,(R Z5765 u124 124),Z722,Z722⟩,⟨(R u68 Z1860 68),Z6621,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2721 53),Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4608 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1268 121),Z6050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6989,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z339 4),(R Z5053 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1426 96),Z6225,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2299,Z7251,Z2299,Z2299⟩,Z3372⟩,⟨⟨(R u68 Z581 68),(R Z5500 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1729,Z6421,Z1729,Z1729⟩,⟨Z2560,Z7695,Z2560,Z2560⟩,Z3633⟩,⟨⟨Z757,(R (R Z5832 u120 120) u124 124),Z757,Z757⟩,⟨(R u117 Z1917 117),Z6682,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2745 117),Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4712 u120 120) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1316,Z6093,Z1316,Z1316⟩,⟨Z2161,Z7050,Z2161,Z2161⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5168 u86 86) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1496,Z6273,Z1496,Z1496⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R Z7303 u80 80) u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3420⟩,⟨⟨(R u78 Z631 78),(R Z5577 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1765,Z6514,Z1765,Z1765⟩,⟨Z2634,Z7797,Z2634,Z2634⟩,Z3686⟩,⟨⟨Z888,(R Z5894 u80 80),Z888,Z888⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,(R (R (R Z2805 u86 86) u120 120) u126 126),Z3875⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4948 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1348,Z6137,Z1348,Z1348⟩,⟨Z2196,Z7179,Z2196,Z2196⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z500,Z5372,Z500,Z500⟩,⟨Z1569,(R Z6318 u80 80),Z1569,Z1569⟩,⟨(R u112 Z2431 112),(R Z7450 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3491⟩,⟨⟨Z705,(R Z5706 u124 124),Z705,Z705⟩,⟨(R u4 Z1822 4),Z6573,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2672,Z3727⟩,⟨⟨(R u87 Z961 87),(R Z5970 u80 80),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2003,Z6899,Z2003,Z2003⟩,(R u57 Z2917 57),(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4412 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1160 87) 88),Z6022,(R u88 (R u87 Z1160 87) 88),(R u88 (R u87 Z1160 87) 88)⟩,⟨(R Z2052 u48 48),(R Z6937 u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z263 78),(R Z5017 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1391,Z6194,Z1391,Z1391⟩,⟨Z2242,Z7212,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R u4 Z548 4),(R Z5461 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6369,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R Z7535 u110 110),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3586⟩,⟨⟨Z731,(R Z5787 u124 124),Z731,Z731⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,(R u53 Z2728 53),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4636 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1276 121),Z6062,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6999,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999⟩,⟨⟨(R u4 Z352 4),(R Z5087 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1448,Z6237,Z1448,Z1448⟩,⟨(R Z2319 u61 61),Z7259,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3380⟩,⟨⟨(R Z595 u80 80),Z5531,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1738,(R Z6434 u110 110),Z1738,Z1738⟩,⟨Z2585,Z7721,Z2585,Z2585⟩,Z3642⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z5856,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1937,Z6701,Z1937,Z1937⟩,(R u117 Z2752 117),Z3833⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4720 u120 120),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1328,Z6105,Z1328,Z1328⟩,⟨Z2176,(R Z7077 u80 80),Z2176,Z2176⟩,Z3061⟩,⟨⟨(R Z461 u14 14),(R Z5182 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1500,Z6286,Z1500,Z1500⟩,⟨Z2414,(R Z7366 u110 110),Z2414,Z2414⟩,Z3427⟩,⟨⟨(R u78 Z635 78),(R Z5585 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1788,Z6534,Z1788,Z1788⟩,⟨Z2648,(R Z7844 u110 110),Z2648,Z2648⟩,Z3692⟩,⟨⟨(R Z914 u84 84),Z5918,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1974 u110 110),(R Z6787 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2817 53),Z3879⟩⟩,⟨⟨⟨Z175,Z4960,Z175,Z175⟩,⟨Z1364,Z6146,Z1364,Z1364⟩,⟨Z2212,(R Z7184 u110 110),Z2212,Z2212⟩,(R u64 Z3220 64)⟩,⟨⟨Z517,Z5382,Z517,Z517⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z6326 u80 80),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u112 Z2435 112),(R Z7461 u80 80),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3501⟩,⟨⟨Z709,(R Z5729 u124 124),Z709,Z709⟩,⟨(R u4 Z1831 4),Z6582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2679,Z3733⟩,⟨⟨(R u4 Z980 4),Z5978,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,Z6906,Z2010,Z2010⟩,(R u57 Z2926 57),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1164 87) 88),Z6034,(R u88 (R u87 Z1164 87) 88),(R u88 (R u87 Z1164 87) 88)⟩,⟨(R u112 Z2067 112),(R Z6943 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u62 (R u57 Z2947 57) 62)⟩,⟨⟨(R Z302 u23 23),Z5030,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1396,Z6206,Z1396,Z1396⟩,⟨(R Z2268 u48 48),Z7238,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3337⟩,⟨⟨(R u4 Z557 4),(R Z5477 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),Z6390,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7578,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨Z746,(R Z5804 u124 124),Z746,Z746⟩,⟨(R u117 Z1900 117),Z6645,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2735 53),Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1282,Z6073,Z1282,Z1282⟩,⟨Z2131,Z7006,Z2131,Z2131⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z395 1),(R Z5114 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1470 u61 61),Z6249,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2344 u110 110),Z7275,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3386⟩,⟨⟨Z615,(R Z5547 u120 120),Z615,Z615⟩,⟨Z1750,Z6493,Z1750,Z1750⟩,⟨Z2601,Z7738,Z2601,Z2601⟩,Z3649⟩,⟨⟨(R u1 Z817 1),(R (R Z5863 u120 120) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,Z6725,Z1948,Z1948⟩,(R u53 Z2757 53),Z3840⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4728 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1336,Z6113,Z1336,Z1336⟩,⟨(R Z2183 u110 110),Z7084,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3072⟩,⟨⟨(R u78 Z473 78),(R (R Z5191 u86 86) u124 124),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u62 Z1518 62),(R Z6298 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2418,(R Z7408 u80 80),Z2418,Z2418⟩,Z3469⟩,⟨⟨(R u78 Z686 78),(R Z5669 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1802,Z6545,Z1802,Z1802⟩,Z2661,Z3712⟩,⟨⟨(R Z938 u23 23),Z5954,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1982,Z6837,Z1982,Z1982⟩,(R u117 Z2844 117),Z3885⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4968,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1372,Z6161,Z1372,Z1372⟩,⟨Z2222,(R Z7192 u80 80),Z2222,Z2222⟩,Z3256⟩,⟨⟨Z526,Z5403,Z526,Z526⟩,⟨(R u96 Z1585 96),(R (R Z6334 u80 80) u110 110),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2439,(R (R Z7470 u80 80) u110 110),Z2439,Z2439⟩,Z3527⟩,⟨⟨Z713,(R Z5749 u120 120),Z713,Z713⟩,⟨(R u4 Z1837 4),Z6602,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2684,Z3739⟩,⟨⟨Z1023,Z5993,Z1023,Z1023⟩,⟨Z2021,Z6911,Z2021,Z2021⟩,(R u121 Z2930 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z6042 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6957,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2952 57) 62)⟩,⟨⟨(R u87 Z321 87),(R Z5044 u124 124),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1418,Z6214,Z1418,Z1418⟩,⟨(R u112 Z2279 112),(R Z7244 u110 110),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3353⟩,⟨⟨(R u4 Z564 4),Z5494,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),Z6409,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7598,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3606⟩,⟨⟨(R Z752 u80 80),(R Z5813 u120 120),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u117 Z1909 117),(R Z6658 u110 110),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2740 117),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4706,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1302,Z6082,Z1302,Z1302⟩,⟨Z2151,(R Z7038 u80 80),Z2151,Z2151⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z418 65),(R Z5156 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,Z6262,Z1476,Z1476⟩,⟨Z2353,(R Z7288 u110 110),Z2353,Z2353⟩,Z3413⟩,⟨⟨(R u78 Z626 78),(R Z5562 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1761,Z6502,Z1761,Z1761⟩,⟨Z2608,Z7780,Z2608,Z2608⟩,Z3677⟩,⟨⟨(R u65 Z849 65),Z5874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,(R u62 (R u53 Z2761 53) 62),Z3866⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4917 u86 86) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1340,Z6126,Z1340,Z1340⟩,⟨(R Z2187 u110 110),Z7143,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u64 (R u62 Z3170 62) 64)⟩,⟨⟨Z482,Z5362,Z482,Z482⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z6310 u80 80),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2426 u48 48),(R (R Z7440 u80 80) u110 110),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3473⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5677 u124 124),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1815,Z6561,Z1815,Z1815⟩,Z2667,Z3721⟩,⟨⟨(R Z943 u23 23),Z5962,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1995,(R Z6886 u80 80),Z1995,Z1995⟩,(R u117 (R u87 Z2848 87) 117),Z4082⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4993,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1379,(R Z6173 u80 80),Z1379,Z1379⟩,⟨Z2233,(R Z7197 u80 80),Z2233,Z2233⟩,(R Z3260 u128 128)⟩,⟨⟨Z535,(R Z5409 u124 124),Z535,Z535⟩,⟨(R u96 Z1589 96),(R Z6342 u80 80),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2444,(R (R Z7483 u80 80) u110 110),Z2444,Z2444⟩,Z3566⟩,⟨⟨Z717,(R Z5757 u120 120),Z717,Z717⟩,⟨(R u68 Z1853 68),(R Z6613 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z2715 u84 84) u120 120),Z3756⟩,⟨⟨(R u117 Z1069 117),Z6001,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2027,(R Z6917 u80 80),Z2027,Z2027⟩,(R u121 Z2934 121),(R Z4354 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22507 ok22507)
