import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s28759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 9371783745845017919518) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1135030259721961562) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 6493974567954688507918) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812062219) (lf 139647037456412) (lf 1812062219) (lf 1812062219)) (node (lf 1044931881915957412) (lf 8855274919476792344620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893214353) (lf 1022399588314824718) (lf 13893214353) (lf 13893214353)) (node (lf 7449731119) (lf 8117288053041151606810) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 1135032459483644004) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 9150593962542034059310) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900407449987383320) (lf 1130524463487221792) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712122600) (lf 108864268189756) (lf 16712122600) (lf 16712122600))) (node (node (lf 86871821664394) (lf 1117005965339246620) (lf 86871821664394) (lf 86871821664394)) (node (lf 16980091067) (lf 9298185946023162839116) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800609) (lf 5460875833932270125068) (lf 53332555800609) (lf 53332555800609)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 9298086841542593069086) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 8855464099248444571744) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8560181040999756775438) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 1144001175226662919) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 9298122878036193493036) (lf 1417261) (lf 1417261)) (node (lf 1080987069697327248) (lf 1022401787740766228) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194289) (lf 10737877024) (lf 16175194289) (lf 16175194289))) (node (node (lf 1253525) (lf 1080950779503951900) (lf 1253525) (lf 1253525)) (node (lf 16174686377) (lf 927843783860142138) (lf 16174686377) (lf 16174686377)) (node (lf 9150593986187843141784) (lf 1022420480646676518) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104127525053) (lf 120960775323736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477269) (lf 138546787336220) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 9298122896727891165262) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8117243009348296425484) (lf 1876069) (lf 1876069)) (lf 3260711))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1144001175227154462) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 9298240002412830916708) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 8117288049742616723476) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 1116994970222804999) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 9298239971626505338924) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832836757) (lf 1022435872735952918) (lf 14832836757) (lf 14832836757)) (node (lf 2023651) (lf 11006312484) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 963865983540641820) (lf 1677910037) (lf 1677910037)) (node (lf 135252682260630) (lf 8412724206189379584058) (lf 135252682260630) (lf 135252682260630)) (node (lf 12839366271999406604316) (lf 16845766704) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3416479)) (node (node (lf 2214846491) (lf 1144040757645852700) (lf 2214846491) (lf 2214846491)) (node (lf 12819341473) (lf 9298239990318203011150) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563847118798918) (lf 96766418878476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 9150666011339979096094) (lf 2751782949) (lf 2751782949)) (node (lf 13758931085) (lf 1022399588180606988) (lf 13758931085) (lf 13758931085)) (node (lf 16980484325) (lf 84672461881366) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 1035945571099918422) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 7896134300734210031662) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 1130524463084568602) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 118759067680816) (lf 17114800375) (lf 17114800375))) (node (node (lf 972865490711134356) (lf 1116994970222805020) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399583387) (lf 9371873843126332932172) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107619407) (lf 1022425980218163268) (lf 6107619407) (lf 6107619407)) (lf 3260687)) (node (node (lf 4228112399) (lf 7600842271570151194654) (lf 4228112399) (lf 4228112399)) (node (lf 11953832472922519257092) (lf 9371954913417183887446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642343) (lf 5682263785514463297550) (lf 66528037642343) (lf 66528037642343)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 10625473221738958618640) (lf 8265060166213724373022) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 1144039658134208602) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 7305649321597894688782) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 918821194462494750) (lf 10403029131) (lf 10403029131)) (node (lf 3959808043) (lf 8265060173910305767468) (lf 3959808043) (lf 3959808043)) (node (lf 15101190289) (lf 1130491476929937422) (lf 15101190289) (lf 15101190289)) (node (lf 16175194287) (lf 96767358402586) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570224147) (lf 1144052852743716988) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795094032) (lf 9150611976940543574062) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384921) (lf 1022408385884373028) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 120958896275516) (lf 1024123) (lf 1024123))) (node (node (lf 837756402512576650) (lf 1008923970718318620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980091053) (lf 9150666036628746534988) (lf 16980091053) (lf 16980091053)) (node (lf 15101304993) (lf 6936615359831718608908) (lf 15101304993) (lf 15101304993)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8412679154799943008286) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 8855473106447699329120) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 127552879132686) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 94566926204972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 1080958476085837868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 124804502323220) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 8117423164328507850784) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777027746147745798) (lf 918828887084204060) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12617810068) (lf 8486466146488078221370) (lf 12617810068) (lf 12617810068)) (node (lf 104576584816600607743361050) (lf 1022435873809694758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1139548160517701820)) (node (node (lf 51131384602653) (lf 1080987063388209180) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819226783) (lf 1035941170838716494) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 6493947545257412608012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 9150593953745941037086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 9298240003512342544486) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 96766955749396) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 112159246467148) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486540) (lf 9372080991117006307372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120960776290452) (lf 16845553686) (lf 120960776290452) (lf 120960776290452)) (node (lf 1859795) (lf 127554355527716) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 1035923578652311580) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058262794264) (lf 9150611983537613340730) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980353229) (lf 127558583386168) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 34636831121423) (lf 1135043453861691420) (lf 34636831121423) (lf 34636831121423)) (node (lf 12752224432) (lf 1008923970718351446) (lf 12752224432) (lf 12752224432)) (node (lf 131407277777095) (lf 8117414146134136815628) (lf 131407277777095) (lf 131407277777095)) (lf 3522875))) (node (node (node (lf 1253509) (lf 136348368306183) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 9372062969021915398174) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1022408384273760268) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 87970996813846) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 1144031962157006934) (lf 3288604689) (lf 3288604689)) (node (lf 96218744414351) (lf 8486466139891008454702) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 882809985133166648) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 112156226453532) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9371909871923351961676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107553823) (lf 1022438074980466758) (lf 6107553823) (lf 6107553823)) (lf 3195157)) (node (node (lf 88521357582479) (lf 8855220868584682405918) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490495683) (lf 9298194958719975735382) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642281) (lf 5682272792713718054926) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 10625756950164884619280) (lf 9371864810638310735902) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486466154191170060422) (lf 1144040757645852762) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579047833768) (lf 9529917454) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 86867458637829) (lf 11476787339) (lf 11476787339)) (node (lf 12550774955) (lf 927836087278747692) (lf 12550774955) (lf 12550774955)) (node (lf 16175079629) (lf 124804099670030) (lf 16175079629) (lf 16175079629)) (node (lf 17114718415) (lf 104463939911706) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 837756396002066460) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 9372026949020989390894) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043033) (lf 1022421580024102948) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072827) (lf 127556100358206) (lf 2072827) (lf 2072827))) (node (node (lf 51129505521691) (lf 1117010363385823260) (lf 51129505521691) (lf 51129505521691)) (node (lf 69823216705583) (lf 9372062994310682837068) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 5903624713299868942348) (lf 827491) (lf 827491)) (lf 3277089))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (node (lf 10773096719422698307588) (lf 9298122870339612098590) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 9150666047623862812768) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 5903651739295679725588) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 837765197262700590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 15234924564) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 118757993938976) (lf 958515) (lf 958515))) (node (node (lf 118208171548823) (lf 1008900880973791260) (lf 118208171548823) (lf 118208171548823)) (node (lf 12617810068) (lf 9371909862027747311674) (lf 12617810068) (lf 12617810068)) (node (lf 53332555816989) (lf 124806381371440) (lf 53332555816989) (lf 53332555816989)) (lf 14093884496544902529086)) (node (node (lf 51131384569869) (lf 1035953265466703900) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 1144027563506221134) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 84671790792716) (lf 128108474179749) (lf 128108474179749)) (lf 3309873))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 11745435815) (lf 8855464062964560855070) (lf 11745435815) (lf 11745435815)) (node (lf 51132458639373) (lf 9372081023002843512934) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 107762072190996) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198828687) (lf 1135019265344110668) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 8264979110216524578862) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 1022408385213284378) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 104464745218086) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 1144009971319816220) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115739) (lf 9298239979323086733370) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523620443) (lf 1130524465366270012) (lf 8523620443) (lf 8523620443)) (lf 3326217)) (node (node (lf 34636696870935) (lf 774706003366477854) (lf 34636696870935) (lf 34636696870935)) (node (lf 12617908384) (lf 1117010363385856086) (lf 12617908384) (lf 12617908384)) (node (lf 9076870068535266394310) (lf 107761535320076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 1646737) (lf 123154362794012) (lf 1646737) (lf 1646737)) (node (lf 7046832169) (lf 7895990184446622285868) (lf 7046832169) (lf 7046832169)) (node (lf 13893197967) (lf 1022425976460066828) (lf 13893197967) (lf 13893197967)) (node (lf 8523751535) (lf 8117423158830949711894) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187983) (lf 139647037456474) (lf 1187983) (lf 1187983)) (node (lf 131404458745999) (lf 9371909855430677545006) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068054) (lf 1022420480244023328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023655) (lf 14496235576) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064438813) (lf 1135019264605634636) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523538463) (lf 1044959922616074328) (lf 8523538463) (lf 8523538463)) (lf 3326229)) (node (node (lf 105014032031895) (lf 7896044219945569435678) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 9372026971011221946454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 82472901722126) (lf 128108608659657) (lf 128108608659657)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 8412643126002923978782) (lf 15100813471) (lf 15100813471)) (node (lf 4899528773) (lf 1135043453861691482) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 104463134605326) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 1116979578067157022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 16175079569) (lf 1044959917650018318) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 120956614574106) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182728842672787832836) (lf 86867458637852) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686313) (lf 918836584605384762) (lf 11879686313) (lf 11879686313)) (node (lf 16711885001) (lf 15235055652) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 127556503011396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025421) (lf 125351037190172) (lf 33537051025421) (lf 33537051025421)) (node (lf 1432213954964602910) (lf 8412679181188222074958) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1876195) (lf 8117234002149041668108) (lf 1876195) (lf 1876195)) (lf 3326245))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 15369281699) (lf 1035914782559649822) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 84672327663636) (lf 1859787) (lf 1859787))) (node (node (lf 918828891648401540) (lf 1135002772669693998) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836819) (lf 1022407285433204758) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 8560036937906308562980) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 1135001672419213340) (lf 14429642899) (lf 14429642899)) (node (lf 12752044182) (lf 1080966172667232314) (lf 12752044182) (lf 12752044182)) (node (lf 68725987057741) (lf 1044959919931719728) (lf 68725987057741) (lf 68725987057741)) (lf 140204511707326)) (node (node (lf 1302559) (lf 1144039658134208540) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9371954909019137376334) (lf 12819226783) (lf 12819226783)) (node (lf 1044961022799544484) (lf 8117288045344570212364) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277113))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 15503515811) (lf 8855473070163815612446) (lf 15503515811) (lf 15503515811)) (node (lf 14832738507) (lf 9372081032898448162936) (lf 14832738507) (lf 14832738507)) (node (lf 16175177957) (lf 127553281785876) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581174406) (lf 1144027564110495822) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 9371783754641110941742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 1130507970409906202) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 103365904662576) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 102260621656092) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 9372080998813587701818) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510272543) (lf 1130522266477199422) (lf 6510272543) (lf 6510272543)) (lf 3260685)) (node (node (lf 4228112411) (lf 9150359766565317345310) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 8486511197877514797142) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 7379454317793767374980) (lf 131948911755271) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 9150368781461153497132) (lf 15637749927) (lf 15637749927)) (node (lf 1071970524325265550) (lf 1044959917515800588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 120956346138646) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 1144037459715145824) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 1080959575597465646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8560145037491505184828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897410068490) (lf 113255738097692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548475) (lf 9371954907919625748556) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 15235514460) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 855771900802187414) (lf 8486340030305348829214) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217785703672605851654) (lf 1026943867054456922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 7010456380421731205134) (lf 136904835915945) (lf 136904835915945)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 7600977379558972555294) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023060679) (lf 1144037459110920282) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 7010483402019495477262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885902347) (lf 774706006386376734) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 1022401787338113038) (lf 15101190345) (lf 15101190345)) (node (lf 16175194343) (lf 87971265249306) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 1135033558995271782) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688721) (lf 9298167915131978907694) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272279) (lf 1044959918857977888) (lf 15101272279) (lf 15101272279)) (node (lf 16712122584) (lf 8117540273311982485564) (lf 16712122584) (lf 16712122584))) (node (node (lf 102265185853586) (lf 1135020364117164060) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021037) (lf 8855473095452583051340) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401323098144) (lf 5682236762817187397644) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 9371873817837565493278) (lf 2886000675) (lf 2886000675)) (node (lf 7047159881) (lf 9150612004428334268512) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 108861181181966) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 1144001175831429150) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069697294480) (lf 1022405086275698708) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177961) (lf 8117414157129253093408) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 1116979577059786780) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 9371873833230728282170) (lf 16174686353) (lf 16174686353)) (node (lf 6241869851) (lf 1022421580158320678) (lf 6241869851) (lf 6241869851)) (node (lf 139105000063196) (lf 127557845188696) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 51129505521685) (lf 139646433181724) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564847) (lf 9371909873022863589454) (lf 1564847) (lf 1564847)) (node (lf 57731139018789) (lf 82472767504396) (lf 57731139018789) (lf 57731139018789)) (lf 3309863))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 8412724190796216795166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980291) (lf 9372026978707803340900) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 87970862596116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723237347941498886) (lf 1135009369739460666) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884109) (lf 9372026947921477763116) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564237461) (lf 1022438071759241238) (lf 14564237461) (lf 14564237461)) (node (lf 2023635) (lf 103365099356196) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 95663551791132) (lf 2214797335) (lf 2214797335)) (node (lf 171527639466008) (lf 9150593969139103825978) (lf 171527639466008) (lf 171527639466008)) (node (lf 15101305037) (lf 124807320944696) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 18144022421519) (lf 1117024657037197340) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819243169) (lf 9372026966613175435342) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798886) (lf 9395699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 3288670247) (lf 9298239963929923944478) (lf 3288670247) (lf 3288670247)) (node (lf 15906611405) (lf 1022401787203895308) (lf 15906611405) (lf 15906611405)) (node (lf 15906676941) (lf 720658407509721110) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 1080981567373705302) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221927) (lf 927837186790375470) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415303) (lf 1044959918455324698) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 120958090969136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 963882476483821644) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523571287) (lf 15235317828) (lf 8523571287) (lf 8523571287)) (lf 3293455)) (node (node (lf 88521357615255) (lf 7895990176750040891422) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 9150611998930776129622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 5903624714399380570126) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 8855355976573503766558) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023109831) (lf 1080990361923141722) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 91268994875406) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 927828393717252126) (lf 11476770955) (lf 11476770955)) (node (lf 3959775267) (lf 8855355984270085161004) (lf 3959775267) (lf 3959775267)) (node (lf 16174932113) (lf 1022407284896333838) (lf 16174932113) (lf 16174932113)) (node (lf 17114718439) (lf 10335223834) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1144052852877934716) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 9298194936729743179822) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509769) (lf 1022413883442593828) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 127555966140476) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 1026938369496236060) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980091053) (lf 9298239989218691383372) (lf 16980091053) (lf 16980091053)) (node (lf 15101272225) (lf 8117206980551277395980) (lf 15101272225) (lf 15101272225)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8486466131094915432478) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9150621011627589025888) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 5903633724897170210836) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 1008900883457245228) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421184014633310388236) (lf 1116987273641672748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586627) (lf 1022421578950361108) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 104464342564896) (lf 974965) (lf 974965))) (node (node (lf 10256777031044749778950) (lf 927836086473162780) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1540260) (lf 8855401027962940342330) (lf 1540260) (lf 1540260)) (node (lf 1810525) (lf 1022438072832983078) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 33537050976269) (lf 1117015860944044060) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 1080977167783510094) (lf 17114325167) (lf 17114325167)) (node (lf 107598678058756990325784612) (lf 6936669403027247153164) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522861))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 10847144904496058220550) (lf 9298167906335885885470) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 927853687049044106) (lf 9372026979807314968678) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194605) (lf 8117414150532183326740) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 1026932874287022156) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 7600896323561772761134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118761350267028) (lf 1022405086678351898) (lf 118761350267028) (lf 118761350267028)) (node (lf 137455464104146) (lf 96768163708966) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 3825410069) (lf 1080959575597105180) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 1859640) (lf 138553499295948) (lf 138553499295948)) (lf 3227913)) (node (node (lf 2214846479) (lf 1144050653250650140) (lf 2214846479) (lf 2214846479)) (node (lf 12752224416) (lf 1026938369496268886) (lf 12752224416) (lf 12752224416)) (node (lf 131407277777063) (lf 8560136003903971360780) (lf 131407277777063) (lf 131407277777063)) (lf 3211583))) (node (node (node (lf 1384581) (lf 86870478536732) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 9372080983420424912926) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1022413881831981068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 96767089967126) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 123154362794074) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 8855401021365870575662) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804116066455) (lf 1022408385615937568) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 1044939574134423608) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 1008918473160097820) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486385306) (lf 1008918473160212556) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8523571231) (lf 1044959921408114758) (lf 8523571231) (lf 8523571231)) (lf 3227925)) (node (node (lf 105014166282391) (lf 9297942726354516951070) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 9371981935014948159574) (lf 13758931139) (lf 13758931139)) (node (lf 108807751488355205353373736) (lf 5903633721598635327502) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 10625756950164750401552) (lf 7896134291938117009438) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489772093574) (lf 1117024657037197402) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052578913616040) (lf 8117414147233648443406) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 86867458637831) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 9150512896649229615148) (lf 11611234443) (lf 11611234443)) (node (lf 15101173905) (lf 1022425976594284558) (lf 15101173905) (lf 15101173905)) (node (lf 17114718383) (lf 8117459189826991996954) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 918821190502694940) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 9298276001523035996206) (lf 11879702697) (lf 11879702697)) (node (lf 15101272265) (lf 1022425978070679588) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 108864805060676) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 1135024762163740700) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 9372081008709192351820) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 6936642381429482881036) (lf 843875) (lf 843875)) (lf 3178789))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 9371909846634584522782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777865) (lf 9372026976508780085344) (lf 1777865) (lf 1777865)) (node (lf 2056431) (lf 6936669407425293664276) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 963865986829303854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 16845537300) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 8560280130087163756576) (lf 974947) (lf 974947))) (node (node (lf 14429659287) (lf 1035922479140667420) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 1008908577555562554) (lf 12819161239) (lf 12819161239)) (node (lf 68725718605901) (lf 1022425978875985968) (lf 68725718605901) (lf 68725718605901)) (lf 140204511772910)) (node (node (lf 85837127663781805736280084) (lf 1080989262411497500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 8855446074954330406990) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040516) (lf 6493974566855176880140) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178809))) (node (node (node (lf 335879) (lf 3416479) (lf 335879) (lf 335879)) (node (lf 15503532199) (lf 9150611968144450551838) (lf 15503532199) (lf 15503532199)) (node (lf 12249124504285601153092) (lf 9298276037806919712880) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389501005) (lf 108861583835156) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 963883579015348302) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 8412553062806469427246) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 1022413882771505178) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 918836583665713180) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 9372026955618059157562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305311) (lf 15235252284) (lf 6510305311) (lf 6510305311)) (lf 3178765)) (node (node (lf 2080595991) (lf 8264916051025648255006) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1135024762163773526) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 8117459182130410602508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178821))) (node (node (node (lf 1384601) (lf 125351036682245) (lf 1384601) (lf 1384601)) (node (lf 7046897705) (lf 783720899202629676) (lf 7046897705) (lf 7046897705)) (node (lf 16040714439) (lf 1022435872064864268) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 104463671476246) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 1117015861816655968) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 1008901980485795886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 1130506871300915232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 14764703800) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 1135019264605519900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860077) (lf 1144026463994593356) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523472927) (lf 15235481688) (lf 8523472927) (lf 8523472927)) (lf 3162391)) (node (node (lf 105014032031887) (lf 837756398149779486) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9298276023513268551766) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 5903651735997144842254) (lf 136905372803303) (lf 136905372803303)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 8486430102297896402974) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 1144050653250650202) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7305793436785970806798) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 1134993976576671774) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 8412679162496524402732) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069697327304) (lf 15234875406) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 13577312605488510992432) (lf 127553684439066) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1243006692703223812) (lf 1008893184392282140) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879686289) (lf 8265060181606887161914) (lf 11879686289) (lf 11879686289)) (node (lf 16711884953) (lf 16845668388) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675216444) (lf 118760544075846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51129237069837) (lf 126450683035676) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564859) (lf 8486466157483194499150) (lf 1564859) (lf 1564859)) (node (lf 1892579) (lf 81373255860236) (lf 1892579) (lf 1892579)) (lf 3162407))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (node (lf 11611218085) (lf 1080950779504443422) (lf 11611218085) (lf 11611218085)) (node (lf 5302231115) (lf 9298194966416557129828) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 720657307998093332) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 8855473077860397006892) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352149) (lf 1022408384944848918) (lf 14564352149) (lf 14564352149)) (node (lf 679987) (lf 91270471270436) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 1144008871808172060) (lf 14429708439) (lf 14429708439)) (node (lf 16510337190) (lf 1116994970223067194) (lf 16510337190) (lf 16510337190)) (node (lf 53332555702301) (lf 11811971120) (lf 53332555702301) (lf 53332555702301)) (lf 1148555360443678910)) (node (node (lf 18144022454295) (lf 1080990361923141660) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325151) (lf 9371972923417646891086) (lf 17114325151) (lf 17114325151)) (node (lf 1062975421309026468) (lf 8560009903114404757516) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309881))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 15503581351) (lf 9150620975343705309214) (lf 15503581351) (lf 15503581351)) (node (lf 13758980237) (lf 127558583541864) (lf 13758980237) (lf 13758980237)) (node (lf 16980517101) (lf 5903651740395191353366) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842271574514024582) (lf 117656804606038) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510375) (lf 918829987535618094) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151175) (lf 1022425977399590938) (lf 5839151175) (lf 5839151175)) (node (lf 8523800679) (lf 104465416306736) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1008908577555300380) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 7896134317226884448332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620431) (lf 1022438074443595838) (lf 8523620431) (lf 8523620431)) (lf 3162383)) (node (node (lf 34636696838159) (lf 9297933719155262193694) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 8560280119092047478796) (lf 62129454243941) (lf 62129454243941)) (lf 3293509))) (node (node (node (lf 1138699) (lf 136347495137287) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 9371729710346070769708) (lf 11879653541) (lf 11879653541)) (node (lf 13893214409) (lf 15234859020) (lf 13893214409) (lf 13893214409)) (node (lf 7449927727) (lf 127553416003606) (lf 7449927727) (lf 7449927727))) (node (node (lf 1319057) (lf 1035953267547095140) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715618958) (lf 1116988373153300526) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792317210438467608) (lf 1022425977802244128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466033208) (lf 104466221613116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776339) (lf 1008919572671741980) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 8486529206778466173004) (lf 12685107373) (lf 12685107373)) (node (lf 6510321753) (lf 16846127196) (lf 6510321753) (lf 6510321753)) (lf 3293463)) (node (node (lf 855771900802187406) (lf 8855274911780210950174) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821732469624815622) (lf 1035951066443415642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 8117261024846317568014) (lf 136905372803301) (lf 136905372803301)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3178845) (lf 90119) (lf 90119)) (node (lf 53328528777241) (lf 7896125284738862252062) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393151171) (lf 1035953265466703962) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803273) (lf 8117288046444081840142) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5033385995) (lf 783713205641134110) (lf 5033385995) (lf 5033385995)) (node (lf 3154485291) (lf 9297996777246626889772) (lf 3154485291) (lf 3154485291)) (node (lf 16174932169) (lf 1130488178395004942) (lf 16174932169) (lf 16174932169)) (node (lf 17114734831) (lf 8560036932408750424090) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 1135043454599921784) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 9371954891426951331886) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384969) (lf 15235022880) (lf 14564384969) (lf 14564384969)) (node (lf 136905708339416) (lf 118759872987196) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 102265185853578) (lf 1144027563506122780) (lf 102265185853578) (lf 102265185853578)) (node (lf 1548461) (lf 9150621000632472748108) (lf 1548461) (lf 1548461)) (node (lf 15101305049) (lf 5903597691702104670220) (lf 15101305049) (lf 15101305049)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 963857187716382750) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 9298185957018279116896) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 118756785979406) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 837764097751072812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 1008900880974168108) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069563076752) (lf 1022408384810631188) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175177905) (lf 8560136014899087638560) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256524826167014998022) (lf 1134993975837704220) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855234388183685070992) (lf 963872580879171642) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398212635) (lf 1022424878693253158) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105000063164) (lf 127558113624156) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 33537319477261) (lf 1026943867054456860) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564831) (lf 1008919572671840334) (lf 1564831) (lf 1564831)) (node (lf 64328208785445) (lf 5903651734897633214476) (lf 64328208785445) (lf 64328208785445)) (lf 3375405))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8486511167091189219358) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 9298276031209849946212) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 90169885884436) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590043142) (lf 1144016568994218042) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 9298276000423524368428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832672917) (lf 1044959918186889238) (lf 14832672917) (lf 14832672917)) (node (lf 2056419) (lf 118758262374436) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 1008901980485435420) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262794264) (lf 9298167921729048674362) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980386013) (lf 138001460478008) (lf 16980386013) (lf 16980386013)) (lf 3383707)) (node (node (lf 34636831121431) (lf 1135039055815114780) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685025441) (lf 9372062995410194464846) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563297027211302) (lf 7305757406889440149516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 3825541159) (lf 9372026940224896368670) (lf 3825541159) (lf 3825541159)) (node (lf 14832738445) (lf 1022405085738827788) (lf 14832738445) (lf 14832738445)) (node (lf 15906676909) (lf 7010483406417541988374) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 963865983809404974) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 15234973722) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 127555160834096) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 1144016568389681180) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261226) (lf 8265105227498765598796) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6107619359) (lf 16845930564) (lf 6107619359) (lf 6107619359)) (lf 3326223)) (node (node (lf 88521357615247) (lf 783713202621235230) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940559313576148996) (lf 9371972927815693402198) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 8117234003248553295886) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 10625756950164884652056) (lf 9150503881753393463326) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7896134315035445444742) (lf 1117019159478976602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 96766553096206) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 963857187447488519) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 9150503889449974857772) (lf 11745468587) (lf 11745468587)) (node (lf 15101173961) (lf 1022408384407977998) (lf 15101173961) (lf 15101173961)) (node (lf 16040911055) (lf 8117414153830718210074) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 774706000279355420) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 9371981913024715604014) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930391) (lf 124805576065060) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 118760007204926) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 1035945568885194780) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 123709823844512) (lf 78074720927756) (lf 123709823844512) (lf 123709823844512)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1017906985415508131) (lf 8855401012569777553438) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1646789) (lf 9298194964217533874272) (lf 1646789) (lf 1646789)) (node (lf 1941707) (lf 675621311724306452) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 1135001673158066220) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 1135001672419590188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586579) (lf 1022438071625023508) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 107762877497376) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 963864884028997660) (lf 118207768879251) (lf 118207768879251)) (node (lf 1540244) (lf 9150548933142830039098) (lf 1540244) (lf 1540244)) (node (lf 53332555817037) (lf 1044959919260631078) (lf 53332555817037) (lf 53332555817037)) (lf 8523800639)) (node (node (lf 51129237020685) (lf 1135030259721961500) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 1117005965339344974) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 10847144907794660253702) (lf 9371954882630858309662) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679437) (lf 9298276032309361573990) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 103364025614356) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 1035940073541779532) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 7896044228741662457902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960373522580) (lf 1130491477735243802) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389599349) (lf 11140530214) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 1116988373152940060) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399027) (lf 9371981919621785370682) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510305367) (lf 2056248) (lf 6510305367) (lf 6510305367)) (lf 3260681)) (node (node (lf 4228128799) (lf 1144052852273938460) (lf 4228128799) (lf 4228128799)) (node (lf 104466222547104) (lf 1035945568885227606) (lf 104466222547104) (lf 104466222547104)) (node (lf 135805324288199) (lf 103363488743436) (lf 135805324288199) (lf 135805324288199)) (lf 3309887))) (node (node (node (lf 1253521) (lf 117656804573212) (lf 1253521) (lf 1253521)) (node (lf 7046766629) (lf 6862972516317008347180) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 1022420478901846028) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8117414151631694954518) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 136347495645191) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 9150548926545760272430) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270019068102) (lf 1022413883174158368) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089207) (lf 12751192120) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 1026932871938015260) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 1080976068271882316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523538511) (lf 15235334214) (lf 8523538511) (lf 8523538511)) (lf 3277077)) (node (node (lf 105014166282383) (lf 7527109338470707314718) (lf 105014166282383) (lf 105014166282383)) (node (lf 13758963909) (lf 9150666042126304673878) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404901) (lf 7010438366023221690382) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 927828390697353246) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489704943750) (lf 1135039055815114842) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 103363622961166) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 86870479028254) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 9371873825534146887724) (lf 11745452195) (lf 11745452195)) (node (lf 16174915729) (lf 1022435872199081998) (lf 16174915729) (lf 16174915729)) (node (lf 16040714415) (lf 8117540254620284813338) (lf 16040714415) (lf 16040714415))) (node (node (lf 945840594210685075) (lf 927828389891653660) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11879702673) (lf 9372062977818008420398) (lf 11879702673) (lf 11879702673)) (node (lf 16711950553) (lf 1022438072698765348) (lf 16711950553) (lf 16711950553)) (node (lf 2056379) (lf 118760409858116) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025429) (lf 1144031961552699420) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216607263) (lf 963883575995449422) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 7010429357724455305228) (lf 811075) (lf 811075)) (lf 3195173))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (node (lf 10773348921001831055364) (lf 1008893184392773662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1908937) (lf 9298276029010826690656) (lf 1908937) (lf 1908937)) (node (lf 1958091) (lf 7010456383720266088468) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 95666572050478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9298167914032467279916) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 120957017227296) (lf 974899) (lf 974899))) (node (node (lf 10671546515) (lf 1080958476085461020) (lf 10671546515) (lf 10671546515)) (node (lf 16577454231) (lf 1026922976333479994) (lf 16577454231) (lf 16577454231)) (node (lf 51133398229021) (lf 1022435874480783408) (lf 51133398229021) (lf 51133398229021)) (lf 1148555360443678910)) (node (node (lf 85837127663781805736280076) (lf 1117018059967332380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911243935) (lf 9150593980134220103758) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040484) (lf 6936696424625011425292) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211577))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 11745419427) (lf 9298185920734395400222) (lf 11745419427) (lf 11745419427)) (node (lf 12249124504285601153036) (lf 9372063014101892137072) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389500973) (lf 118757188632596) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600770206283894702214) (lf 113258758094926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 8855274920576303972398) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973401671) (lf 1130506870898262042) (lf 5973401671) (lf 5973401671)) (node (lf 8523817079) (lf 118758396592166) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 927843783054671900) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 9298276008120105762874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510272591) (lf 16845865020) (lf 6510272591) (lf 6510272591)) (lf 3195149)) (node (node (lf 34636696870927) (lf 8412490003615593103390) (lf 34636696870927) (lf 34636696870927)) (node (lf 13356277955) (lf 1144031961552732246) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 108861046964236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205))) (node (node (node (lf 1646745) (lf 125351036682247) (lf 1646745) (lf 1646745)) (node (lf 11342766245) (lf 8264925065921484406828) (lf 11342766245) (lf 11342766245)) (node (lf 13893165199) (lf 1022438071088152588) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 108861718052886) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1026916379263713326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270018969750) (lf 1022421579755667488) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2039929) (lf 15570108472) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251090) (lf 1144026463994478620) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 68723570860061) (lf 9150593979034708475980) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913153246644708950046) (lf 16846094424) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211543)) (node (node (lf 105014031999119) (lf 8264979101420431556638) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 9372062999808240975958) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 6051225688587089690638) (lf 132506789404873) (lf 132506789404873)) (lf 3293529)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 8855364983772758523934) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 1144052852273938522) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 107761669537806) (lf 909387) (lf 909387))) (node (node (lf 42333143932939) (lf 1144001175226662917) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550758539) (lf 8486466138791496826924) (lf 12550758539) (lf 12550758539)) (node (lf 1008919579920498832) (lf 16845488142) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1657386792662171696) (lf 7969786161343779700768) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1243008891927830532) (lf 1026907583170199580) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16174686381) (lf 9371864826031473524794) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 1022413883576811558) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050138345532) (lf 120959567364166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51131384569883) (lf 131948912263196) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325103) (lf 8855401038958056620110) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 5682272791614206427148) (lf 1859779) (lf 1859779)) (lf 3211559))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 1116979577060278302) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 9371981942711529554020) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 6936696429023057936404) (lf 2056395) (lf 2056395))) (node (node (lf 43433863667727) (lf 102263641817146) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 9150620983040286703660) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832787605) (lf 1022413882503069718) (lf 14832787605) (lf 14832787605)) (node (lf 111830139851395718072385586) (lf 96768029491236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 837765192095219740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16510337174) (lf 1135009369000984634) (lf 16510337174) (lf 16510337174)) (node (lf 68725987057693) (lf 15235153968) (lf 68725987057693) (lf 68725987057693)) (lf 3162371)) (node (node (lf 18144022454287) (lf 1117019159478976540) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551768223) (lf 9371981930616901648462) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (lf 3326265))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 8486285992611741450374) (lf 9298194927933650157598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738501) (lf 1022395190134030348) (lf 14832738501) (lf 14832738501)) (node (lf 16175177933) (lf 7010456384819777716246) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 8265060175009817395246) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839052823) (lf 1022435873004388378) (lf 5839052823) (lf 5839052823)) (node (lf 8523800663) (lf 107763951239216) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 1026922976333217820) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 927853679464792140) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510207007) (lf 1044959920871243838) (lf 6510207007) (lf 6510207007)) (lf 3211535)) (node (node (lf 2080563215) (lf 9371720695450234617886) (lf 2080563215) (lf 2080563215)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 120955675049996) (lf 66527500755045) (lf 66527500755045)) (lf 3342661))) (node (node (node (lf 1006739467) (lf 139646432673797) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 7896044227642150830124) (lf 15637749925) (lf 15637749925)) (node (lf 15101190349) (lf 16845471756) (lf 15101190349) (lf 15101190349)) (node (lf 8523735119) (lf 6936696432321592819738) (lf 8523735119) (lf 8523735119))) (node (node (lf 1450129) (lf 1035953267681312868) (lf 1450129) (lf 1450129)) (node (lf 8781505959233624260750) (lf 1135002771931217966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456473) (lf 107764756545596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008776331) (lf 1026933971449659420) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 8855464088253328293964) (lf 16980091067) (lf 16980091067)) (node (lf 6510321697) (lf 15571116136) (lf 6510321697) (lf 6510321697)) (lf 3326231)) (node (node (lf 855771900802154638) (lf 9150422816960100646942) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 113812943986883) (lf 1080987063388209242) (lf 113812943986883) (lf 113812943986883)) (node (lf 132506789388489) (lf 8559982882616152113166) (lf 132506789388489) (lf 132506789388489)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 53328528777233) (lf 918821191442595870) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007486173379) (lf 1080989262411497562) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803241) (lf 87970459942926) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 837756401169678366) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 9371783753541599313964) (lf 3959791659) (lf 3959791659)) (node (lf 16175079631) (lf 1022405085873045518) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 8560081968405024210970) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422740499) (lf 1144050653250650119) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 8486529190285791756334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885015) (lf 16845635616) (lf 16711885015) (lf 16711885015)) (node (lf 16712007896) (lf 8560280145480326545468) (lf 16712007896) (lf 16712007896))) (node (node (lf 102264984453258) (lf 117653784674332) (lf 102264984453258) (lf 102264984453258)) (node (lf 2072765) (lf 9371981929517390020684) (lf 2072765) (lf 2072765)) (node (lf 123709890961569) (lf 6493893502061884063756) (lf 123709890961569) (lf 123709890961569)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8265105202209998159902) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 9371972933313251541088) (lf 1646791) (lf 1646791)) (node (lf 1958125) (lf 120955809267726) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 963864887317676076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 1026915279752085548) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 103364830920736) (lf 16175145137) (lf 16175145137))) (node (node (lf 84023517438318590189256710) (lf 1144001175226662940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684927125) (lf 8265105217603160948794) (lf 12684927125) (lf 12684927125)) (node (lf 6107521051) (lf 1022425978204897318) (lf 6107521051) (lf 6107521051)) (lf 139104999932092)) (node (node (lf 51129505521677) (lf 1035951066443415580) (lf 51129505521677) (lf 51129505521677)) (node (lf 2089151) (lf 1026933971449757774) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 6125012663782550487052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 10846892702916925472774) (lf 8855446048566051340318) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198019) (lf 9372063007504822370404) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 91269397528596) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723245044522893318) (lf 963882479503720524) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8707655931444491223180) (lf 9372062976718496792620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120960776290500) (lf 15234940950) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056403) (lf 120957285662756) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 1026916379263352860) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058262794264) (lf 9371954898024021098554) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218701) (lf 124809334456376) (lf 139103322218701) (lf 139103322218701)) (lf 3178761)) (node (node (lf 2214846487) (lf 1144046255204073500) (lf 2214846487) (lf 2214846487)) (node (lf 104466222547104) (lf 9372081009808703979598) (lf 104466222547104) (lf 104466222547104)) (node (lf 135805726957799) (lf 7969840193544191967244) (lf 135805726957799) (lf 135805726957799)) (lf 3506491))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 7046766631) (lf 9298275992726942973982) (lf 7046766631) (lf 7046766631)) (node (lf 15906480269) (lf 1022407284762116108) (lf 15906480269) (lf 15906480269)) (node (lf 16980484301) (lf 8117288050842128351254) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 1135024762902249558) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221903) (lf 8265105211006091182126) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 16845586458) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040055) (lf 12616958008) (lf 2040055) (lf 2040055))) (node (node (lf 50029859676187) (lf 963882476215304220) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 8486466156383682871372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523571279) (lf 1022435875957178438) (lf 8523571279) (lf 8523571279)) (lf 3178773)) (node (node (lf 105014166282395) (lf 8264925058224903012382) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940561512800755716) (lf 9150621006130030886998) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 81373390077966) (lf 66528037642313) (lf 66528037642313)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 9298077834343338311710) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486430125394151096454) (lf 1135033558256894042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 891790796243009550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 963857190736281630) (lf 10403045515) (lf 10403045515)) (node (lf 11611234467) (lf 9298077842039919706156) (lf 11611234467) (lf 11611234467)) (node (lf 16174915785) (lf 1022413881966198798) (lf 16174915785) (lf 16174915785)) (node (lf 16040911023) (lf 103364428267546) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 783713199668314140) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9150666020136072118318) (lf 11879702701) (lf 11879702701)) (node (lf 123709622509721) (lf 1022420480512458788) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007675) (lf 120959030493246) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 1080981565829988380) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576082975) (lf 9298276018015710412876) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (lf 3244321))) (node (node (node (lf 106501) (lf 3285391) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 9150548917749667250206) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 9371981940512506298464) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 82473304375316) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 1144008872278605868) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 1144008871808548908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 1044959918052671508) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 108862389141536) (lf 958547) (lf 958547))) (node (node (lf 10671562903) (lf 94564040146972) (lf 10671562903) (lf 10671562903)) (node (lf 1343636) (lf 9298122885732774887482) (lf 1343636) (lf 1343636)) (node (lf 68725987057755) (lf 15235072038) (lf 68725987057755) (lf 68725987057755)) (lf 8523735103)) (node (node (lf 51131384569877) (lf 1144037459110920220) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 1135020364117262414) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 8117261023746805940236) (lf 130307766132933) (lf 130307766132933)) (lf 3211569))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 11342766243) (lf 8486529181489698734110) (lf 11342766243) (lf 11342766243)) (node (lf 51132458688581) (lf 9372063008604333998182) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 104463537258516) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198697611) (lf 1117004866834595916) (lf 113811198697611) (lf 113811198697611)) (node (lf 1433647) (lf 837765194242801710) (lf 1433647) (lf 1433647)) (node (lf 120960776175764) (lf 1022407285701640218) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121131109) (lf 103365233573926) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 1135002771930857500) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 9150666026733141884986) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305359) (lf 1022438074309378108) (lf 6510305359) (lf 6510305359)) (lf 3293449)) (node (node (lf 17044242358287) (lf 7895981169550786134046) (lf 17044242358287) (lf 17044242358287)) (node (lf 12752126112) (lf 1080981565830021206) (lf 12752126112) (lf 12752126112)) (node (lf 128108608413863) (lf 104463000387596) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 1384593) (lf 9060433948) (lf 1384593) (lf 1384593)) (node (lf 3825606697) (lf 7527055302971760164908) (lf 3825606697) (lf 3825606697)) (node (lf 5302181903) (lf 1022421578413490188) (lf 5302181903) (lf 5302181903)) (node (lf 7584211047) (lf 103364159832086) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 138547525812314) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 972895731106496662) (lf 124805307629600) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 990910671452045368) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 1080976068271767580) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 1117004865827717196) (lf 1548349) (lf 1548349)) (node (lf 5839118367) (lf 1022438076188426328) (lf 5839118367) (lf 5839118367)) (lf 3293461)) (node (node (lf 87421577519247) (lf 7600896314765679738910) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369609413) (lf 9298239994716249522262) (lf 15369609413) (lf 15369609413)) (node (lf 136904835916005) (lf 8117243010447808053262) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 8265069173412979130398) (lf 10805829777) (lf 10805829777)) (node (lf 1646665) (lf 1144046255204073562) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 8117423154432903200782) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 1080950781048127518) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 963864884297777196) (lf 12550791339) (lf 12550791339)) (node (lf 16175079625) (lf 1022438071222370318) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 118757591285786) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 963857187447488540) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 1044959919126413348) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347548) (lf 120959433146436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069845) (lf 123151745499164) (lf 51129237069845) (lf 51129237069845)) (node (lf 1432179320012783646) (lf 8265105228598277226574) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 811043) (lf 7231790286609372577804) (lf 811043) (lf 811043)) (lf 3260709))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 11611185315) (lf 1026907583170691102) (lf 11611185315) (lf 11611185315)) (node (lf 15638143177) (lf 9372063005305799114848) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 8117261028144852451348) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 1116988373152940039) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 9371954890327439704108) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 127554087092256) (lf 811091) (lf 811091))) (node (node (lf 118208171532435) (lf 1116987273641295900) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577257623) (lf 1035930175722438714) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605853) (lf 1022438073504071728) (lf 68725718605853) (lf 68725718605853)) (lf 140204511772862)) (node (node (lf 85837127663781805736230924) (lf 1135032458745249820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140200551866527) (lf 9298167932724164952142) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 7010483400919983849484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227961))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 127005338427555) (lf 9371972897029367824414) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939107644646129676) (lf 9372081028500401651824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 120956211920916) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 1135020364855738446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 9297996778346138517550) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973401623) (lf 1022421579353014298) (lf 5973401623) (lf 5973401623)) (node (lf 8121147495) (lf 11811618864) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 963872580610506780) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 9372062984415078187066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523620439) (lf 1022435875420307518) (lf 8523620439) (lf 8523620439)) (lf 3244301)) (node (node (lf 2080595983) (lf 8855211861385427648542) (lf 2080595983) (lf 2080595983)) (node (lf 13624713411) (lf 8412724221582542372950) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8117540246923703418892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 1646761) (lf 126450682527751) (lf 1646761) (lf 1646761)) (node (lf 11879653543) (lf 8412499018511429255212) (lf 11879653543) (lf 11879653543)) (node (lf 16040714383) (lf 1130524462145044492) (lf 16040714383) (lf 16040714383)) (node (lf 8523735143) (lf 118757322850326) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187981) (lf 1135030260460388448) (lf 1187981) (lf 1187981)) (node (lf 8781442908838841073806) (lf 1035923578652672046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108003719927611542) (lf 1130507970812559392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 8117423179721670639676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590957989897477251082) (lf 963883575726948380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570745373) (lf 9298167931624653324364) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357932064948254) (lf 1044959922884509788) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3227927)) (node (node (lf 720663361889681550) (lf 8412553054010376405022) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98530627489893313900199942) (lf 9372081014206750490710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 6936669404126758780942) (lf 132506789404841) (lf 132506789404841)) (lf 3342681)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 1008894837821472912) (lf 9150512888952648220702) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973286981) (lf 8486529217773582450784) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 7969885230639977381902) (lf 909355) (lf 909355))) (node (node (lf 24740957921293) (lf 1144001175697211422) (lf 24740957921293) (lf 24740957921293)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080977173958426768) (lf 1022399588717477908) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194345) (lf 96767761055776) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220755) (lf 1035914782559158300) (lf 1220755) (lf 1220755)) (node (lf 132503030833297) (lf 7896134307331279798330) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 124805710282790) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852565098911132447113276) (lf 127556637229126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 136347495645212) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 9150548944137946316878) (lf 12819325087) (lf 12819325087)) (node (lf 1859747) (lf 5903633720499123699724) (lf 1859747) (lf 1859747)) (lf 3227943))) (node (node (node (lf 122887) (lf 3424627) (lf 122887) (lf 122887)) (node (lf 15369314469) (lf 1134993975838195742) (lf 15369314469) (lf 15369314469)) (node (lf 6107553867) (lf 9150666049822886068324) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 7010483405318030360596) (lf 2056363) (lf 2056363))) (node (node (lf 81604190059559036492267526) (lf 1080966174210916410) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 9150666019036560490540) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832836805) (lf 1022425977131155478) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 855774093315080228) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 927837185984806940) (lf 1253401) (lf 1253401)) (node (lf 16510140566) (lf 1144016568389943354) (lf 16510140566) (lf 16510140566)) (node (lf 68725718491165) (lf 11812167728) (lf 68725718491165) (lf 68725718491165)) (lf 3195139)) (node (node (lf 34636831121435) (lf 1135033558256893980) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819341489) (lf 9150666037728258162766) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 7231862344203410636812) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 9371981904228622581790) (lf 1384489) (lf 1384489)) (node (lf 15906480325) (lf 1022398488668962828) (lf 15906480325) (lf 15906480325)) (node (lf 16175177901) (lf 8117261029244364079126) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 1026938371845161046) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 8412634127599762243630) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 1022438072027676698) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 108863462883376) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1080966172666970140) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 9150512914241415659596) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620383) (lf 16845881406) (lf 8523620383) (lf 8523620383)) (lf 3244303)) (node (node (lf 4228112407) (lf 6862972508620426952734) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 127552744914956) (lf 57731273498665) (lf 57731273498665)) (lf 3162439))) (node (node (node (lf 1812045835) (lf 139646432673799) (lf 1812045835) (lf 1812045835)) (node (lf 15637815465) (lf 8264979109117012951084) (lf 15637815465) (lf 15637815465)) (node (lf 16174932173) (lf 1022398488803180558) (lf 16174932173) (lf 16174932173)) (node (lf 8523735087) (lf 7010483408616565243930) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1117018059967332359) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1144009971320176686) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 1022438072430329888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905708339416) (lf 8117459208518689669180) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 837756402512576650) (lf 1035941170838618140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107373) (lf 9150611993433217990732) (lf 12685107373) (lf 12685107373)) (node (lf 6510288929) (lf 16846225512) (lf 6510288929) (lf 6510288929)) (lf 3162395)) (node (node (lf 855771350710796430) (lf 9297996769550045495326) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118211393167559) (lf 1117015860944044122) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388457) (lf 84671925010446) (lf 132506789388457) (lf 132506789388457)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p28759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166c12d9044a0cb1c343858c1ca0c701342774be98db61b745f44ed19c320b4c768451182661442830ce89031a370282fc6e50e05417637285070e052c2e33f86771615403601284492019416e25784caa0b311240668098a03b147480e50578316067c6d7505582b21c0a288c51109dd414e3038700a0a33a0473381cf1c09413600d801d03013fde097833c8e8b1c243a2481185122042428c6e71fed20461c8904c8b07160c4088850a09f08641e742cd863a0b32826c67f10bb1c2442e504b8da2193438cc7090e3141262cd90448f5320e43d450478326332a38dc7090e3541162f986e31a35410e72190419b7a064c7414f6b8be61a0c354485d8e323dac42e503f8f7e36d40c98e7c8f7f062c0cf8daa8e8b1d143df4fa98e123ea438c44df89be1b2a81ec31707460f3a81dc03900760cba81cc2611a59409e813805e86db0b74172836ca06f017c81380aa8e6b1a1439a4ff7874a0cea7fac3a5079d346e34185d2915f1a2418b86a891571b9c38048a99fea00dc01d8ff70c7e1a9c16386a7007200f438986c7206e346c45788a90aa222aa68dc0370076346a40dc8391035346e6a08d1b054631f281bc515099540d601f80c1072a030a819c6770b811d2e421874b00bd40c640c884910a90b7e16f825ca05f1fb43b9c84b0ee5407628f80789feb3fdc7fa86bf203a1c0a816c20b2007400c3bb502b8fde1da64268768a05314cc5bc50279ffe1d22812c78f0425407680e84990916141c80a5023829e3da2184c309017e40863d8880d0ec54076303901ca03f137423788d2a03b146c03c804b00921afc19f501b8202049a80ac713202a406680c854d0a9e15445d15019a0322ee42b08be0a033158c2b38b96a02b1c4c80a8c03202f2e942b68bc8a02b1c4c808901397aa15545d850118aae156c5ca500f98723ff67fe8c008eab08240bbc1770ea940362088478a017126403c50098092012c1a0483f909220fc35e47f190861fc2803c78b0eb7212c3ad50058fe2400e421878ea0033f9c60e8bc70ac22fda7f3d0011fce2f4a800c5630ada2eba7ffc84d0ea93ff62b18bde9ff7057c07c80789ff30124025833e9fef1afc3804ff58d7e181421986fe9fe703ec03c4ff18aa22f2a7f7c51b0e053fb62b1856717313fae280874d80be1d343f9431f863e01e27f4c0f100f1061628384f08307061401081829fcf159c5d04fe586460c8403c4fe386221a2417c4fe187b60f542634fdf8e261ba434587349edf1c447b74fdd81fa01e241ec70f02d214d441e47c98fa21f22411c8391045217642e87bf0e631c2c39886b506a53f6e7a5884e9fb31a6c17f82f49023214c4084fd781de03527eac2971f213f4e1fa85c08e4b196c3924fd1886201e27e7c78b0eff212c3bf4fcd8f223f2e3a6805e9f931e3c3dbc8430f6d3f1e13e86108feb1fd43ddc80d0f753f062818fc0905320a43124fc58d0a1cca7e1c6eb0e651d063a088508e8b1d14427871886cb0a441b24fc1895e13c23fcc85f0ff13ca62058f289e5f1c547974fbf821e06027dec29d02fa3e321b2c71506c93eee17f83c69f730e7c1b3c71506cd3ede25884b300593e3638a8f8c9f6b04ec0fc4fb38e2a0ecc7934fb18e2a1bac1d987369f5f1c541d9873a9f5b1bcc09d834089eb140c277c4f50d8613ba223c449088e00b27d5c70b0e2e3ea67ba8fa78e161b6c33b87308b8b164c2e24fa58b361a3420586ef0bad3e8e13c82750b693e8632d8f9c9f3f166c2cf825c9f3b1c541be8724904f1d14413862490031c7c312884f10be209a3a1c74310011fee42987fa9f370a4479dc7151e753e66222844300593e5e01481809f2b20844314f938b3a167c0164f9187363e3e38a836c9f1b0e7c1b647e990721fa27c5c64b08763e2605184549f0f1a6c7c2c85110a620ca7c1c27304da3afa7c0cf2b10613dfe3388f7d8e161cc27bdceab1c9e067c6e74f7981a20a5c1da82f89eef1bcc09d833c9eeb3dac42e4821909220827b9c3890f853dc631287ff107220a21b2c3b106c93dbe2a287229edb1fe47b5c85f109d1eb641c87ac81b7036c06c802100da04f27b4c34700be1ee43a6c82f0e993d9e365811106793d961ea840e8b97012c2e582e304b902c601b82bd01613d8e3b48177909a1e320bac177001605d27b0c0e504113d7e379813c9e531bc47944f5d844e090a1ecc04d07b211042064f5b8b3216741f84f5984560a7a7abc68d0882190a7aac26f06853d4e026842b00f11e5601b80b08ca321343ca4001801a0004118865104693d4600780050002017c1fb87470fbf212c3ef4f4f891a01e241ec3590d7614a23e1c7110cc21c9230dc43500f1185e30b871f109e1d143df883d06a6188435e46178c2e186c35e8353107e21243e1482b8fd618943a1882a9e9b1a5423c4f4b90be1efa7a1cf431815093e127833a9e93094418982fa8943085409781fc8937126c03884a09e8f04ec0ff4f45880a00b2157c657055d3d0e2a88c4a9e8304ec27845b38b3216ca79fc77710861d7a79ec6f30d953cee1cd83648e4f1c443934f3984823cde2cc83ef0b753cd638a83649e6721843e0c8530f810abe05182ae9e631c443924f2f852e0d92796c6cd0ca61c6239cc713075a1ce2795c85f10b93ca62cd868f04b6175a793c6ed0e75182e144828714f1182630480770c15) (ReplayFast.packedGroup 6 0x452608c9115024d451e03e80c2a28b04140b981270eee1e0a8a1c7a30499450604380eb01a91cc67958f4b0e6144fe360833ea27b3ccc1a9513b811644e607b80b29e8b12d489584ed026e3d1289bcf870e2d44d6373833aa26714cc29b896a9fa300f47e851318aa22b92897c5570ac62fe2818d0310b4d44b604080c09a531bc42eb47d59ace34a42df8d708bd71d243ea85eaa25712d427851298db63e9c7ca8816908710944215127901a218a892c2210461448e15c82429fe32f947f88bd6861709bc185512186ee447e32a871ca23b1c5479e436985220da288dc0a3036d446607980b8a22f03b406c51158ed21dd2889c68d0c8544460448180a21f023c0c0510d81d602e2885c1cf1c054426366871aa20f0e6c1b350fd876643f47d947598eb21db2882cfcb0fe613f2881c25b06814406329871ca1ff043c09e50fd8c6e3e3a87dc6691e6143e633483891e6143de1be862f1e7543d611785a8a1e71a34377840b0ba143c621b8612a1df0fb430650ed87360de41e550eb8dce1c0a874c6d7107d439e07c821ea1cb0e1c79850e3851a0be2870c28d0c852a2e3298a8a8663090419850df888e190a86ec50d20bd436e3708736a1b3021c01650d78caa1c5a86ac3a106f2431e8638f26a1971b8c381439d873a432a869c2410655434612085b49517195454550cf853a0da2866c2410b75432e14b90a885b302f434082d89f9b3f3410450c980de01cc10f50c78c6e3cd2862c4af09d9430e25784c8a1830fac26350bf80da129285ec35f030542ee12086650b7542e61438356a16f1a5432150b58c9a1b4438b50b3852242a2858c29b215f0a747db50ad81161e52855c237058942a61bc8f348bdf17bc83c50a78dd21a2c39950a59eea1c62851c3d50819428638c8fdb06a9151e2a39084a13f12bc263509d821e3d7a84dc3e10fba017a84cc6610e45425e33085b2a12b023c06950938a321c0a422c7411089424621d8800a11f3adc75886f71d4142363cd83e0a1171dcc39f50898a860fbc843c4af0a06131a842c6670e45420e04780d4a1030c541898078a0ff1a4c7e1507d87561a4c793507b8ca61c5a83cc66307de16ca83bc28906ea1c7c836cfdb06ad415e07880d8a06f199c79850338d223f0a80dc6670a921c8a806c0fb043d2006384828906ea20023d8c27f0c190c6618d831900f10c2e3a487b106153f4e32985391f553d06326871e90bf0a241ad485384fe1842426c6e110971a44399484981de0362423ced50b7e3c6a421c3d508210c260718308908300bc81b46178e12185a41ec04720ed20e600d900c906f10f441e482f8dbe3f4a416c59320d920a63798f40904b068c82b436d8e2a0db23dfc1a10f7d2076020901a902f164c81942cd8cbe0b3216fc04b05bd036e02480da89430e9425043578e1e0d5a2d3c5910b4d17062c985c0846700cc1194235806608d2118c03304610f8e01a83e287c300d41f043e5806a0f92054c02f0151029601780a4814f00bc05340ab805e02aa094c0410251049e02081268257010409541258082049208dc031023502fe01f80be818700fc06140c1807e0302063c03f018d031601f80c48493010c124424b8086092a123c043048d0476018811c87cf00d41f3424d8086093208cc03102310fe602283f887f701141fd43f7808a0fda2e1c5930b85204e42988168fc7217c40e47d9905e1f623d0c82f0f411e5e41787968eb320bc3ac4761905e1d823ebc82f0fc51f4642187d68f3f210c3cf477790861dda3b5c8430ed51eae3e887aa8fd7204c3f5478990261e2240cc8391051203e41c8836901b2124423480b909220623e7c7cf101d20263e788088fbb1f3c3ee47f78f9e1fda3f3c7cf0fcd1f5640688248f9b20343e647b1901a1ec23d1c80d0f45005642680148f3721343ea4781909a1e0239ec84b0e791d46425880a8e9f212c3cd46bd90821af2312c82d0c49017e3a8805e8e931d3c02f47478e92017a39fc74700bd005639f801486a71c3c1a9435b8e1e0d6a1aac70f06a90d6638783588e2f1c2438b471f8e121c7a38ec7090e393cb63848f2c9e930e8c7a445298e1a14a22d4c5910b5116ae2c885aa8b5b16442d647358e261cd27ebc0471fad346e2cd8d1a9fc70a347f147258e221c927e2c7131f893f0e3898fc29ebf01247af45cb84ee172a058c0f501613e8e2cc8fa29ecb01347b24f798d2a3de27aec2751eb90976025825c882301342084415809a1052207c04d081d1036026840c8827013420947378e261cda399c7130e651cee389873a9e4f1c4c79342438076090a05bc037016d02ce01b80b2845b167c11643dd8b3a0f7206bc04701ad175e2cd85d6827b012409e40d9808e0362069c04701a5035602380d4816b00dc05a40b9806e02e22dac5990b6916e62cc85b88bab166c2ea45d38b36174a2e8c59b0ba10fc601e83f086d31c541b4436b8e2a0daa2dbc5990b6d16ee2cc85ba8e531c4439447238e221c8a834c04720d1419638490649f3f012c7cf4f5b807a3d6a39ec73d002941de06980910127024c32150759c5206f474d50739dca3b8437b8ed6a0e310442ce83db0d95367e6cf8e2b0326396a25bc6cb022a41ba25ac4b5096e00b2837c63b0c7202647c9506d8cee170a834c0f108e241a2835c6c10dfd41a604980d4a0cf0a5c1d782f8a08b)) (q (ReplayFast.packedGroup 6 0x166c4dac9b51386176c4de51f184a20a028f7c42d01ee118425251ed88c2131a8f5c8610f820d528f4d1e918ea067c65651e98346069c62f49a9934e176c4d44fbd9aee06447de517381ee45ca8f2c74b23c9479e07b849ca3c715b450b51e18ae62e5a80bc72b2032405a838c3110d513ef66718d770346069c6578c791f7304340448f929ecf16642cd807500e61832483cc7b033e32c2460c0fd094522de33886d51ef921a62b18551164d1fd659285571665001e02080071be11d363a684fa89d70d1c3fa84fc80ab189c31782f880a71f5c3f940518cca16ca003c0451c46327464d84e90086382c0228e23193a326c003805102b2478c7088e250b9e1bdc7144051800e13ac02980431c1601147118049193a326c19b90710d9638442e78253096238a420686f71c4a12ec290832f0076122403c4007800e0144434812100aa379c3f7811b8ed2046a434c4eb10d2014c0218e0b008a388c0248c9d19360ccc19b8f671c3241c4365813d04b609647ef84b1116e00b448383911f7a2302476c3791f710156028805502ae05647038e250afe1402275c0530086382c0228e23193a326c27484ea80a7010c70580451c4610a402991e111d9014e0228e23085638a42148e25000e01440298de702361dbc3dd915b1c2123b670880451c4610ac71484291c4a010c705805100aa014c64e8c9b0dee0cdc1a2887b0d961ef425e87f711da389c298850091ff1bdc2d188fe8fb31f643f944eb80920cdc38085cf20e113a627484eb0d9547963c78210a3c701d420883db066e1b2a8f0c3370e05175613b827f0ba9477e378833ca3bb0a6c79a51db8b7609f42d9483b8d9e20ea8ecc0fb01fa0f328ebc0ed2129475635286a10c85474e024804703fd47462b18942a39f15ac48751cd895e44728e5c4af0d9520be2c9882e9f671a147d94fb182ae04f27b6cf6d0a512b7e7d88941128620a44a891cb0ac22b7a8e5c8290dda25428e4c717108b211437c51c78a9a25127d8c8291f6225428e2c5c10df20fcc27c84eca3871a4479347e38fc6213a7d7c857101e1a6256fc93f0d223eba414c94315be25144148563128120a625785031051470620586ef09d920a62b189410ad620a448750258e9640928dfc6e7237543de2f286f886fb0df487b8f309eaf166c7ab51bd8be622aa8ddc7150d9546d6148837b1e7546be12091ab870a0caa877c6f306791ebe7ff87aea1a715243944f6f8cb63dba7e2c6ed1f8943363428fc2929f449c7be46e18dc225144a789470d9e43324a7d0d3129e19843708f6f1289434e37089450d9a43364a690af8a2a43aa426c4af10511b86370894f15be2544366894d20ba25044268555127d1b8656f8951215e253437090cb874e1cda857c3870d9e1f0c4a3505f87761cea7cdc3870e4d3ce62ec82ff0d352c262ec907895eb1bc43654adb8ce21b542f291ab1ef90c6e16282cb063602ca569d191215e0daa539c66b1e7118068d786470c02412c368836f06ee0dd438b852b0a6e14fc56785a10d2e2b4c5798adb15f629cc28a870321961c1c19586c3047643bc2634ad38da2191c33885e50daa29cc8598a6d071a3df2536c865103622d62d4822f0655180645a860106de0ddc1ba8ad321a629b2300d1af0c8e1c7438c852b0a6e14fc3004a77a36a219245ac379116929be1f786630b760c9c26648b5a35e191c584852b0a6e14fc53787190c031b3457a8adb07de198c2dd803b04722bcc45a8afb0a2a131c26784b302423e643004a6f8a7e14dc1bb8a6f1f3629da537d05f14de0caa82fc3ef0cc643345394b09a35e191c38e871706ee1b345848f9b14ea145482f8a710ac629ca87ac2410cca0b12584ca7921a62c22409c813106520ee2f285a68f57206c87a46038f5620ea300c66308d616cc07b86030c0201e28dcc53d06ea1c728dbc5db0b4d46d6407869aa35f191c8da91af0e3946d6323836f15be14f41bb87170da20cac2a88a7304822bd256fc551128529be56f824114dd46ce373833ca363154456751318aae44c28d7c53d0a5e250a8d6c3ef0999434633290d0a3573e0434c4f439e8630a28d4c607234f40ec03c51a5893612940788478a347162c10f51a1804e0084096912aa33f0b5c1235113882210341ec9112a33b044436550e1810e03ac3ca80b32282034c220869521c1466e1fb87658fce1d928ccc1551ebe1b2a8cbc68f05e946560ac84e50279464e080811aa3230a6c1b5518f82320d0c3dd876ea31b16fc12445b58cca16d2002c005014d462e3b9874f024a091c0dc82cf01a516be2d7845f07e14626072802f008204043a391878ed24612055c19f01551a7e21a84a50d461a7c3215185833e04628c1c103031604628c0c7e70ef945fe308917d80e614828bdc6ed22f30eec39b517781fa12928bac06d0a41211e4238f22a2e71194252517181ee128a8b7c1250022091a8b6c42b0825438633590e09cef137473b516b82be14825f3c5db17cd45a603b806f09453bc62bf8ef0a2cf176c1f151378c8e44da8b2c41d0e95458e3768736a2c31bc4347825b0ba5457e3348728a2bb116c2338642a2b71bdc1a25155828204040ee811922aa03028acc47501ad455e41186bca2ab1dac3af5153820204628a8c0890165453e04a8180a29b103c2f6849e8f271d3c3c9514b80fa03040538fff0eb9) (ReplayFast.packedGroup 6 0x461a91dc149247549de20c9276a533051494c424b84ce092a001c045000548f60a4923ca31f052c8c7514d884e45323ecc41b0fb1456e0a9915aa603108c98752af81be4c02816c105205946860a19246849b099c12648699f3e4aba3fac8690fe901a603491a0a313050c8c45199821646628bfc43722fd14062118500a64f052c08e4ff380923fca992c14b24a9494e0739252a4d710849355257828e495a91cc0ef247146160a49184a297037c8a5518d84ce4632991c26b046144ce2979132a55b09f495645af886a16ba97bc42b25ed4b7e1c092dea503057c9404f5382aa3d4a892c261224920ee322883a905f19e4417514781be451a891c27b22452a2e3238a8a905b1b6c416481d8282207240bc6db102d0b7e13b82de927b2b7c49e525f810e497a91fc0ef247d001e01f8006a43b03ac90e53218776470a851c425214522a631588a89ecb10947b24f5d80763d7298fc69501a20bf21d9c3b31e694c762fd88aaa6370fc401280b48fb3051c1e984d907ca1f6427e531981ee02e2956c43125594c5e0f7908280a7014c27d423384ce168c1108232a62b03bc06b923f01254c4e00780c285df0a641778092a623040c0a6819702314c3e139930d82a61d2a280c1530dee1402004c0350fa21d2c00483e0a61703d4967530981de4252983c6370c8211e2982c17704254c0e07b846522a14c06228914aa5ff148c97f4d8f837a363a97fc57d132d186e13f861aa5fb025c04a8642a5f703f413f86a706494be607d84a4a5ef1724239840ea56f03dc95b52f581e21272979c65d0c85114e329843d0a66114a7f9c1571fe54aa695483e0877b1a4c1de873aa5e310ec22952ef9f0a1a72976c6c30e054bae2ce859b0d921b0427692e9884e103a972d2e51466288c973c56114814b969728ba30ad22f52972c56f0aca2ec28bac75b0ee60304005812485f701c48ba42f385f618dc17952e38b2619bc41352e18cc21ca296fcf350c5e1ca296ec28d061e015416452db87460cf296cc379065917ce2f98706a5af0dcc4ad52d587360cf28dbc645236d4b4e0769082a5a303cc967c0890f294b361498098a5971a0c2e852c982e64b1e3bf8766a447040491151538282454a27fcfcb0fe613fa8a1d1430fc9044e08986caa58b01f49624f378cc63cda126c2d704994b1606f80a6a58710847e552c18442091a95fc3d308320f8295ec43300f1482690480a6a57710a403c4c2198423d0a95cc42708ea103295bc46101654ad60dc821ea5673f2c3c8820aa44b03dc912424d8b7e0932351c6a30c25455603e9154a56346041fd52af804e2bd412e52ad8b62183a955c1e521c14aa63ec84faa54f10ac20852a581e602ca951c0f30f294a86230849ca53f01fc053529d8dd64962816c143037640b4093529b828a09cc94cc125068e49063dd877aa44705049209222a52f18b423c529583c643fa949c07d01be0302948d19d02794a3e1048fc9068d4a3619a86caa51710a420652898f1a084a943c08701d602ca942c1ef24c94a0e1e984dd07ed3d4e08581f50279228e13e8f52913f228c44f8078a50310cc2c58520a2cb01148b240198032007403c527f802e006c03c527d88a2029a93dc04103763f321ebc3d707e149e600580a6a4ef01141e9909aa4eb071c90152738d1a174a8c1c149230549c60898186a4df022c0468642a4db0b5c05f52078062481a935c3d30b7e0fe2934c1f32129499e2a28726a4cb056487f5263922a498648c8567124d497e0758794a4bb12bc27b447188e211dc321525b88320f4c1fb83e10f361f8292cc6910e750e2e366871885cf0e2c8af42dd85ba0b9c321525789b2049a92ac1030231494e15180a8a4a309941a150058416401427d524f8e9249363dd83428497010c20e85bf0e921e8c125524b828604140dd902d0249492608181972057053408c902b09f5491e1358342a48b09841108234a487050408081d3032e4522920d1150231000e3eb8fcb00060fda8f2c0e923c948fe04882dd01ad48f60d1923b84163d8c08c461b81fa186a91cc2e104ba008c06b5237806a107c7e54d8f810202fa3dfc7bf1b1e063c6c95235924e24441c8890e8157039405552338afe35c2918c08f1f2526a64d489a4934f26bc4d289a7135244a2917c6c907be132a916c14b023148ae0a09223820204925c2c5db170940e691190391a2d48a60088230a40f3f2c3b6811897cf03ac04380d297c7481c10443459f961bdc1a247b98b32166c5f68be717c50d163dc8344a44f03c4043922588ca02ca911c26d04ce3422902d2051355488600d80610165487e021803f1919487604380d69a3b347469c82631a59347613882671a39486e3bc8126a43320643e28358a42f26f46be521585a6326256dc64515b526f62cc859b1379484e2c48722a423148c661520f83ce078c19e51fb824e40be81784fa937b26f48fd920d8bc217944d8520b81be3f2a904c1770415481e3c58773024948162cc859b134e17744d24c299842307c2f28c28984317742f08c208613010c169830899f3168c67c52038286049a900c045008232fa8ffc6c10d9213c28fecd7d1ae61bdc6a551fb8b32166c4ddc9bb0bba26ca7add01b1eb547e67ff80a4a3ef11748fac42d07e13fe63608ff89f7300e47dc51f38d82166c2cf833d067e0ee412e49bd8b32))) (q (q (ReplayFast.packedGroup 6 0xdd40b290a50d6a428252dc5db14b5424629f9090a89f176ca0d473587561cd2a26c3a50679512e41185c0a8930de41b35447848a0cea8e4c6d70c8e17848e454458c8e170c3f18716988b17842ed8c44a8871454381544188521042a1fc3df098d4ed618e93b4969b44646d84189821e023c0c44b3787de476c7a749f993f22d34594c3a722c527e659489f90ad62cda594cb2922f62d32a1ec0d11e9a120c2084b29966e4f1c2b18b28a8770e2439254398a5e42d2a1bc13b0de60ee419e52bd82be4af2426c503109906162578184a86b008c0138186a2df1ddc3cf916ea86701f405f5431857a4c2a7c4c43d0cae3e2285bc297216d50be20f8452a85b3d8c08e542b8202481aa14c43d10314f362cc93cca6ab067c9aa515b84e6456a034c06300d1083e1c2820ea32f0e8c8cb53b38db64eca9c0c63b2701509e32d90e494db1b3c5364613886a184c03784a4a84b01bc3094f27887a14b422a483fa72e03bc0fe48039e4e189c79845d18dd21742310c7fd100620fc3e4862106b1507603a941ca847067c8a5542184f60f42a0fc5e526c50b3618e83852176090487a82cd05264ada415c0d11e9910ee21d882aa83b01b424f541b8cde1a62330c66121c950662f289b8a8270204a09541794ba178453151798dd645e28a4c10122914d463249350a7cf1bbc9f3541587aa0fc2838c65f0d1241c2a09c1cf228950463388698a81f192454747af8f5e0c1aa06d0f31451437e34390dea3f7051c8fd53fd898e13241f693fca6eb194c9ba540b8b22193ca025409848a0bcaa03c63508d55016387867f05122062a01c70f050e192c40c540182ca28ea87bc6cf21ed4ffe0748fcca7fb048403c533d851a4cf2871c0d107520c3c34a90e2a7f715c45e9533384324cca556c38515594fe618b83a9209d4fde27893f58dde3d929f9c3a905e94fc6281858ca7df178441753ed895e4fae28191c0a7d305a41c1c53507054f9e20584f6a7cb3934721818f034a38e48a88d9a8807100c27653e385620aec32153e1833236f2987c30f261d4f7e4f790f313f14f7606582f8a7b718fc17c533387524cca7ddc66f1f754f66142830101e94f5e3c5820ca6bb197c35445d78bca4d72204c4090bad4f563238716a7a701b4192420f861e4f4a106c20d00ae083a12bc29504ad4f4e14690f49f3b0e0479a862f1f394d5e387828708764d5a9e8c5e10b814f3e97e8186a79b166c3048d7ca54b022495253cb872222da9e4c3951ef947ae0b2839323d63df29e3c3a51eed2a26325864915114f1632d8728a7873d7419c53c19e9620529dfc201079d4dce21f9372a77b0c5c17953bb81a207f29dcc6590b654ede12a833aa76b197c16453b38cee17127a4c4a11e9201e29d8c563144d4ebe1c8939ea0db41b438d53ad85120d6260fc5e5183d4eae1418fd89f7717847dd869aa32f0a341879196a47309dc91c53a984ee0c929d3cf051e161bdc77353a59e561e929d1c6851e4d4cbe0aa932ea74315c45e4539f8cfe3df29cecf2b116d346e3788d1aa3c709d412e51e1a3c215c48f151e1a3c2289a9cdc6710c8e42929c9d39327334e642b9856b17494e66601856917714e5e0fe81f9011e035a9cace1503963a9a9c9ca4d146a159c50b532d8d124cb29c8ceb51cae067c6ee538f8dda0eee1dd8734a71b38540ee8e6e9d53385c73881c31d514e2e495932112194e2697e8112a70f06ac6d245d18d161742415c82b25e10ef637583bca70b164c33c843f10314e0e2f69160a1d3164c87453818d820ec47c6817d201205ec7c9537d9e964df29bfcaff04b630429bec6210d720d4a9bdc5d90e0d4de639e87528ba705ac0b289a284af095c2e95377a04e4b129bac43b10314246329868121214dce34088188c17182c1ab5371809601342eb47a1848e1e843bc534f8cde4d3a9b7c43d08a94db6113825c8b8719bc2f086d70b854dae803820aa41301fc072818d24114da61dc9102a6cf1b5c2e0536581463722311c5290c460d5a9b1c6730d314d8697187a4a6bf096c19d41138226061a9aec83b1027204c34c535b82d22902156c16502d6268207ac0a30cae0ab205ac0f501694d667258dc9033e3a8a9abc65710314d560d581ad1d454d4e148837f06d54d46339869ca69f178434d4c4198a631042ee8c48989b1794626534d901e1a721c1c43d0a510c6e18d808905950d961c18364a69703d405c53498cea1a6a9a3ce131d46070c7365345875e3cba7cbc0251f2d0ed61da8f2e88130134204802c9ee33dc4294534381ee4b3a9a0c1590279465e12d9196a2071bc48814c3d8bc230f299fc2c9250e0bca99ec2c9250e438a99dc049008e07f299ccc1b178a15845fa533784aa0bca99ad1db0c2216ca7d1cfa304b94cce06881fa8c4b10f431288190f921ffc41b40b79b9a3a3c04480b68f571794367864514ee22dc17f88650f560b12855c28f21554cc612d8f398de20cea2e9c68f05ea3ce42e9532f821604f2995c64d0da216a27a7c4931e9d46469959190a4331c3c90c4a778ce2191445b85e514ed3f66347916104b617647ec532d851a197c321532b8046009c0c053298e1619fc144839110321f143ff835b0d7614a2893d127116d42968528f7ca017125c805530f84320ea41e6527b828649ea275c15309d546a630291a8a553107c95451878292) (ReplayFast.packedGroup 6 0x36c261acc351c86069c6cd4c35834630d261bc4331fd130d60d68dbc986331ec658819f1a0930ae379925c98470ec47bb4c138842422a303c6530d9a17847d7907a8c0b1814303807897ff189c94b4bed8d9a47225eec06100ce12925ebcbd70aae22ea5ebc6f317ad1a46348844108f12f5e2578b748dd31a2c3749370977f219c41548a38076228a5c4cb890aae2ed62b18bfc97132f6c2a88bce96eb012402684f6969f028c5c64b4397ae2f845ef8bdb0c9a19c42eb4b0f816602e432f926e957f013495d4a6194c228f42af8c1a94c315442a98a688fcf0a747c740b798261f9c05b854f177e298494e854d17d929861d387e693870dc485c47e7816e154462a4737870e499a327c379065a441c79d810d229d02de32780b714c215ac60943f980be1d2c3f3875f26260fe2327cc55074e1cda05bc359016e270a30bc373050e0e4430ac67f0a4902de05b917b18a902de6098b43169e05a405b8abf0c2a2e2421e85350c9e314c1ba86530c2e2c3c8718b748c2f0e4430b93288c9f304c21e8b43169e0e243e1930f187e2c3c2c8864f26511856609847d16e902de6098b43169e02dc6298567177e185423e8b888c2b52843a18371176a4fa43978614816f0dc41508c1302d2406c5c480a3070e02da5dac28706e21c349f486570d6e18925bac567177d2d0e1d8873718aa304c426856317d92c06299907a95671b0c4d5c3a51fed1cde39586ed0e6e3152479cfa71f2a20b2433c427082120061c283c88c170bfc179435997fe0d644008c3086b30d6461a8b0107122acc4d5860b0fd6196c80d872316ea14ac7c4480186b230d45808389156626ac4798c370ce2192c400886696030d6461a88f3186e40dc3928b75186219c432489ab100310f44798c37291e2d0c387860b0e8605a49f4853510021adc559828706e21892524c449019a11e247ac30126a123ce47a88f3176923d68199455292d23ce2b08bdd22f215a45244867a0362dd21dec70f0e32215c427937d26e50d661de8ab31356219c61883590caa523c5a18373050e182c3a181690a6e1bb41d3925914924c845da843f0ce614a435b86bb2431219e7e283588c2f1adc35686b30d72185a400c60b0e86523c5a185290ace1adc2b58bb5265229248718b00877b0d6443389ab294e523c5a185910c9a1b44990948b176a2f7440083bd1601219e524856b186e0e9ca48485d85125172408c59b0b32183a3a2c6530a664dba1acc3590ca62dd43268c230caa29cc5594359a91e2d0ca2c8359186230dc3a2948f16860e4458086890726292447a88f329362ed4068848509163d223a2cc37102219f45da8677185619fc5808f290e89204661b948f16861494144828716022acc408884f1e563e9c8cb8c2a9023523c5a1828710ce2aca1accc3710220d64559452590ba4ecc358913c86b3523c5a18373050e19c432390a510ca21843e087410e3a1c6435686b128060d642928bfea14b523c5a18373050e19c432393b30722429458053b39efa1aac42e50a58746429442b93b3266230aa9d9c823291e2d0c1c98a49074619c447a88f30b26500c21c949b176a20ac23a83f3084e12849d9908128114296a478b4306e6191ca4c4811a35e191c61b948f1686308c36889ab06ea20445808385061e4292433c9ab291e2d0c1ba94a28c17523c5a18867186a51643058ab310ce30d442c904b294d182e305948f16861f1c143835928b630c44338c350c8e216438e852317fd219e5ff948f1686521c61b8867072629241c88b010ac650dc5ee548d850e0dc41574867a90e30dca2d8c3110ce3dfc36e8bdd17fe4f1c2b58a48a90f26ac30587c7291e2d0c87c8ab3050e0dc4a4383528c17523c5a1860b069a529461b948d186a0e9c87c94aca91b523c5a194590c17516ca5586b110b2182c38c8c348c17182c1c690f9291a30dca56c6ed070e0cec19587c31eb95236305948f16860e4ca468a48a95730c432586451566529e8d78c228c172164a2d8c310d6252a461a94a5186e523c5a187c720fa43e4a53860aa953191c38c54a7a91e2d0c4d5816917fd529635a945b1862219c7bf54a3a0961c74611853f14e62dd2a50c3730caa0a1c3e388590a6e05a438f949f8d620d62a2dcfc5186e2ffc2b1856b28b552761d281f8a937159c5ff54998e3a26ac29b8bfea92f4c84524548fa91e0de4883549584fa090aa49c3790655523ea478bfea92349643759454a91f523c86a8c36a91f23d4479856b0ac629245ee817b02fa3e4c8e6548da78e1d12a45c56126422ed292cc56924b22ed2a44c08900591d165ee856317fd187e1d182f5210204cc19c46158d761abc30f86150e8a0d4aa43c38d22c552160fc808f03f9404e80c9012a9070e9c19e54818a9a15545d7547f8bba20baa3ed0b5045e215c40d932a90031a0429b843f100151ee3048f0aa8f319ec2e0547784520a7a8e2c6d7238951d61bc8182a8e70de4a38c39f07954b4e0f292d2a8df15745d8546d8bca19d41809136a8d70e744aa51278daa449aa34c5dd102d27ae1c889eaa24f449c87b53c98cfe4f22a33c20703655196926877aa8c70e941e55461829e084c7e4cfc90685517e36e8990a8bb0e3c1ab545b94924f1c5ee545986ea26aaa2bc3a5209d4dce1449372a8ab154c2b28bdca8a70c74a28c38507a142961d183c8a143)) (q (ReplayFast.packedGroup 6 0x1b04364859b1eca13dc80c9011a022405a7b3d1f71ac533c667884d509ae32fa678cd6709ba3302674c15725292e9e2a38d63194616642ce842d23ee0fc467f8461035a31925d0c0fb172f057c10f4a7581e6087a2a3cd63098a35e46b185470b4f022495b45479ac6130c2cc859b0b3a10b41f88a7508fa12447b292eb0b4e33f467d846f09aa2e5429b85471741169e97586c10c621664314859b24261ccc1848fe70a6e2e5c5d58ba9174e191433785db0b4d2e5e2378d6c94eb10b426186c10b3629d47b292eb172e11bc67d8d6702b603ec10f857b0946405c1dd830894eb10b42cc859d07e2130c01f80bb007a1b0431886390d9218ec314859b08f21204026884309a213c40aa807904be417c67e8c650af600bc06f81b119e20c9c67781530e9a108c681861b1ece33b41638ce905ee33ac1698a74a0bf078c10f4b97a5d64d6c3608631172e405c5d285650612417c50b535b8a5618a429e853126b552962148d24a9471b043648049009a13caa50c0cf05f1436602390d8a9370574a4bc4330a4130a62cc859b185144ce0858f9296ef44cc5bb9496a93318a43914b778a6214d45bb5497a26626b42968972a923119498c4539934214e44b4453b8a7614f45b84bd39792261c29e8bd2a6b71c8c5d752db8afa069c0a1820aa41f1b242635185808e4d6a433c59b0b3a219a89eca9901462d927e4cfc904213e7e3608f9f241e43227cfc6310c763e7c8c283a322794616360918502ae4b6aa44c59f0b3a00dca44548f84ee0b847cf548b80fe039c05252478296491aa43c5990b3e0e14a4a526985ca49a2a2ec1ef2129516e15b832c85830b0492f545984ca091a7b3c6310c763d9c8f9545581c203a4647545184f23e22a1fc5dd0bb602daa04ccbd0216329a7c2c69b1f0a52a2286c6c10b32166c2868700a6b700e42cf859d011e043401645d38ba64d6c49353f38f1608229eeccbb198a16fc65f53b38c6218ec9f9536f87ea24ea9a8c51520d544fe89f8cfaa53b11b47b25297883a106c6b851f78b3216748fb513f99d616fc6814d61a27e35f2689cd610b46344a89fcd2f0b7e35b285ccd7d1ac6168c68c4c3d987a340a83bc17b02fa3e4a823c3f5159224ec1ba8a8687eb0fd45ac837712c90fd61b9837113990c261fa9427061140a621b902892132424650c19f031a3282814c27f102102ae7ff80aa99d3319467682a319d129ee13c825c9213411c651430987ea0c2448486c120ee0f0c19d4909861244fc48483c1065524261848ff907ea1b0419e833b02ae18c42cc86290b361aa421a80fb04f246a4307430987ea4a7498990b920520c244848ff9227e0cbc1fa935102163e4ca498b59253a4c4c53d86c10c6218ec2cd859f252e0e9419d827927ba097294bc15502162734535813d02ca4a5a989c6c1077e41dc19d5297a6264a5c6748ced19960a8c7dc8c64a627121c9755029a27e0cbc1fa935120524c4a9a8c6310c5248c467c86a8a6271b0499783a5262540a689f8309139a524c5ac93c70a0629ac94b81650306332a184ca7b05424a7489f8ff907ea1a5c81d9493065e4d441df83a5217248c421a833302164cbc7c9905d00f6204412f936f0982130c28181832052497c69e8d05193634bc67281bd061140a631c862908d640a469b8d15054631d29b7c2a1243247b6364931908ca47b2989c33b20ee0f3a685c26b04de342a83bc59b0b3e4c4a53dd13f26de16648d58ab9127619343689493150e4d441c683a3074a29ec4ee816520ee14dc55753518b360fd4360859f26a20cea9bec7df07ed4dbe8d58ac898a70c5c6295351879e4c4e190831704b94a76195913f87ea16642cf913f07ea18c431486a9253a09f47c4529d80763fe41fa92bb253a03ec0af930f8c0a22aa95dc6c10e054a761fa85990b3e22ac353945129290c7e23083f0848716642cf803b04f60c7c1214d258b36167427284109a1334242d18d24a27f09ec18e8242a17318c431486a89fef1b041d293c71fee148267cc6c10b36167c19e82df227d30f667c8ce887eb0fd485c85d9115630f294bca6b139a080c61c50b9a1724a5a8c2d185043d42e694e90b906594a762cc859f070a525485c832ea52f22ac9e650b9a462166c2cc860921724174428932ea0534a5c2979028a52f300c29c8b728b4f169c34c52598cde19cc5de52318d820cf489f83a323e5169e4198741106a202c36486d1216a169c295943ea433346469e82a318f547ce13c8f9e987b166c61e4c478a9a302261ecc3d0bca176c6274c3d8b32166c61e8c46856f16642cf82b7239309ec12151858c6218ec1dc91f303d20be27b3c33305f1312e00591848a1b1c0c21b87b087eb166c62586c10c6218e42cc859d239218247b3921907460e945888a6521721c0c19f84370c1a01bc918850d02722fc495383f508f22f0a286ca650c6218e409e91950a1a11e4619855d178548c653280d3004204f42868c330aa6305a90cd1c90d8242e419d5215821e48c28e4c5991886166c62586c10e0202dc8a7c5dd1af944f607682f8a1731b042cc859b0c1209e438184370c194296360870087eb166c2ce846d017a0fd420a8c92a0cf48546964fe98866128a7cac59923993e2621a88109e9327044e585e1138d31560728149033e0822629c68920cd30fe61f8e83033636f261fc191034e) (ReplayFast.packedGroup 6 0x10be0de936b1b1d0eee360859b0b3e0974176833c818704148fd406980d234146b186c901860eec8fb84c9063e326c8c28d7918f6066c67243bb807a1b04318863b098612fc07d831f0b160eec656804703d207942178733252a41647c943bb98fe325c0d68c5c8187358c06183bb214a162c07d815f2502087c64d86c10d92166c0f484f70c1b11d47b2442f8d9207a40f28114877710bc261815f0b32166c07d8735077618344d3c27d065d1cd62cd92ad065d0eee7fc91a88187358c06183bb0b3a166421883f10f620c7c360863b0c52166c3818609255a11fc1639219125512de6148358877741ac6b180c30d9216642cd859d085a47dc1f884c9077611f47b292eb193612dc6788b991736453c5cf43bb9ac610b407d86c10d920eec2518c9b08ea13b42cd8d63108610b407d84a30d9247dc2648f5b20d618c431c8479096e35e4678873517a20d642978bf28e6b1b0431887331ac610b47ad8599168615ec6b944b783d24cba1ddc42d0d9247dc264815b007a18c431486a91936011c7f240c3807a18c436485990c521674236842d23ee03ec1f880c30992056c1dd8c9b008e12dc2518fe50d5112de8358491242d0eee64d80fb085a11b42cc859d07e233ac25186c1096e07a41dd9294896f11b436080d90e6a242418440c381f647dc2c58cad007a11b421684c301f6162c25184b702be06e406186050092011c640922318fd030e2cd846d1eca1b0436492810186326a25bc6310c521aa4199c3c50659030e0f484f680d3358c25b80690666030a279c6c10c620f0c39d43339ac60ccc36491f7099213cc21680fb08da162c2518c65134d327e0a0914898cb012c3608341174f0f0419649a78d9213240af803d0c6218a47f292310d5113ce21680fb08da162c251815f063e47dc82f84f2921311b448444f3809202ec01e906f09e604dc65649098ab64e4a279c04902be4c3c29043b388da156c80b43339ac60c7c2cd846d1eca02ec01e83330092042c829906e8667358c261859b08da3d9436486c109e616642ce842d07e218c43148cf10666484c2488ceb26a21ccc184867d0765175e6b088e08767262c4c9898f132219342eb433399e21b2436084f3130e153c4c440c38b3611b47b2846f19f501a625b8d63018601a42cc859d19f610941f8844d0b363d9431d91f7063e11f423f8cff18ca452c0eb81dd03c206e46658cb719ea060c692835f19fa15ec1d989a680d3358c2cc859b0b3a10b48fb80fb063e0fc4226806918e2452c0dc8cad08fa1244675897f12fa4d44a1f8d6a80d316642ce842d07e2166c7b2847f08fa210c226831f01f647dc05d8cad00d206e40f1914b23fe141c30489bd18f1030e25b8d63018633bc2cc859d085a0fc42268d03258a452c3ab87530ed61d6c8a3833312122e9c64f83c31a79327e65593271a852e9e3608631174d242668185990b3a10b41f8844d258a1d4c3ad914722961b043188909174f0e341ca873b0611242619989091a620f0c6a1490989860ccc68185990b3a10b41f8844d258a452c0dc875701be00bc1f9803d174e3fcc4844ba7807e097c6518d350786355a199cd030b32167421683f1089a4b143a9875b228e0b3c3ab876b229606e47ff80df005e00fc05d859b0b3e0b54169833320ce097412f8d4919464c9c6b884c3195d0cce07d91f707e61b2420e82710e8e0ccc08b84c90b1632b2199c31f007a2e9c64f804920de042c1994c9f993e130c484c42d23fe16642ce83f101f647dc656847d12112e9e2cc859d085a0fc407d91f7194a327c2618cad08fa2e9a64fcc9f028a32a2652d053066732941998caaa0a733a436086c9098613b281ac14128553d1629184dd228933be2cc859d08620fc42268cef0372452c681c31f18f533be2ce859908620fc48fb80fb19d632b6656821e99d71b042cc859b0922162c38186088f6316642cd87b09987162c5cb4ca388364c32061c5990b361674216831f07e23194226802f00fa037c05387570ea61d6c06182cf194647cc67582d319da1ec635387b0994700fc681841d198633f42618ca319de052c139874a998700fc9808cee974f1b0436484ed19d2242667889768a8f0dcc38f44b79ac6151c25b831f19963194484819b098a33fa25bc547174a358c8fb842d195a2e9c05d803d0d8203ec66184c30b16128c10f83bb096e3fcc94a44b78d821b24362806520de12dc09b90532501330e07d8cad0b362e9c7b286c9007e02ec01e84c91e8a019412f906f01fe042c6618cdd18c6336c65a841b005e037c0a384d90e7e1d343b98579256a495a661ccc3033631ea661c03f1ad231d46b78cc3005e037c20d81cf028e422c92b4f4581f632b401e8ff900f132b601e86c90b32167403a807300c601b40af93fd07e12e9e31c8631017601a423c40998a622f4a034c63b0c72026401e86c10d921b142cc859b0b3e16740268425108641bc1f8847d090201a410f81371e8a130c25b406982be01a25d2c31f1ac5169e2d38ba50a6e2eda2d3c53d0a622eba18fc5990b3a10b418f45479ac6151c5d385a719593d9e6b484dd1985356e1c88308995b02ec6b186c10c6218e4364859b1ece13242c5815f01f6087c82f81b903ce1cec184929508da11e442184d1195a32c40d68c7a995b32b46ad8c751986207403e80df0ef21d8481a52958612)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc04280830002491426d8563103216940ba83510d7904b62cf80690b32448c043839708da11d406e830d038204b2186d48f007a1b04318863b0b3633446678cb519b649ac11082e50b7e1f9439d8f8f19ae27e43d1830907224632096c59f00d2166489185ab010e0e5c23684750d82523c02c80dd007a0f7c31887af05ca1cec3d0830901a60b3c0968d091a2649ac2df9142825b11d40238037010e3e4c36086c90b3228dc2b185511452290c276812d08fa30dc186910c85cb07d417280d28f5f00f42cc859b19724f7491285a3242230123d0c087008e00dc7c98201026a07e23cfc03d006a16642cd82210b4600540b78c048b5710d43d84397838e01a40438047006e3e4c2cf8599224603fc91285ab01ba0e5c06b846d08ea1e7a18fc31f024d1e7e07f8057024a016c3bc87730fae1e2c3cf81910afa08323cfc03d2506336a3acc3d307ed0e5e2cf80690b32448c0438047006e3e4ca478059059e1d643bd83970f4633449608cce8eb303fc02b8124872f01a417282cf010e02c4a47859f0b32448c02c877b0f9a1e8c3ac83971a224b0469147599a424b046874397869e0e5a2d5c069291e015c02c80dd1a2a34ac66f8221037616ac06b82cf0e0b1e8409245ab8246015c02d803d08da11d47b38d69024e0f4c18fc7790fae0fda034c0e928aa31cc0438069244a34da034c0e918e65154023831f0a56037403481c70246021c100803d07be1b242668fb919a64a1c2be8523132e246423e81f90772035a18fc1a30322329c7dc8cd280d3011c01b80871f2600f41ef86c92812045c91384cc807b01a46b1803d097e35e2034c0690afa0c7a217c27104e634c218fc0691ac600f426184bf063e47a43828c73085e052494480691ac600f426184bf23d210bc0a485aa844b3ffc3b482248ea703a410947059ac600f426186e1a8b60cba2d5c7690239124e07291830eb2088a217cd63007a130c65843f1820606f491d403d9ac647dc01e424b8b32167c68e91232071091e0779268844b312c0534223831a4a7a01ec069174a088c6328225007a01a41118205040e1b24264802f034e06346b78d771a8e337c21186f704e6461464b803f1ed1088e01e86c9099201a4111802f01ca069c0c68d6f19be05448c28c971a8e00fc1128d7708461bdc1398fea844b01a401e81a70d92358c21684c9031a337c8c28c9700fa06946a78d4701ca16642ce83f1089a1ec465483271a6e34ac6858d1505a60a8c3d7925284472e9463d4079a576204201ecd730d92358c21684c90b3216741f88ba500d200f4360859b0b3e088c1128ff9049641ac3cf80e5048e10bc16f827700f2055419e442f9a721d4c69b424b8b32166c07e8495092634e469b85811351091e6b1803d085a16642ce83f1044616ac7fc80691ae605445d2859b20d61e7c017842f0c1a1b841258247204d10be0348ba50b3216746b1842d07e235cc111803d1ff241ac3cf802f0b5605446148735085e1d2c3ab824b844601a46b981510b3216746b1842d07e211345d2803d0b3641ac3cf824b014e210c03d91ff02723e4a2d5c6c904be347467c804901fa4ff2125c02f014e4b140068c99191a092c649442f844601a46b981510b3216746b1842d07e2113436484c9174a00f402380f120d61e7c072884104be4ff2112c22300d235cc0a885990b3a358c21683f1089a1b242648ba5007a1b042cd80e9085e0894078860d185216ac39a88410e0a1e7a420d185005e1d2c39f8757014e01ec005800d00fe3204668918b196916ae111859b1ac608943068c290d9210b42649185085e01a40748d7302a216642ce83f1089a2e94835879f0b56011443a887710f617746b545ab805e1664420874b05420a8c3ab8f5d253e333a112cd63085a088c217806901d235cc0a885990b3a0fc42268ba5044a1b84835879f048e16aa3cfcc7918ea1d4e2c089bd09224812370c5990b3a10b41f8859b008a00fc43a8877192632642ed8f6508fe21e2123c423048e32622d5c02f0b321d2c420875705420a8c9628f5d191510be138826f1a91091e2cc859d1ac610b41f8844d00d2166c6148f6508da3292112c06901d20bfc1118d7302a216642ce8d63085a0fc42268ba51a3a487c112802f048e34b4646842326ed091e0348ba50b3216746b1842d07e235cc1118225005e487c17f8d1d01d2054422682471932325c21185812049091e017859b258a0b4c3ab87530e961d6c614929d228d089631d863105fe0bdc2cc859b18f231d462e8c690b020b4c4a38949128a176c248894a844701a46b981511ac610b45d286c10c6218ec3d88c731952091c17b822318d2317463a8c6b05a6160456f842f18c60cfc19d81f10305088e6b1842d0f6201a40a885990b3a0fc422682231a6e0894647435b8396082a123cca90d921324360859b0c1a0cfc19d84ed1ea5088e03481510b3216746b1842d07e211341118d2b191a08962c093052589088e31d86311ac610b43d882f70bb216642ce83f1089a01a41318cab258a0b4c3ab8753128e24f4370879f0eb6091ca198d8f0442088c11281c906b64f042d54cab80d2325c2c09461192132a695d9450994b072c8a54c81809244ca63fc523132d31ce07480e518d53196639858118e930a694b8d67084635aa5ccc151028633025a1c4d90e991cd602280431a4d) (ReplayFast.packedGroup 6 0x19249784c6583c64662630c39d02fd2c1e0ee814102021374583921a98bb317475581e11c0d31760e681cb1c31316e1ba906c90bb059442e4c4b837a37ba61ec53f20f530ae0a8814f0df530a61438373293e1c6206cc1510322160410540d5a0d2036406a84a3093a024434492f2981b11b448493930a9e29025f1cb77132d2e9626e902c971f1bcc8e54b6f8376049a1f8c0e107e12d9e6e18ddf0dee37623e6c7cd1392306429a8b8e8f9b1f3429f8533133d2c1e3b087d70182003c1fb4adf87a610641f24a29805e037c39f49a9a56e4894267497188ea03524a5c1470af61d324a4c6f10de61b0c42184130852131a4a3c07100de184247dc6d50db63032445c56d0ae62892111c0e5044521ee018802f1b2121e6920812a8553192c1428301055121de726819f1b99216e0128029030d210607891588f93051c0a28eee8f8f068491647b1831a1ec23a1c147024d18663e387c90e86216c29486190e390ebe1d78689052f0a5c17a47e5a076186c38040c785ae467c00680c68fab064c99247cd92e214dc5b747b1805e039493d47af9b3a070c6c147a18dd6432a3cfc4a90a51189638686248f3b20c434e473d83263a2230ac39105121852292c3730a491a6e338869a8e77010481a472f8c8e1c72396c1d31bd51bfe36184cc8d7b39fc8858e648c6b364c71e818d1c65181628a86fe89eb191c7d544eba34e41f40248047009a181427588d91e9a18d447883b9113e15942a988e909ea23e2275d07d0c0a012c02484eb0e5a227a31ac04b008e190431a82fc8c0b012c02486050d7a1b84396c3b906711b86370888f0ada222a370c5710ae6234a35ec04b00921bcc1a083b90d7a15ac2b988d48d7b222c2b388948c0b0134025804700921a5498382fd077230ac2c785710b4b15ac46d458f911e158c44a44eb8ad223c226dc0ef27510ece07883b287771094a0a43b3884e11d424f4397805e00fc905436d84ee0d461e18338869f06ec0a18be2863f400c104430d89761b2a172c55112b1035e87989f88143255c2b1895881072554029c56712b100ee2b58958802f00f41ef86c90076005c2c48052802f00ec00b80dd0b32167c041925f259e02840af821f01ae525419582b7878207fa06bc03b0142035c01d80a102be03749e3821e81af1b0438092808143005c8f680838076020c05080dd02be087c2198ff681431b049188700810704b487c8057002d01ae37b84ea80af11942a540538b16131a027c04f007900ee029803b0002005c01b8c8701c633e46764053802e000401e83df0b32166c2cf8053291200dc025804d190e038c67691230b5630f489f88fc80a700f400b9303021a013e1ef804e80771b2408f8114806f00dc2cf859d21b1005e63d80e700a6005c8ff886719f234cc65e80e71a6a136401e83d301be323c0008ced01ba1b043188039230a056c669821f020a06e40f6803b01fd005e0298c7b01ce037c06e843300ae057c67c8c8f008e020c05084a3056e05d403580170776035c9d980d4856f1b0436484f722d505d631886290c0a1aa2050c03d19f231ec07380df191e020c69983d3197a016c23684dd07ee496c3f0845101421da469b91530982329a02bc0011a09014e63d80e701be000401e83df0c7218a42cd805300ae162c4338585196e321c6768cfb19fe16aca4784dd08a244fc2358b6680af1b04364858b190e020c27b40538d821b242788c7b01ce037c000803d07be1b244338057056e014c0ba8cb6856f00f42cd8cfd192a34d42c485ab291e33c46b787d508a22d9a02bc03d07be18e4314846b0b123412029c57901ce037c000805700b600f415b8c8719da33ec2d5948f07a6136489f805307f50ade01e83df0d9205d62c484c6825b00f41ef920e8197135c08281d323f501a60ad821e80771cec1d98308807348bc01e400180b600f407280e100d2000462e85ab291e31e4634808318e20f4c2df803918c200ec63181050376032c1fd91812405032e04184dd18e100ee01e808318e20f4c8c28c5f038e1374958881c8073039400080690b5631e40708c5d291e31a40418c710b7e00ec0239215007100ee01e85990b3600ec0ba88fa80730004072806901c23174a478c690b5631e40418c710b7e011c01e86c10d9218ec2cc859b18c604b401c8155019631b41b589f9069e31bc0fa8f5309da30dc0e0827b149e05d62d18c66819704b401c8c810002039403480e118ba523c63485ab18f2020c63885bf007a0adc63385a3077e318c36086310c7616642cd8c6f1f1e06fc4fc8a4f01961cec6ad8b06825b1b8403440ff80ae016c18f400181c2000464d408388ea0212000c001260600f41ef80471f72013e36484cc8003011c01b80871f2601a4a4785ab0b3e1664891804f01ba0e5c0008fd701ae0b3c1b68083010a04d407f803d0b3632d465c8cbb197e4f7411083d3231a27e43cf879c810b166c2ce92e8810701a404380dd0002035c1678397008e00dc7c980ff291e16ac2cf85992246015c02c8cc51a5a338c68b8c81195e062c08c87670e9e4b02000c397008e00dc0438f9301fe01a4a4785ab0b3e1664891804f00ae016c02c80dd007a00d436086310b1e11b423a812d1ad633146968ce31a2e316c1e98c8105ca07041108caf0e7635740c583090e5a1cbc08c87670eda1f7c3bf873d0f2e)) (q (ReplayFast.packedGroup 6 0x20cc3e08741209652a44ea86cd18522d226c3c0e501c2361a7c2c6470d9a3e121f8ce0d1d3e39241f88e88a063412c3689030a1d31a3c9b840938532024c17b4425809a10948d350df8292082286cc5a10775433e07180e71b09428e0808128881b428c20683db87b613325a1c0411685432e73d81c31c51431e060875b27e541be72c906f1cf542fe0a4942d18a942de0eb808102e50d162118344a16303dc25250a5a2e647bc21984ca9a130414684508b80225162840c8af062e015283bc5570a9a268a837c52109a2327a836c42909ca419e0ac8520a0bf1afc19e50598656448c15c8023254510ae36386bf086e10ac27650538d8e1afc0ab815f09e140fe2a9946ea07732ac7fd40b5857202d2131cecd04c63b5a05fc209200e02fa81cc26b23421ecc3da87730ca248a40925035828251949155027a19e00b2812c923014627623dfc635034a1efa80ed1dd073e464272ec1950332364231ad03f0c6937b672e8e7f038637e26f5cded03aa06fc0e88dea9bdb1af40de81bb1bd90036169800ca03313843655017831a062c6cd4b0788de2c1a396d01703ae1cb280bcdf303ba396a809c26b04de3af239ec73d1b8140462a8898687d70fac016500b906a4d3a802ceb5036236f2801ceb5032e390a57ac59b15e9149614385248c2f195430b4c37895e14142654807821a4442402c047186d13fe21182730dee13fa3e8c541100e20143e8877f07c2003c0b94ffb971e4cba353c0f7085a4a822e5c151200916c607e86a7086a127a1ebc2270b96012c21885b11eba4f8c65783d69fef040493a4e3580e64f4a6d6ce351cfe067c6d64d39870e34e27f9c12320a206ec0e18dfa9fd705a44fd4fe58ba628027eecb291e7d3f5e3958fa31ea53ef62c9866f1add3d4e7a98aa49f6f26242b189969f572b9c2b18af29f473e8c2a88557152d3e8e557854d15453e6660b854d17e13e4e97684ca9c7f064c0c68e3e9f1f164c6b74161842a05827b8c0ef234d355e7218e391b36355c7174f3f9dde3cfc5268be10aca300a7b6c04900960ce27b4d1d303fe07e407691a69eb71ffc3f484549eab012c13c91a6921315e44844f538ac62a627a7c4890906469a7a0c62d0c4e011c02684789e7f3cfc9d08a349e7f15ac9d84f3ba4c615ac2b989789e4f158c2b389769a731c9c79886290dce34e2153c2a70b462752372c07100ee0c920c2c6e5030935be1b88d6e9ddf3bbc2af85590aa62f52777ceef148215345194eef8aae15445124e6583be39826dfc035006600bc6df4d9da3c2157c2ad85571425322e80c8c8a921324242a8855f1429006693f8019030d322e8088c8b1805363e05186571e4d35be14386570c4917ae2d184210bd52ae659f854d16612a9e10a821723512a6e89a8f5d065d27565948ab9154e15ac2a8856315362752558c28907220d5a54dcab1109a2a6a45ac6cb098e0f7c01e44d38db2208440690e90b82134c37c4367834236f20bdc17b06cd202e367880b1169358e3868f709abb4d344324d5b80ea42fa12acbbf077219042238255263d0a5612d82949aaf06341a74d03805e039c7e54be396ee2dac2268be30a7e340a382c95d06e626da006c26322de1d7c05f800b001a1c12638c1c502550ede1db90c6880f037c9b58c70852b1a34694840701a20ee417e8299052a00b409a93689a9f0f246a3c27b0655350e213847525e9270e0b489c29a731c4438184b90d950d5635d83549a6f054c9274c5b82d214dc62d4d35887a2c042998f6c9a3708e47d14a4984ea4db241ec57f1dc11a8e095869f9e7e4a4a2fbc2530bee346a288c43509490966378868d26e23e9420590f304b209e45248d330d8e12d42248479086a03c404891a7107a1a7c28886630d4534ce8798fa504f2096420586f10d1a4dc427693e7027205642238c3708f1292609d8a49096a13da693c3b90276440a692c217042a469a691c3012691110e386942887bb110c1ee4d21995a0f7268ed1bf199e3cea68bc5332201115e32984569a2b03dc24f4d139b46376426c8dd49a2302240bf4d0f885a127a22bc02f006a10f429984568ccb0dd442e431b8cca0a441bf9353048229cc18d4d0983a2051465192411ea9340e5bb853b180105d681d8174990340ec6404c37a07630da67fd03b242933ee81d9076957f40ec55f461fa076187a59bd03b166d33d681d92bc99df40ec9fe4ceda076437a204d03b081133ae81d938099bf40ec7a74cd7a076402a669d03b1fe5186e81d861a99a340ec7de4ccfa07642c2569d03b15a5332e81d912a896b40ec25a4cbfa076420265ed03b20dd0c6681d8318997740ec80e4cb9a0763fea65ad03b1fc9111e81d8446995f40ec7cc4cada0763eda016d03b005932ae38a81829687051c5a14ca9873605fa225c0970895329e3688f40994b40ec2198fdc994705140924c6599d212bc6324c61821a3182614c655185108960728224869f04141a74c9781ca4b6a64ac0451945323e366946c991b1914a0f4c8b8af2404a643c70d26e50fc60c583f098f31c5485b4079886a01e263ac15720bd151e32a85468a7714c429d49098e562422639c6cd288925c607889708eb310643ac44db85c2136a130c26125811bb6376948298e3037ca194c6f83ca475a636c3a3062609441794c6b851a4cfa384c70926e931a601a927698cf) (ReplayFast.packedGroup 6 0xb5415183068d3f11041bc869e889344bc6c384c3064e36fc086800708da06e40fe835f030e01ec224869f0a7235ec6bc8e791d6a389c7798ee31e2e0c340a180c104de138c3af874b08323c7234fc4c31c7a3f3c27184788aef141c810846d0a0a142425781b90d2e13442bb81e327ce1a7c29c91ad0c12372c72c8ddf035a41ba2bbc507204213e409d8c351b0e11b42578163037213440fe8abd0d3e3f5c1c6835f04121e2c3a8857d06b215dc893838d116e21843e083a912d646b44d2496b86de2b744b58ab11665408628286972042085c2515021a25e0e940fe430781c6031481083068d3f377472b8e271cf21a7c40e512f83e20f3a05fceb5017e3b8a820ce6b193e3922808c0f11fd1378e0f38f769b0b36140d68de29fe33fc480889850aa225e2808c54f0ab6268a7f8c9af12f6159c4cb4de981d237a27ebce431c0e36f48aa8e689bd309bc6f4437f81124d0c1bf81869f03395c75a90031c563a627acc6c10d7e0ad615a87949e4f22ac7aa91349c972adc1808b049027013c8f791e1099a1b1c15a45a9902616a2720cfd71f462ada71ec10d09862ddc0c3830d012e18ac2354e3785d23d62623cc471e4e25e42b68986988f26544d1856113092dfe7f8912f188e309a5bdcb7b16fd38ce99c8e330ace158c5cf4e33975a15b45e8462f9efe3e0434d45b596f22dac2b18b6485eb189c31782f4847b08f42da4e319c6226bc83b89949c633edc83b9010994338f46508e311c82063c71b4e319c6606747184ca19c7a41040d08ca09c7b47b471e8e331c9547b68208ea303163a326c4c0e101ca3622670d1ed031e06a467051ed9aa2064466a51e9a61636428f0c04f08ce11843ca84cd0d8e49ba8c5c44925992cce599853316893a166f28d8b032637ea6fecdfd05a63a1273dce7b1d06074c7344e7b8382462a61fcc3f1d6a37740c68e98970b3adc7728e7b1d363c7c0748ba496ff2e145bf51d7821a061a8dfc437266a1822429c43710a546a60e581c71be145be72d8e9ea2b345648b78e42a2b3068c8ac51a181ca029a61acc352721410e73481dd1c0d21de43b8ea6a02f410c7edd0171fb638e2717cda3033e38ba828c6470c9225ca75dc26b04ca3aea3d7c19f0f5d361e8288d86a33f06940d08d9aa333161424d40bf817e39e28c8c421083a3c4a8c5c1c71cc1461674c8e57032637728c0d1bb030545f6101917d1bbd432e8658eb6a2fb067c72c516f835239328acc1af1d4d453e07080e51b192b765818af30a662b728a3c19f1b81433e5278f251d36064475b5041835e38cc0cb8e7ca00741048018e57032238e284dc18b03423a3a15ac66b056a190a0bbc1770445414607490cea083400c0c581a31d31400e8018e829aaf355c7f99040a04f064c0ca8dcc9b97372c4da4ff39aae062c7edc19f1b61124e6ef8e591d6e124c74d4fcf8c4e501a7e3cf5506710036071800c941f283c29f8a0f0a6a28fa783d0fb0a953ace75a8f09031e3a626dccbe31b723a8a752c06700c61482733c91b123214b448942c381660b0c93740bf8286377405f8e268e5b0af49a541bb8e5a06ec6ff81c31cc1036e83e80da9cbb10cc2524c4b9f9e05ca0ddc1bd037637c23dfcc350f7d20964128ff3189641423dfc7bf1d69396e724818b1d1114e629d85389c67068c0d481911c65376e2f289229b93399c0ed8e049b573f6c8dc400d828a00325f1cbe31b5637240c68e8c9b4b06740d88da497c7063c0d48be2941f283c29b8a069b97307c29e8c3a9b5f136c19c4d999cb637925bbc6290c7211aa1f5ccaf07d634820bdd1dd02f6409a29ccb770a72265a650c1951d0120967f98e5e8f7f209471b818d1b3118d63df86351cba4e1c7184c6380ee45f238ec14f18d1160e61d8c1f0c8e160c38e4c5f9942317c0c58c628407080c5274dab834e06446d54be3834a36ba29dc53b17c536e66dc81991d010b2e314863b059536ee89983389b27364c6dd8dcb0352376a6ddc1a5034e3c1a6c9cdbb1d4a06c47594d919b263f1c84d8d91036239026c9cd93034a06840d48d989b274d640d181a71b25426e0d793551b713f1e6da93551c792dee2f285e116f526d634b89b4957b325c55e49b5a41a26d2214c4290825080e1018c1e9ec7062c7154e63811249c272dc19f0346362a71dc67124b138b67b691f1234d3486690802c9c57437c6f5cf63230531360a59206988b191c325940e987731146268c3a9bd3053c9474d97886e3f1a018c031006a00bc6cb4abd9cc638ac0a28e3a94b7179455e400588a20012529c2250f19293e52d8a530bc2293a52aca4314aa294c51b8a4f0a5e2fb235ecde90d79296e2f28a5a8d7b1af46f58df303b6396a64bc1491c5900260e38c96800b0024002909a817f01f40e18f61017e1e3418091f8a13700d43a5875708a249f4007909aa28701f4017874b22861d5c18080a4800b1d5c002514394521d6c8a35133809609dc8d3512b9c1a3a240e78e6a847f109411f83ba9b534a4c8968da8868b09cc1a24c1f983e0d62731c14b029205047314f719a8234f43654f4d808e3dc26f6c04b234d37a66f58ded039207146f44f45820a4a62700c1d31e890ca613d83289b67111c7a64d879b0e380406f8db28a83148c2a04115995a133408a83ea9c5b053c0a18e2c983f178460f510b84f60cba614c6470d3a))) (q (q (ReplayFast.packedGroup 6 0xc1443d836f09a21d548368203060f139c7334203a0f2113427c8203060e17447ed8f3c8eab1a5c21980bf0a0e45cc260844d0a9212fc1828d8709a206ec3aa42038406124a3aac209157a1d5243dc36f09f211b4879820310f6124c86584e72301080e10189b4860b41e4226869709a2404423a90f3060a45f480c4b8589c611cc9c44209841239a255ecfdb0412367a43dc73b1d6d1e8e7fb87658ee61e2c62a4757a4be4b3c0ff4753a376044a3a4d41714cd0c1e7578e0708de0c1a182c697202211b418340ab833e31549ff878d060a02aa018c2490062370476f8edd0ea63832124cddf1e3e3c643a98e28806300c48c8827104921d240a48d9b1ca2379c3a9c75900fa1d940604749800e1d2c7a8873f0ebe1f7c06087591c3909260038e531baa0924711814922851cee6ef8e59284638a21f1d19104e203a4022803122ca1cfc3a3878f0eae1f7c3cd83e31ba239440cf8753014e15747a843e387a6459c1fd42499ca6067c6ea420990f601046de8e431d6e3a7c7568141103a09c40738c12815339246e0819f208100460748143089a1a5c8b980111bbe39640cf8208802303a40a180410d2e45cc22e8031089a09c439d8abd1b36394421087490e8e1cfc3d18fff0f361dcc093800b0022004c054925307c60a841808e450bb63d741248e46957b050c020881d033e1de49618dd08e7703a40a1869722e6113422e873b0412366a39dc27101d2050c40e873b0ee610843c58f611ba11d5655e8755028608261048b6f8f161e343b98fff24f2049a56ece5d01e207da3aace61192e1d5255ecda3157a36c23aac75504452af60a1810510270c7c0934281820a2dba0bbcadd199a076467b411582ee3d8205fc0bf007a0f7c08a86970866141c140881316ee4be2140c6971af234149e6857d096d02fe08a8ba1017e0a0421b85070d2e03dc8f791712162119c48ec4370a12376a3d8d1a9208516ee85e83ce817f0a0428381150d2e45a425780bf09ce46043d88ffb098618ac19385ba8f6342648d68e5d0a7203745c28f80817f1a5c08a8507050212bc8b49099017e51d461f8e7b124a246c48c852f1af61ec455e4477a1462af205fd099235a02fa140c115050211dc409c0f3172d11de28384770502045483685050d2e0dbc27c84d1102647bc8b890b108da43cc2269079060e478448e8de3170a43846e5907488ef0a0425785050a0e045434b84f9102603dc8b890b108ee43cc83c8c0d268642f48598182981b06ec8678c0c9abf35ec6e58d7e94ab339c0ec8d5e923b29545278f1f1d363c9492d85231fae28fa140c2810a12045448e900d187e40ec61a491d8a1204548068507050241b408a86972326406448e8ffb098647b46bd50198d2e13e4808903321e6428c606491d850204546c3891d217a458c62e8abc923b139c48e8e679bc6406248ece671f011ec6375830c85030a04284811520190ade6d88da303a2373a140c11528ea1a5c4098507022a247426182811e2e3c9475a8e791dc6377474c842104e21ec2140c4c30a0e14e483c8281061a138c3778dcb187e0ada48ec5090a0a400c73d80bf20f22472409c4af2132406c8c983bb09c6204c26651ed850214e28f0c10f2221464e80d849b232639726edd1bf1eaa3e9248ec91d1bb641ba05fc4330d2e42c472e8c3501e214e405f51698c1243c48b482791f49464e39180f117fd449e37587132031428e81f90a1935e15ac4cb503f8aa6157c4d14c0d924624947338c0c8407080c2c14c0d97da247a484cc0d272624245114e679232246c733852f203624921adc0e106b540c63669136a0431c349c24fd78c9a40c204bc097030d31c60a18c709a47192c6914b6f82862dba514c03f1451222e2b3888a844b067c112418983de062271bc0911c6d3f3e0a091929eb305048514a7582b629d267fc04719fd252e020894a9e8f0e4c85046078cde181a204c6ef08113cf649389150ab6246a71ecedb03b23a226f1cd070382339a5c2ceb503823a62599c35f079d2b760e081cd19b12af648c89270aa2246a529c1cb1bf525ae9c98909207d18f64d391a6856b49bc15a43079d5e496c7564229986a26d46ef8eb71cb2294c62a40bf9b0e02fa08ac697022a12bc282830701e608a40f48477a50e021c22d917108ee11d47ac84f6860f0454183863c90271c44a4c830c8c7b1414257869701ee42c422d91710c7a021c23b84751eb213dc3a8c1f5079d18f60fb84e709ca18f423c863123951a7e80d83890171117e1d281fa822b045418386970866117c97c8e5d0936018407881f709ce042c2728cbd061a18f6319863d08f1117e08a84af09862ddc1408f3c856f3adc5c2857d1e490a06315863d08d5045618386971fea0f0410b8114845304ec18382b71fe9045602785070a0a14242578449094a46b48e991a71e8e11d40f480cd24ba4f9c35f86ff0c12045422f8471045608a4140462d936a41ba224c43306ff03ec2514307860e07940f983ce860f0c1c224810d06fd11266f18449060e141434b90b10d2e110407b91ef10261bfc239912f24b915de0868379030d112634b850522e20c1e18387112036426439186270c5218b42bb8479089115de25784e307760c342664449860e406c34b849a860f06e4810846d0aee0c9c22481e70d3e14e47138ef31dc637747878ec704de) (ReplayFast.packedGroup 6 0x228a03dc07b28e23cfa103ca4b0a6e28d20fac291276901ee2f5807b1e7e322c39e900f1c620dd422f80d11912081c7818e8d02d22f2460184d7072239b40fa8ef6840f1cf4718900f06ea081c642407b8bd6216c0c181b919161cf48078e3108da0dd469e8abd1e063a8c0a8807b1622061a55ed00f1c8219547188375191614e43a984410c2a3eac14a8bbe80f701ec044808f1c262af40609007042134f62f5873d1c62403c1ba8183040e3c2267bcb89186532267d58b04840f322c871873d1c62403c1ba875319123eac1038b88999302248eb4cbd820247ea64bcd9d17c229342b78bb894db179453647558eaa131a609d00722592ad66098a7f956a0ddc1ba8a7e956b2ad41b88b448ba317446e48ea8990b497c5f18c848ea71d4c61c4c8988fe14e2642cdb5033639f211bc2370655317e0d38ea698534f0c1954c13935a4b5c4984c0d86ea18525c2c6d917c12c46086832c95bb1b9c96a4ad785720f1a56ac0f7263242b48ae4ab99e4239e426c8f1c8feb1fd455c4abd81ca03846c54449890a1122542c6c3098d217e1c8885e926b257c4e283731269287680281a5035237724f5d1591d6a068472b49db8c8e192c49c49478c2e24b249ec0f722a101c6038942487c7276c1c98a84817f0f8c05f491d84f6469a483c0e1218d0d160a9834491fb50fc7a1487ba8ee0caa1cad23507260e5449e485390a627fc1ca8ad690a70e4c4f5475590b647d22f5c75510a5125624a848f234d09b613685ea851f0a3c01648539d6a15fc79047af9c824c649b28e308ec711fc64547558af615f47584753980614dc4d7473d8fea2d1a39dc63b19f63e32390c47f0a9519b66cc8e048c5b2de429a8c028b07196c39143e38b060e4c1f145d5873e07e206ac0f101a917462e881c50386385a2e8ce71039237ba114c55f045116de7b68cb48b0727ec1c889e88927124c2a9855d1755124e51d854f1439122e0fe835f03ed112624591a687c70e5456a42298aa228ea05fcb5314ca0e3c58840a99ac223f2008c011017e16642cd869706de0f1428693cd015252646e58d78815314ac34b859b0a1a214c27c843322e645dc260901b0b32166c2e889070151081e32386148313191c7c3872e81bb191c977872e817f14240088433017e0efc07e8dba817f004434b843322ee406c00881590092329427384e50baa186c21984e1017e50c434b88c120660f148bb844d01ba081c61a8507235a428c11440dd802205640248ca504f6139c27285d50c3610cc18c80bf09c250c40b1869711820f148bb844108da113417f836f09f214ac231845d098216dc06e80a9237646040c481b908f21cec3368c29187503760ac804909ce1f9205fc0dd017e1a5c008843311820efc1e2844902ba0f8a224c0110866037407e913300220efc19c43e3a066400c0fc8476840f139c186850720f2357a06ec01108660efc07e81592266139c19d40bf8d2e004421991770a921a5c008843322ee117423191730a5623041e2844d01fa0dbc27c8507095e142426091331bb6124c7d290790b06307c4da82071fe61c8406e40ab83ae380a018c1f5197900461c380bf00221b04018843309821a5c8b9803d0b32166c295836f09f218b40558d7d18f610bc21083e30e02160a1f1ccc7231232c2055c697086645cc01e8035097e18c431c84d1294a33fc8d28479089a112469e8d7d18f634146588d6d000e10840a483e3015518b634b8011086602fc8b985990b3614ac1b784f90a0e13042e88c5f0b064f322e8c5990b361a5c4da93cc80631a5c05f8011097e18a42cd8507237d00460188ba1002210dc018815f042e3d541e08fac8b773b4416882d51c150c1676b8e6b206a39220edc7bb0ec5074639e8e48839f073c0ed81d103aa37c20edcdff03b639820e7ce191ce6073c748403180623fd42dd40318d2e004421b80bf22e600c434b8507002202fc18283870a950c168b484bf0a1210dc26086630ba246fc1828d87214e355c7f840318d2e141c00884af017e18b421b8031094a466469989468063449c34b9169097e198c018848112391c8663e8ce71a0e378c65980e5032638aa316c13b2939174625f916908c6476c402449b81e239721fdc3d308320fea183d1471c910c167d284811ea909260c587ae8413080c66681d71911080e0e081cb190900c61838908802302fc295869706de13e42688507086612bc28484bf0022080422492f9201a11b4879844d08c641e42a483c10b0635fc78c925b1e3e1394271847308ea07fc97e8752802302fc008854b0e2212bc01880dd89ce1b2a018c0bf0406004434b854b0e421c4424d846d1cba03c406e81b9097e10cc260917309a22b740fe835f170a00c410440a98b063ada008c203037202fc25f84af0866130434b917309a241e405486ef027608240088cc90d95004634b843322e60042054c0bf0a0e142425f820320f206e4268813b0866130434b9173041218b47178011802202a2101c0bf0a0e10cc34b91730406397424d80dd01e211b487983050492174485e8c5c8ba30c1c73d4249817e12fc28484c1149e134475b824922fa13948374305897e425c2a54203817e12fc25785070866130434b91730a56113483c8549060a21ec10191810dd6139c3d88908840702fc29585070d2e10cc8b984c1095e113483c8549097e)) (q (ReplayFast.packedGroup 6 0x4d3a1b2c3b106ca0aba1d8c2af0bea0ec45ed8bdf15320ddc5e4872f10ae1ea433d839d15cd19ee5ef8a9906ee2f6c154822f29250ec65c482af073a0abc2fa8ceb076219ec1d8836f21da353c1e48217064919ee80786dd0e2a0de48548f6d199e347457a8b7f06b1188678284d71cdd17d68da82ae86630a5412a42af855e1cf217dc22f1e6d0abe17d9427055d0b0e85d84c506610abe2fa835905f60abc5f08c330586300c2548387206e2de41c187ff0ffa1ea43248387065608bc310948d156d18861c391af184e179440544398e1e1882157c2fb1f360bec1c3832d206e17d438884bd15ea0abc1b890f91ea50abe17d8387065608bc1ac88690cf63d4c3498c8b164e0a1c387867115120abc2b18bd91f1e2d92157c67116d62fec15785930bc21e9c3d28821104e170421c83f310551a4e67b8fab07224e7c9d282a88cf70e948d784690c123be41c88fab21c6322a33cc46928f517fe25493e88beb34e417d45f3863a2002250c6c10bfd0bee17d873c875b1b74825885710aa208c4068b4685f70bec49e83ad17be128461c88f70ada11245db44a198721b7447b8b0307224e7c432882309420dbc53f832d21d646ac8d7812106b2518c11d8c25042e469c2f98c2d28fe12145db45f38de217d421392ca89432c0c1c886dd273e21843e08ab102d230021d6c4a10be630bc5f08375127a0eb41ac867b135e309c5c288571046164c5da91af17722adc33c882f26ae176434949afa096215c411947f176a2ee233dc4a10be630bc582867b05120eb41ac859306ea24f44d78c27235e2e1455b88570caa2fe45dc8c030c4a2a925fccc87180526be3668be10dbe412c2ee885710aa208c40689af28f12e165c28358976b23e42244b858ea644222f9c4a117c224f417d85f306b21b341618c03095234d46458aa588fe16d2250c3a5154a24f46458f6d0893034463684a108912a961d68aa4968f17744d79468954b2a941c88faa954b0d6436683751f56185430b82890ca6193462d8aa516d629cc5fc4b418bc23e1249ec3a5075a0d6449e8b47187230cc366864706ea1c6442b880f168230bc5a2c5e128352d065a0893d191623e414a4b41927a30e41d683590d9a2d1c1ba8c330c8e1c644278f4b160a1bc414486750e1e23e416193ad0d72209c4d5833b1806322c21e825316f2120423d91a6927b24f4593cbb517b524f649e83ad06b221a45c28b27168a27e432385e117c60dbc53f91af10022d0417f880b20152f8e36694a910ae2154411880d102d2e167fe893d075a0d6443486cd0c8e0dd438c8857101e2e145ec85e128212e161ba8b7f8d9a191c38c8855101a215c411856317f6205e2f08817135f135437c493d99ee1cf47fe83750c8e18549988c888d2741e45bc45d5a952160e42b880f28210eb637382fb0e050d9e2b08bb8852f1a4c14b42fb85f60eb48b182fb9c620d9c17d87250ba90bee5df8c1f05f624f41df858302b207e249ecbbf1fe921163668845221121a636a8b848b073a946318ca485f70d9c2c1872505f5160e1b38c1f18c62efc17d87110b06196c7d084b9074a0f3c6458687062e4c4c9e7810f10d20ce234fc6cd095234d22eac2fb183e2efc34f8d9485f7307c17d85d5259e1a7c5df8d988d3f0d9c3b1854a8bab0d9c5df831d1fe90d9e1b38fb7135d0d9e60f85d505f62efc34f836f206e0d9c49e86691b722f8c6d2493d8baa307c34f836f06ce40dc17d8bbf098218d487d80b886cf307c2ea869f06de40dc17d8c63177e45441b3871125c2364487884bb1b262bd42344367983e0bec2ea869f06de40dc8a88bbf09820d9a34fcc1f0baa0bec5df893d20362dfc61084c1202e0bec34f4b7f987e19a63918669017124f62ea8c1f05f6406c8a890f9203616d472080a3070e37322eace310baa2efc49e836f28e117565bf8bbf183e24f4631839f0baa07ec0ac880496ff24f460f8ea519f62efc1ac82fb19ee403c36694a910aa20346c38b7f1b33526c61a4b7f89f2152c25c91bb0da61be487b85d920f22dfa6c3d1b5259d24f649e8bbf06de518a49ecc1f177e361c49e8d95a936400a49ecbbf183e361ca4d893d1869361e5df8c1f19161304295843322e614840ac8d8707524eea6c3d00f19ee361c644838d0cea0f3c17f80dc86cf4f940d583669b0f0e947bd4d5f85fe3de47254d579c9a3a9c0c58e8e9a7b418474f4bc9979214dc5ef4c5f9b9a317c7844d099b5a38fc6db818b1b2932169cf8f33156127ae8ac89eb1e11307e1d28c1e98433a3c753909b032239342608f08927b24f423291ef1cc6133260fc51b11562efc60f933b0c35307e1e78bbf874a03ec940815f0dce1ebc89a4bb38c62219c23c4b1184a649ca55ecbb317b615845fe446986b2307c61042c3980605a45a342b5856a0b0c05c42b588d20ad2559cf0f1cf23bcc7718d091d310f6ea20884307b51ebe8498f550e0106f60de914a8eab09941378eca8c5b453c06f8e068bff1b2445a406d80ea01b425145fd8bfe17f48d3445f8afe3a0a218c4311ea90a7e11582db053d0a464b880252571075608192c924a901ee7418e0703aa3aaa038c5eb00f63cfc038839f25bd01c67188d3906b240dc8af93190b6a390405192e116fe3cfc9e2873d06e21ebc6da8dc70c5a14d45f18b8917921d542f284d51566364c6e2832b00e2) (ReplayFast.packedGroup 6 0x864876405180a21cdc15543ad8c9617fc29a843d01463d6a1c1c43d1ade0dc4129425587060952168c169087a14d499482538d5a10e2028c05126420b441298b59165e158c59e425380a24c8412943819d4e37340c68e8e862b377478481ab1cad094e155805105a2094a15dcc3b18810ac637185f916210a5636184ca84ab0ee4068933b03f609540fe425384a608641d4933327764ceca1a885b021e111c14a943c84a711f485783ad0512094c10c8315090e0e9427a81690562315c5fb8c51172619d432484a90b2614d41c042b196162fa41c8816905123df443087fb0f82270c42f83570d760dbc9f483c706562e2c547824105620aec3d58b8089eb307460a8c0f11f62dc41c886490bc218bc17f83010ea50eb658b8aef0ac62bf218acbf318b2158c60c42d180a24c8416843138d9a1be2168c05105a2121c15542d18626014415590af05a22d4c5ab86cd0c8e0aac59f85370e2e215c4118b310db2094c4fc866f0bc22fb426a85c085a30b4418a43838de20e0a18acb2b0ac62ce2168c67104a627e42da8315159a2cb459286cd0bc214dc27a82d1226d0c561d683770a8e16dc3668563187a0c522dbcb3b150614dc8d790b51691151e36d885710aa208c406856316761b3440b43ad8db62f8c2b18b3a862b11f458c431380a20eb418a8312875b0aac129805086270e94155821906ea16d41d6831317ea2fc45f58af117aa1b3433785e1051214dc7c28c5b05a30b446394313862602dc60b86cd095205a469a836788fa2e32189c37506262c3458a8aff0cde1b7c2f086cd0a6e52a45f6885709aa512a189c64706ea0a242a386cd2952215c4278823101e1fe47a585b7062620dc1b3847d170d16de60885e10e1e3eea2a3c6750512191c1ba8c1b189e164c312847d1721147e2f08698875b0eb42a38aeb179e147c05b454786ea191c30a8aed15d218042f08582875b0dd42b18547016e302c57c86cd075a185c31145478c8e18542a345b5874a086499d93332776095642d810f04a9151e36e8af717c62bea129c6f1074a086499d833b1356094c7a7451d848a44d21c1d0e905290c4e1ba8537095205a430c835680a301449c7805105564fe480082ab00a214741898383167e2cc42b08b2287070e0c2b187e2870716d4592431386ea0c4c2db853702d20e0c5788ba317ea10fc3668439212212445b444398d6e1acc35c84390a510e0e2b0853706ea2f143668383194e151c5dd82cd15290e0e2548169109e1fe41c1849116c116de18985f30a7e16da2f9cc1b17622bfc340828906ea442442b87a90c3a30241d2821915fe0a2416683cf155e0bfc2f980f50a862dca30ec5910e1216de2488b7286270c4c2b38563173e2b8428fc6cd05120e4462d43138a3e15b4572861706262a5a28fc37515c60e4430b83a515220e1477d451d8556014410c90eb1fea0e9428f851d0b6d17ce10c83a5267617ca301cf75221117d62ec88aa8be716342898517196a413a258c6d5273d0c4e1d285f280a345ec155861d09620c4c5f88bf716622e8c5f58e3b06ea17545fa8bd50a6e05a428a8647087e164c3978857109e206c3f4880f28061fe45518529094e1abc0288b690a86131c1ef83ef236e2f92028cc670d320f7c2ec85db00a22f922eac6470cf50c4e7f384b10c3a0aac18987fd0bea1ffc1ba85d50ace180c5e845d58c8e17545cf46038c8e175636685e10ba90c4e3fe87ff06ea191c30a83130f4917d65e68567173512c62fa86930bea1874155873d0c060dd485787a71002191c2b084b1183520062b08c108f4f191c71d8bbd178a19ee36685e11f5e1c622facfe70c3a0c5433d85f506ea158c2b686dd175a2f8c5d44315a15e0aaa189c3b90dce08647fa8f6d06260c5465d87028c3b0aac30e90650f4e2fc45fb8b3117462f54323867306ea14dc0b4843f215e2fd48848857109e203c3fc8f4b0a520d5435b838d190e20649d58af08f4f3f9c3d387ff979e159c5ce47a78f4e1ff659287e38ace2c7a3d3c64706ea18543d2825b07723ce23d2cae10ace2b9230ec2ab074a18723cfc3df155e30243b1c5d900a11d4e55683c68c3b18747f38693978e158460e461da15e1874301861d0d261cf65e18561182d1a4e1ba85bd0c8e1a4c2b088f118361bc419d86cd13564dfc129871910ae21543f4880f0e7a14fc66f8b728e1f348c387473d8e7a30248d78aaf1f16348c5848b728e7b191c2f2880b191e1c3e1c28aae8d2723645e28bb10de20cec36684a902d234d44d5825319be2d8230ec5f50c3a19ee2b1856d1755188e55491af180d18761ba86470c2a158c2b6933115c5180e5918561167d17d62b185b58ada2c82258d3ef0fc60e2a1c0c43d1ac50aae8bd82aa86ab0d5431143678b860b449a742af87223212155ce31055e0df415788ed055e0aac5f083810bea1d4c3b18163180630e455b83770caa30cc397836710ae213c6af880f0ff21e7c30e869c87030abc1be8380876312c486042ab85560abc7d082ab0ec60e062fa8e410a9614e42da836581464c646ee42ab964e0d9415783b107020ed41cf944902fa40dc1c08f35050640743858a891ea6180c2b188dd15ce2d9489e8cad060210f438a949315ea08bc5ec93610555180e54483811e6a0a0c69c835911d62bcc5b58cad0602028c38a949315ea08bc5fd82ab0c06))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c6bc4031825a005e03c86c10d92005c03380570062161c5ba916a80af005c02b81748063005ca5180791022013402580490b3600c2054c04b0b32167c89180a882eb01e4408804d0096012436086c90b32166c5ba8ea519e2239446e88df11c21774919913e80af01e400b8811009a012c02486c10d92166c5ba8585006333c42eb401780ae00c400b80790b3218a42cd817504d20a9c15287fb02b61cec2798f3123fa0c246a9854b06b212549e689bd057615441ba8b3a854f015c1e282a584d205d400b807923fa1c8c1ac42698b56015a0bac4c10061015e02b862921c9015e018805702ea0b1c31d862905921b0431886c90d523dc46be8c7b1aa60a941344175806201e42cd85990c12005c36086310e66130439092eb191500c615386291e6200c41e28174854f0b2c02b81750062516c1e282a685971434018c62921ca05d400b8057059601e401e80350d8218c436486290e6600c435483091ee232c46be8c7b1a96108421784b701ce064c0a5855f0ab6155c6728f9f1a5e010c3a58fcb0ebe1de4949881d193633fc66342df8bba301a0bac2df0d8a05d4286945b054d05d616f850d262605d2391cd050afe35ca362d49121f2015a286c0790f49128603c920485bf0cb416580170e5a30c401842cb80f2269c7c44057802e015a134c0790b32166c4ea943f14b62aea01cc9f912660dcc4df403180f218c431486a9242d005e00b80390062125c65a815519f100c60188039002e16ac2c285890af2166c2cf91fd07960b7c286826923fe4bac0aa8d471e9d09a62d5807910ce09a439a8cf1141a1ee46b840318a8a00c2134c079265e0ee490b4031802e16ac2c2807923fa0dbc17f86310d821ccc2958031090e4bac7194031861201e42cc859b016e19c46be80dd0575005e2c483d10b1200e413483cf059616143148487010a1ff431886a925d615e400b835f074a060a00bc01700624cba165c03904d2162424c849128a602e2134c58907a201e42cd85990c12162413482c7864e0b1a134c3d1070a524201cc585007105d603c88fb242d005e36486c109e2287400b803d006a166c2ce8327254e09a49008cf10e7e1d343b98cfd19820a0466e40799ff20b2c03c858b02be05d203cc6c509420b2c03c815f0b1205d680680fb0e461b0431c87e5079205d40f68fe920ba2eca03cd06b00f201cc13c82cb0b122144806472385964aec0af843301f60f04793450d8a1a09cc1338d1e8a1b35241328d2c85973fe495d851b0e461b0438092bb086e1432054c03d07be16642cd90b901510a9e165803d0b32354c6be8c7b054e3462391c3d10d822a2495d850711fe1c8c226859b0b3a510419382691ada341401e8035000249dc0a78d4a8e472a44314872314fe14e46bc8a91a576130447f4a898b561c0247fc6c10e02521c19742c78c7618a4163803d07be166447f472d8c621b24852846529221cb49ae47359522523c39a47fd8ffa00f2134ca891a1609a46864a1d97322872548c045007e324a018c13500612a3e13e832a941b00f420f86c10d9213c400b8a0d10ce33c2506c03d006a44140a88a0c9513342c698450d996a143253fc515257529ee50985671449287667e8a0d828e32da4fec10f1a21270e6708d01199a067467949af867a0cac19c86f123c526ae2df88e0929f30a432c8c2906560cf419c86f11a3524f61b8837713fd23fe85c921913a90af615e94909023019c032881091f73414658818b033e3394a188c7a916b0cf445a833891ef3fec80b48eba22a3f3a24ac32109290fb61f684ca916b1bc49b6832e8eab09cc132826b1d711abe1918cb50bfa10b49dc463f829e054c74e42db8d5e3ac212ed477065d08ae31f827705b608ac57a825c84c732b426441c9996631f40cf8d06837f1d54131407b80f607240df8dfe90ef01d4039861090d303e4192482f8672477c12e467b943a317a336c66d0cf63612415c023003600841498cec902f05a44fe4709949e3c8a0cacd57032a1c2472148019d56393c0c58e908fff11948f347fd8832107c6b347ab8f5627f23fdc0f900d11e96814803887031e941c047e3a04a28323d5c16914791e9e1d18be6840f081c298c5310a7a28fa0bdc17b02fa00b237dc6d5129e1bea3d2c7a527c23a0a3d2c18f034a36c218acea11d1606346e141af862a1e9c0d881af1b351b7e3d286df033a06bc71c47a79b9a06b472647a59d1e39340cb8f088e7b4c0c39e4195a13606547414753877e3dda39ec877233e36f40d58e428e1f10b461b4709831e38e236fce571d320654784400d801a3b3a36ccaab06022bea0d1ce491d3e068c77146b98d72341a2ddc5bb1db63b2c16b8e0c8d77063484746b999ce063463e46b78836107c78946af9d2e06346ec46ad8b9e29ea349c4af116a131c9fa84ee8cf7069c0d18d808c4b1bdc94d4623909a152a30ec4ef009a332a26fc4e309bd18660788618826f4cec09d86f3026d1806022803f0c02387c7048e1b11fe388209bd485026d186623a85f8826f50d46658137030d09662cd82588c03011401f8e0e8bf3109c2514429884e4be220ac42908290f1e2ec83c68be717cc5fa40998af202622f9c55117a116de0c58de48b5319142d445b58a7a14c460e454788fe4c6227ac3010d3910e618080dc882b3f8420a43c7a0f20aea1dcc2ab00a2) (ReplayFast.packedGroup 6 0xb1e00086ca8517005453581db16b22e4c2958483090e315c8578c590c6212bc9f68c510cde0e0c56486f31f8213b409983f308ea3d3c18c82c718da0f4440f8b1706de1f0442e41db802a076c145840f094f15ac399440f890612243d781db073315ac165428b802a29ac14583558ad22f1a145c015090612243d782f514d500562a1801484a7191ca0842038002473200ac579094200520edc39f06f20e7439a90b3079a47640b0cd4f064904c6098812102c1005632781db002a15ac2b187eb013a05a431d409d8002060c6738b8e802b076c857864f0a5613cc1018a011422228444e8a6914460dd4329843d0d9a1c7c1298857109e42443f487f91e961154294883706aa027425684ab051600543e583988407000425384af0c9e13cc0ed81830de63f042768133084e12a466b8cb50bee0f3c20783a3004a415c91282028953000424f8d1501e2080e10188f6894f4b940edd0af0c9e060c295846d090e129c2b584a9095e1bcc7e084ed026611d47a7825f00022e3c6a68d751a0e339c64e8153068603840ed912c895315ac05584b70ce214342b18a0513e2181c1ba8169055e0e0c51589e3232e273a253c001090e060c27984a7095e47043d286f309da11d4365820384063332253c4f3030612a42b28bf516d22fc436686071a6a378c5f584a715e91fee24c84970f5d1cd624c84970e691ee6972856b0f711fae2b38a128f73159c2b18a128f5f0e6c37983cf06760cf409991328f4b28445348a650e97181c52f473b8912120c39ac37925b20f44195812112391cce2b38a208c3b04e430e4137874a04da36ec84f1e56215c411937b0a3904de09b8fb48a3b3e9c416838d0a3906263388188896f158c51643bd8ce219dc62442a58c8e194c4b74255854a1cb40508671188e0fe42d383bd0bae1b3483d884f04aa3cac7be8391096e250a292c5250ad61b72292c52512411a7e4ca89cd12ea268c34f89ca8e5b2674391c563131d1c7648f856b133516662cc89ca8b3b16744d0442f885e0bda36ec59b1339149648c89250a4a248a364d3d5187a282a1c1c16907051b161ba837715050bd617a86308d83305c2b28bf08d570dd47a386ab0d6247aa156c167055a2cf2354c6770bba471225bc563096d169e2d3899e87f30fe448b85631231175e2eb896882f747740bd463b8ace27ba31cc1cd1f4d12a65198a6b14d2290450884a90d9a13cc69a463197ee159460e462d972a15c450a462996aa0dc456245d792ea158c4b345ab9396169e2b189908b3f05a41aa42df8ca628ec05b86cd187a215c42a8823101a15cc5d58571179e12bc8e08c0b0cee3d1c59c86f31f2a0b7c8e2459d8ad624922cdc001133e1b349ea884f1e56246445b83f9072612bc88e89588a4b1b349ea8855101a215c411892705ee19c42b384af122a4704292891e8b3315ac2b489852382181c4e042c78dae0b1a292c5e10de64712286ca690ac628ba165c2cb14d513ce0b38fe4896f09544a044a18c460ee2217c3f9132a15944d143f98ad615c44c343bd93420c262b1899285ef246448b8563124d0bd62b593fa859728fc2b18a30858f19bc9e842618e9e098215dc96107222532153c4ed09de1bbc43b909c854b1b54a2f40ab8daa1b74517407b80f60a940558e7e854b07040e58df884db0e8c80b8801250e01ea134c001251901ee1c6807a84973fbc3d74175828605d20dec18d0379090e04d862c846f0e1411b41f586f607d20e2c03f07f1070e26b894a82eb071481c40a9878a4162042c03304d901e63f58d8e80af106c5a1404f8cc62cda01ec2f518d500de8f48ca08063067c85f40178caa1492000c0310002057c00b900d00f24f1c94040178002162c0184001800202140ba40019a0a005c01e83df01522ddc07b80310866015c0428079006e013c0ae949b1f72469c12f857d09a2000401e83df002e2ddc22680790d821b242cd859d096e128423f819125d2336c27b925b18d23204237814f010e324201bc0570afa005c01e83df01522ddc042803100ae013c7dc8079038640a401b83d08387005c6688c7f19c500de1b78079010a0d6400b803d07be02a45bb8fb9006210cc07b815d00ae18c431d85990b36167481486091eaa11fca4c92e9079e0e3408f838506f200dc17b81c3134a26b44cb897b1262256c4a286cf0caa0ef20e1c0850322169c66d846f1905013e00b804e8153005c0428057293214e2042c01700f200f41ef80850096013440880a9089a2ddc682824b04d102a604282a5048600f40e1845118f6021403c88110c5218c4030804d0c72011c23c8067093e02a435442a58c62013431c804708f21b243608b7500f220440248cc51932407c6b542438d921b045ba8079102201340258049002e166c6bb8d2b1ad23d9c4d541c380f216642cd88cf119a17744654085802e526468282a500ae18c401884330c52070c24c84870d5202142818517048644cc31886c10e660c2401e83df0b32166c6b090b91fda30120e1c59b0b3a070c23e92e90386113428b8cdf04be09a20e1c639086600f428181c308a231ec68a92871765070e03c81c327990a9668280790b3616643048031090e02147c4825f0c62015c36087330612140c1348fe70a7e311a134c001007a35b438e8d4a838701e42cd859916f62df4a1f8b82825b04040e1923a80af)) (q (ReplayFast.packedGroup 6 0x1e348868dc101ca15f410940d984f209fc76580431dae09f475e825f00e601bc032852b0f2e1db406c85fd0462130c9938e48846301bc100858d0a2103663cb876d0f321fdc0a7803307763b7c9938e4909860364770805b0b02135427d41d584fe09f475e82791d96088412f823481b3130c770858100ad02e6226819102c609fc76b814f04fa3af401982791d96010c12f806f040202ec07081d5046202e406c4231832209fc76b814f04fa3af413c8ecb04420a842be825f04161e34328823083ab383474480811c920fc429681d481b337042288edd09863b842c080d900ae1e2c76f875b07aa0eec6d4846d2299015e20d805725661d3473581b909a24cba362c1330de6142427846c1883e032a35cc96b121113fe0a984fe84cf09941338ef48d6736f42bf8dd886bf20941af93468d3f145c2898cb48c7300542c6462d9fde424c65a4629a0aa219a311c8eb1039181e02490628ba7174c5948b688baf1b3436a939a8ba7174c502856b16c5174e2e985790772259a2e9cb630ba62d942a8854f16d24c845ad45d396ca28142a98b628b570cb440086ec8b3b167441489508b3b16744a285ab206645e449f855d121d16ae4a18941238e16764a185ab128216742b2890e8b5716744a1890f0b562544375884b0ad224fa2d5c59d239e250a2cec59d109a25022ced1d122f625422cdc14524a20b5c3d987730e9e422c6514599897a0cb22cbc6c50c51165632a8718889712242258a648a8b19cc4134525933a271c2b589208a1f056c861450b909a0142279c6d717c50a3e149828e894f051c8a444a18a16143c65a44998ba625942798b3e892f0f2c12383d08313062473d444b88961b02244c44b145a15c42b18a3a889715ac2b88bce88873aac0e38e7281574b943dc80aa8873292419f43bd8c7641a47f143098886215a16fc391280a1acc7bf42b58bb22864a068a4e854f19d421c40d78bb2178406b40158a8a0052152c1671fd509b60b38816826f1cf40ca408d9f2e112a00acb29002a02344d081370af209569e383b883b74e7441841378a86076c09b808d002a28fc2b98bae83b7076c00a808d026e42bc24384af27da28fc60c8b71182a303c1de86490bc2504441a883110423cac9b388b70c720fcc0ec8eb7054e3a0a0edc08d002a0bd451f4189a12a1ec209bc08d002a3072046c08d090e125c24c8189011a00542438137134625e42b98918826f023409b80150922121c295905d03b61fec12a8573140e27cc32983750c2a40f44f2425596ba2c8481e865306ea185457141db8922306c5b98a410d9a194c39a8b3f06ea1c7c4278f4b0cca40f457f4189a07a0e948279397025e32d209bc08d090e00542bc8137027b0ee46234137890e4b94055c88b0c5902362a18137011a005482e8623015504de09b808d095e188c37987fd09da32ac2138d150d7104de04693ed20ba04dc00a873b027a2db431182de827b14ac31187fd0306378c51e8a070c0e28e209bc08d002a14ac5b98c17026e417460d41378ca61b34303907b1822215c9f687e9101e2ec47c592f1191a1e7c9b1408d8a8604f409b808d054a0054295899d123219c48758255133e0e7c366871710ae203c34e816f85fe0f3a09ec08d002a268a09bc1b9011a005485780ab8a5626742cd89a2811b04dc2bc83b9002a0234055888b142902ae09e808d826e15e41dc80150a56023485780ab147a281c51d86cd0ca619c43648857109e203c795869d1efe0bfc1c683ce811b04dc2bc83b9002a42bc244852b02de378c73d8801202e06542b880b3011a0ad45b18bd1179e181c3468bcc82df060c8da839b02da317426d808f1f7e0ce209ed41d0af20ee40b78de31cf6200409e9017004244e20b7c16f21fe1ec20b7c0f1210504de2bc83b9002a04da0b6cb3307a104de5208b73215e306c3668c3d109e3d2c3278183167e378c73d8665100209b457f40158a86005409b89cd0612188c2ce41378a8606240ed813703b6062400a852b02da0d54875825482db0d544ba843d0ca6259443f887d0e1a271c87589cb0d9a311c34f871702c605b40b7885726661fa440789510e8a19d4144869d10320c04a4585950b2e4de20edc0150a5610bc0ed84a1090e3cea250d0af0a49076e49381db090e0a2a0edc92712ea12bc4e390af0b31062600a852b03b6308c1aa84a1073e0a940c4872d0b5619c42eb86cd20f6215c407869d05fe0de41e64189873e1c1c1e583cf0bb20dbc17f81890e451286875869f02c623b20edc01503b50d562438c4683b7076c1018c46851715a44c241db890612243d7842e802b150c2bc84a10516076c00a8355094d0e660b3816913fd0d562438399095e41749f686f31f8213b409983f308ea3d3c63688530ad629743a49128851715e4250801514d60a2c1aa4001800220aa26fc00109bd0ad600082b490ef000456a486780024a4240fc0012301204600093888127000404943d780020f5a400c0011ff51ff60008b8e8fd7000495547cb800231923d2c00118f1035600080d4861b0004186473380022c3a089c00102251b2e0008cec8c87000497e463b80024cb2177c00105dd18c600093148bef00048dd4471800211c216ec00105b914a600091d489d30004274450d8002472a25bc001233912b600090e08957000488944a980024572207c0010c85) (ReplayFast.packedGroup 6 0x4b441e4837b19920c120a5c291018639ac74481050372052a002c07300b6403400280c31cd6051412f807300ee03ec0dc81d11dca3d54765822d1d12048e0828122845b06e406182811cd507460dc802f04be030c0e88e8903ca383406f8305018639ac02084c3068a3b820e8c1b90136030c735810502c618946518ee10eea130c3b48e4903a2454a002c25f00ee030c7358edd045a3b942108291037200141b08e8904c2066c7a28ee3098241ca1b0c02f018639ac0a2804107a90016210802f018639ac0a2825f008200141b08e8907ab079470680df249d0d860dc80c31cd60414735862524460bc6770807f89823922002c1b9018639ac0a28ee308a2001406f8e0d03ca3a24291810500fe45143e8917b20ed0a46039805b201908b6039805b201a01cc03b80fb1eaa3b2c0618e6b037208b40828e89050307940f38e0d0b363b6a116c1b9018639ac0a5c14504be048ea3281248187016c6a0804902ae030c72480fb18ea403474481b903d207ac08180071c1a3b6c040811b234e097c130829102463b8c0008dc101be12fc76e8ed70296313408c842105021d9a091c157018603ec02d8c75201a07ac0f48e0d1c923a24081811b04c2020411687830ed6048c08c42919c923a24081811b04c2020476d8ee105223b8c98892c704590a4677082611d12020472481030372016c6a080011b82037c0a68119240e1d9c21182818eb63b949368f551d9509867448e4900b635040cb81d100023b8a08dce49082e10cc21684271dc23b7476f814d07a611bc26a83f702361f82116ce891c7a148c0b941c383d22002061cd41018607ac40040c39dae35040618ee3098212f47708801058e054c0f48e0d1db63b5c1e483271d7a404c19b83431d961ecc16b8260818735043e58e8900b60f2440083870a464f1c8b182ab1c622f4c2ab85b480b7016c0618ee102a63b5a061c05b018608c474f40c38432016c0618e6b0a064cbc724812382963b5a079c1a31d3d016e091805b1d3e03cc13c417981c2304c1ad40f382463b8c291805b1d3e05d411a89191fea016e02d858b1dc1016e0618e6b00b63924079817904324cba0bcc0c31cd6016c7248d411002030c09d8e6a823b10d47aa405b82463b8c02d93111d1203cc0618e6b03c6043c08e91111b8104760918ee3035a0472079c12309f2163202dc4f90246163476b81791b8215e43b887f70a023b943b68797018639ac0ab80f300b610d46698f5504be09f47658ebd0086491491b91250b423b7415084612635016e76b81791b82030c73581231dc615e43b887f710121d9c3bf805b09f613446748e89032e040c0918ee30af2148c2a0844d250e42dc70641798af21dc43fb85010ed21e343b787bb018639ac0bc805b01ca037c27d8e9f1c1a13440f4829109aa3b7a0bccee502463b8c0d680c31cd615e40e181791d3d070e11a820a82f310d4669827d248e3af2091c1230b0a3b82091c0c31cd6012427c858900290366087910e818715e409180c31d3e0a0411a85851dc2135c06c8015008e006c3039225111e370402881a509163b6206cc0c30502161477084d7002a181c43640c38af2162c2c48ee11dc6051c26b80c31dba107c17880cb1c923a241dd91fb00264aa42268451254a3702061c58b1dc2135c2c48ee30af2350406183d501b2392492182f11d12108c1f88ee51b8216bc97b81ad0c86129c0dc81dd12e2383206cc0c307aa048c06c860d25721bbc7e040d981f60eec0ad858b1dc2135c0a385891dc6048c2bc8d411c1a070c74481050a4602043a194130eea1df406c87810f9e05e42ba834b08da1a4c02841c3818603ec0ad842504be0f5402685891dc6162c7708d41021a0fc46e0802f01be070c2118ee50b5e228c21892f70c8600b4116832b06c2061a1f8c4612549030e2c58ee109ae051c2c48ee30af23b7c20d82f11c920eec06183d11c1a47ec27d846f00264df43f640c38af2162c77085891dc63b7c20d82f11c920eec26b80c31d110f4608681e5221d0eee0dc81dd03a638347448c6f25a6033c63042f189ae35040809249197a40ac74481dd035a38343f58dc085033a7c11a81a30501015e02b8ee485033a240828e9f02ea3b8c29182811b82002403f8c4a85033a2474f81750246350414083bb08fa0bac59480aa85d707e40fb921d05d60bc425443bb8af23a7c0ba8e8924963a7c07092871c190a062bc84d105021dcc9eb427983463a220d4c0e1034f201470641a3a77e05d411a820102da0f441c683a507460e9c488890f124e0e141c3867f121a005c49241759dc606a476c81911d12069c6e0820103463b5c0ba8e0d01c2053c11a8327202615f47e441759a8212b4160925f03de07cc75e82a11cd605d476d4235846a071c73542358372072c0e08e0d1d12043c047820102da05fa118c14f1dad084e2568e0c83ab350407b84610e650006912949122e61ffc32f800081b33b8c10f8e892256067476c83c11cd63a240828ed719461dec3dd858b1dc2456c77284351f8d015e226827f00ae3b7422881d480af09fc226823101b2084c26180571dc108c60d381d5a50e370202bc58104fe3b5c0a7827d1d7a00cc13c8ecb0086097c9438dc1034e039402b81d521b23b7a109c44d04fe3b5c0a7827d1d7a09e47658221040214ac0d18e4901b24c9c99187690542))) (q (q (ReplayFast.packedGroup 6 0x1a2476e840f083e0ba427d87f3037e3f2a052c0051dc200fc01a8e9f0afe016c27782aa80e700cc70680351d3e01646e080e500e63ffc0028ee1007e39ac0a181b900b604140c68223089a350c76f831f24ad016602c80051dc200fc26b8e6a80b300cc706928700b21df43fb80051dc200d474f803f1cd6050c0a584651dba3b8c20f858109f501ce3ba8059800a3b8401a8e9f007e39ac0a181b909ae04aa002c0351d3e00fc73580331c1a00140dc880502ba392476b810124561dec3ba87730f761da43c592470f8e315475e8ed90582370201fc0331c1a001401f8e4902aa201477080351d3e15fc02d8058807f00cc70680351d3e045c01f80e51b82021c4d480351d3e00140ac81a8807f00fc0198e0d03de3a2401a8e9f031601ca01fc0351d3e00cc70681ef1bd63a22019c0331d1200d401f912f1cd500fe0198e89006a3a7c0d180a50982392401f80a78372488a052c0351d3e00fc77081510afe0d6c3c787f10f1a3ffc3c5875b00663a240d1852b01c206e402d8d3f1a764c0c6e0807d014e029420392930cae0a14340843b083e13ec26882aa807f00cc74480351d3e038401f81b902ea02e477081510afe4c0c6e08307034a3b5c76c84c504220c9c76e8791202648da05cc0331d1200d474f807f82ea130402ed303060d016609d82aa80af40bc0954033817600d40b181f70066017403f80351d3e016c02b92ff1dc5015e6a084bd04d100ce03f80351d3e038401f805b02ea015c02c84c1098a3af476b82ab1dc218fc76e803304d6134420f874c80ff058c01a8e9f01c206e4724916f00fe1da43c690de80ff392401a91831d3d01ce0dc90de80bb00d40b180bb03f5016601a8e9f098220f202bc163006a3a7c72d818f064e3b6201ac005006a3b840af81a7006a3b840af80c31cd6001402b84dd1dbe03ec55f4057806a3b8421980051a4a015c0618e6b1d1204140dc804d1dbe11bc02c877900fe3b5a02cc7610fae4a4c3ac82eb1b81015e0f38edb03ca383401a8ee102be030c735800501f610cc55f8ded234e3b7c76582f309ba0b5c7d688b2806b3b5c02d81b9018639ac01a8e8901f6135c10a81050e861df43fb87790fae051c27c800500e6015c2bd8ed907923b8c0f68e0d00b210b42138edd1dbe11bc3ac405980b635048d380010c0e21b40cc8dc080af030c7358035042a06e47448105000a0f047b48625086a3b9201ac0c31cd6135c0dc81e503ce383401a805900ba015c03a815b1c923b5c0df881d160e09cc80987791dbe3b9411387610d5a173c1678f77082611b4062405783ce015c76b9013064e0f2201ac0c31cd6135c01a8ed680e713e415584fb0c0e105c8d3405783ce3b6c0f28e0d018639ac26b84f9000a392408080fb0236469c6f686071d960bcc16b88b2806b030c7358147037200d2002c0051dc2015c74f857f00b635043fe82aa80af3b5c0028ee102a6097c0dc80c31cd6135c01ac8790685001676b8005006a3a2403980770372016c74f81a30982392402b8e6b017214842688622817300d47448ed71d3e068c2608e4900ae39ac080825f037202e202bc0351d12015c037805b03e241b4079c6e7049644d201ac03504c23a7a05cc6f5253239aa01ac0f301721194771857d01e602e42308edd006a11940ba81151c1a03840038ed7029e015c12f81b900b60aac95984d1083e40b477084e51cd5045607980b900ae016c6a0925f010e116c30c863b108103ce05c844d02c63b5c0dc8dc101e63a7c69e814f022903ce76b825f0372030c7358145024502e60b180571dae01bc03b81b900b635040798e0d04c23a7c0a7849d01fe11b46e08d3d252605e43ae857d0afe3b8c77084c1017103fe85891e708e61cca079c05700b6350a05cce490206461a02bced700ae001474f407f818639ac0dc8ca280af06e412f8ed71dbe03cc74481d11b82418402b804505e20394017814f25663f2c2bf876d1dc21f5403f405783a23704072802f01e63b5c0a78e8901fe3b7c12f806f00ee06e402d8ee300ae383424e846d037a44b43af916501723b9202bc1d11b82039401780f320c23b5c0a78e891dbe011412f81b90afa3f34904841d00ad074607f81d100ee016c6a0800083a301bc3348ee300b614e2079c0ff1dbe3b5c0e88e6b028a07540798e6b03724a940f28dc11c1a11bc26e86a283ab074407f8edf00de45446e082811d3e0754178c41b08323b8425f8edc85033704072802f1cd63b5c12f81b909ba0a040f98e0d08de4a4c3af8777192a3fdc17842819dae39ac0a2825f1db6519463841d1818607c49df8e9e81ff3b7c0e880ff01860a048978e888503030c74f81751dae053c771844d04be06e414083050b023b846348f631dba130c724430581863a7c0dc92091b820a44175c14b1db90a46022803508324aca140c0c31d3e03843a88e0c81ff0744771844d1dbe3b5c0dc8d411cd605141308e9f02ea03cc74481050afa13747009209174a003c6e080ff08da0baa130c0051dad08b61e08ed883a33b5c0e88e9f018639ac2328dc1089a3b7c0dc845d1dba10641e981d51d120414651908d0ee9075676b80c31cd6051412f81b903ca383406f8a2908de45d20e8c4651b82113476f8ed704be053c072845d18d23b720a5c05b0d4e47bc34381d4800b097c06180051b820a440dc814b03ce) (ReplayFast.packedGroup 6 0x3f1405e806300c20194033889f110e2264366818f09d622120c7c1a907220a2462d889482ff0aac03e40f58d0a103a05ec0bd1f423f1402380bd18a6007c02480f5073e0de44d740f5921602f4025804911360e6c1a086f30ae2239a05ec1bd042206a4025801d0036011c0328067284e230c48288b9017a22b418e80f502fe226c0b2818f120646bc480860f0bba37f474340f5a84e02f44568211003e01241d28385135d02f6a1381ab042222e40d4806100360a843ca88c306e20a2400e8047009205fc44d8165071e21743e287a90f5a03d4468847f11ae02f416c8df71b0637e415183c11bea37cc19382491bc103d60d4806100360a843ca804b008e028c07a8d8305a6369a108c3a3037d081e322944e83e3357445b41d580c2019c7a08667093d07460268049157106fe0258047277906f602580490dce0cfa0d5c3a51ed906a60d4886b031a22042b5886e835306341d2888126760864438855110dd069e2818606834706e48268047009206ea0c7c04d00961a0c694418d80921bb20c5c6550c2a16720baceab03823a420b6ca3b147a179451b414b88522ffa096c047009a1a445ee412b906a1a62091c377054d046e27784af27ee427a08ac823101a4712061c0c3020f0aac062cb2908ed030e38887fc814b1bcc163407f8e22196c365407d80fe279c48d80a51496030c4fa837500fa191c30a8a4d074e030c4fa891b014a292c1ba807d0c8e01fc4f38615149a03147ef8a44818b01f403f89e70cea246c0528a4b018627d41ba86470c2a293486d85d506b101fe03e80a5149641f452680c513a6030c4fa8671002e0e3403f9331148901fe0528a4b20fa293406289d31236030c4fa8375020e01fc103911f0213141c36e4107a0fa293436d807d014a292c06289d3018627d43388017071a246c1ba835917c6081c5138c730de6511a062c385061e0e8c1e6832d14ea01a407692dc818746d40528a4b00fa246c4e98377018629341d090db1fbe0d6452282070cde2d0463982ff0602091414b89e68187030c1ac871525b2200456e40c3814a292c061839d13cd030e48d89d306ee01f432386cd0e32215c3d493d901860aa417d8a08814b2ca45268711146a158c062407d948e01f47e28a4c80fb01f482e872b1e7d01f603e8a47287646d44fa891b14960dd4052835914961b3448d82070e35029648d91b513ea292c1ba835910ae206c8d791ab148608bc326932b0c2a17642ee80a513cd03163fe8a268187274c48d83770d9a16544278f2b0e2a12c41c68379065a200461440a5a2c2291203eca4700fa27d4101807f944e158c51a407d80fe1b9c052807d01770cbc05cc70311520c32052d31d00fd01f603f89d300fa292c32a891b06e2290c7ae86d1226a41241c68fa9148901fe4e9807d1496246c1b8828706b21b342ca884f0ff23d2c03f8a09106e28d203fc72b08fe4e4a03ed01b13a6282432b891b06e21cac51a853507060b4433e867713ce285c5228f291e7d01ce794825880b71bcc7ec825b0d1e095c14c84090272440a02cc2ab1235004e708804b1c1601246f8814504ca01640098de728ca3d62009c07300b201246f88145009a388c030801b0166016c226807d0ef61f6c094801307c24adc70e407d8096012470582651be2051492640738096012470582651be2013471180071b1a00bc02d807300fa039c1a8800480fb05149274073805e012c0248e0b04ca37c40a280070486493a02dc419083638742618e2480b301246f8804d09ba388a019cf3b24c60a2c4d1400580663a7c0618e6b000a01640e98e8880b300140198e9f018639ac6a081dd03be383476d87eb077637047248059035608b202cc0331d3e030c735800503ba38341dd8e490202077c76d8ed718de0bb40df918e800b00cc74f800500b60164724815b2019017608b832c80b300cc74f80c31cd6040476b88eb194500ce0198ee100b201fc2608e4900e63704072805d046a437c112878c80b300cc77080591d1201fc2608e4900e63704072805d000a08c411a807d1c1a023c4b88edf014a39ac08084dd1025029600280591d1201f4706808f00b600cc770844d093603c40698433021e05642758251075e05fa03ec0731b82017402c8e8900663b840028231046a01f40528e6b021e465476f846f120d02960398dc100fa00cc770807f09823924072805d046a04b48a98c9f0ece1d6c2aa80c080ff016413c407380b23a240d1805926063a2202ec0591d1200cc03f8ee080b300146a0805d01ca038402c405d800a08d402d805d02ea246c02e857d1dc501760198ee10982392411a8f6280b3084c6e0403fa33644b2019c201000a00cc26884d71cd64cbc01f916f060e05b44fe403f800a15fc11a805b123500ce2bf84f9000a08c411a805b144e00cc76f84ef083600fc2e584fb01ca03843f68dc11c1a1f7c0a591411dba11b43ac40338afe016c11a800507e6246c02d82350afe001451384f9046234fc69d8175007e39ac019818506b212f426284f11dba1b4c37586ef083e293452284fb23f61fbc009810702121e6c1f294690d9e455a019c175040200ca01fc175040200146a08801006701748b7400580b6350401a8e9f0066383401f8e6b0082050c0028ee100b2370401780e500e63a2404781a30afe135c0528d430c322104231845908ba)) (q (ReplayFast.packedGroup 6 0xb1a14bc4410f4908a6147822917f90a3e2a8856b00f90a361468acd159e158c2b08565051e2b62146c28d16522b62146c297109a0a3214bd1b115a10a3e565932113bd0a364ef856b159d0a2e37990c480e701cc79f428584ea0ce2140c23b065509e62bc8b891f31098e19d83390de64cba130c7fd0ba5095e2f286cf0ce20cac11785a8818b05640d340b99652249c130892504ae215c40780b9121a195406289210ce2098c27a859c84c7098c48f825b8de2096c1d1833a80b7098c48f8b29124e0314490867104c2249405c890d04ae215c407805b0dc609e42ec8d230b3a0e744888017071a4d7a13cc70700b72ca449383f91652249c062892104c2249412b884f1e56248c45b838d04c6247c33880b9121a195442b880f04f2016c2ce427984c6247c13089251652031449080b9121a095c42b880f1a461764879926284c72ca449380c5124219c413089250172243432a825710ae203c131851f1245098e13185071652249c13089250dba095a131cb2905ed09663718604817302e449080c584b2031205cc0b90b3a09844928257109e3cac594892704c63e9c8cb891e84c72ca4493867104c2249432380b90b3a0a3412b8857101e0e347ec891f04c617642f088ab1245098e130892504ae2ca449386470b0502e68da891104c2249412b884f1e963cac42b8b29124e0e4405c89210c8e0b7c9cf86b510be149c48c40b99652249c130892504ae213c79591b512220e4425889230dce0e1405c832c84c31cdc062425784ae01f459489270aa2246212cc9191652249c2b384871229095e85789230d9a246412b8b01122a11f4489425796524982006c00d0c59092e006869e8493003431c407f801a01fa11ac00d051d08c600684a0802b003400a417b801a05ea116c00d0d5d08960068494844700341314213801a3492108c00d089101c6006807083eb003431e41d5801a34820e8c00d07d506fe0068db2837b00347a741ab801a2a9a0d4c00d0661069e0068ca4834700343f2418f801a187a027c00d009d06360068cf4830300346774137801a337a096c00d0c35048e0068cce81bb003456940bd801a3f42033c00d096901960068cbe80c7003418c4061801a32e2026c00d1969012e0068446808f00346574035801a32b2016c00d0059007e00691a68037190c0c040198d9a191c38b8857101e2d12009c80b10690036006806300c201940338035008e128c009821f23a6013400c4013802600340238bdd0cce006c01a801f2676181c44b801121a5011e0d3801b803e018c032806100ce063400d858f113d006e0098035001a06a400d8bdd210a004c0068122803715e47ce80508027004c00f806300ca0184033818d113e006c44a8563034e223a00ecfaf0715004e00d80350025006e00f800d00c601840328067017a006c44b80190095006e05e8047003a006c0c3804b806a474a023c00d00c2019c25180bd025a00d400f81a900c6012c02380651136227c44381ab0c8e19c41ba861501ba182c442412d801a04b205ec00d00c2019c2518035009b013402393072151012609b89ea806b00d400e801b00920e7c0c34049803a00d400d8ca8806b003401a8049017a16240ea83c10e5102f60248035001a019c1bf8f4121c9012601a806300c201241d2821e809300d400f81a9009a01242bc858b0b1213bc1dc889b111e06ac0e84035817a063c1d28034831f003439b82e7024715245ee40358736007c44381a9017a0e1444d8375035606a41c080351e1102f60d4806100361e5480b81a900c2006c3ca8c3f017a0e1c0d4839b003e003402680490a561304091818f112e220c277888f0346150c44a83ad1111068e00f800d00c60184026804700ca019c03e84a317ba155c348889e831f011c02481f68247007c00681a9110e22fc45288c30752048c45840bd8352018400d8795070100d62329220803f063c7a0804d008e4c1c024803509de06e40d48061003a006c0d1847d016606f43748181037616248e190fd07860f0405e8f31059206fc2b2801f119214fc47741bf801a06a447188c711c2236c45d8fbd114d06f60268049006a13bc0de85a511d106f62b8856511e1068e0c7804d009200d4277800d025a068c2b8855911f1068e46e855f11d1063e0268049006a13bc0c785650ade23520c7c8d30ad2236a05ec1a902ce059445e40358372018c03091a30345007e02680491d2a3a4c26c8e5e801b063c006858b003e063c03081a9006a0f0400680bd009a006c023804909de12442c480b3271a0dd41bb81bd117607d445341bd8352013402481d10362344a01ac00d0af2063c7e281a900c60184026804900ca019c2c5848709de0ee4370889e803f06f401a801f001a121c37041bd806a0184031801f001a3f14032806711d2227c243856f11b100d63799008803f0034009c5790352012c7d683b8801b063c0d4806300c2087c12a818f001a0f047b6400d817a3f1403181a900c2063c10f81b90096011c024801f07860e7c0098035037a0dd4773800d1cdd06f65eb88c4803f06fc024801f135d063e00d801d031e0604030806300ca019c00c839f267506ae0d485371129063e023804903ee063c7c881ab031e3f140318061008e0124032806706ba1af4804889f0de6223c2ab86e1090e01f20d5d107031f011c02481bd0376) (ReplayFast.packedGroup 6 0x4ec040403f822208cc747808100ba355426288011dfa06e40f48e1509d23c1420f84d11e020f4c237803f24b6037c071844d1b9a3b6488c82c30151044604082331d1e05c402e8f051aaa3934387814d02060444126811900b21dac1198e8f02e2055c6aa900d000206e40f48dcd02e63852126c001204d04460888e4c846705c407d8c7482e31624040805d1aaa044472682191001044608b90c2810301740408fb1265e04440b88589099105c6135808199d23a3c02e8f05037207a470a8081049a393413882b302e2409c2328f07292105c672681031e0a053404081b902321d9c3bf8171069608ca0b9c0810ebe1e0c949854f02e50ace78281b91d1e3854040858904e33a3c72681031e121b7c9888523259109360ab805d1e0a07ac0f48e1504e23c246aa84bd1dce0b1c19b8ecf04ca054c77d8d4f07920d0c669812d0f66109c785874f049a3c02138c57b04320aaa02ec58b00b909ae0ab900c80bb055c02e8e4d1aaa05bc186423382e601642a680c284433b9c13582d11d8505166aa880080bf051c26c8efd1e1610740178041028a3b641198adf0fb21f4c3ee87df07f61d642de85bf0bc611b4767822100bd08ce0208f0b1dfa13640a384f9083a08cc3ef87ed274e13f2119c1451db2107401783fb0eb216f42df85dd0bbe11b47679105044348e406f8e14828b107401780e704e21d1c39f91050f361f7c56f85dd07f502d60a28ee6810f4434150808701d6355405a82b3057e3b0c238921d0b620b3c18882e11e16343c1d98ecf1dfa3c0411082330f264632176cd5501d2038476c8e15250e497c335845b056611c416e921c85a33b9c6aa826504de09cc7678ed91e160f5c0fac11f065900c601881f50d7e1c0a0fac03108fe01d423e86090e261c446ba8d7f078e11a40fa82d1136a23f44d942d18d8e14f46bd847b0902117400f8121099507d638986090e2235fc2348423089a097c6a681530dee02dc1a48dcb0f6a1ef46bd879b0fee117427e8d650aae0b441f3403188fe1c4c03a84810062141428385030a12182400f8d7f08d207d410081f7002202dc7a185dd180e154462141f7a8420caa0fac5030a0a142400f8d07278e4322018c6330c5611040fb82ed00621304235925f08f100c623e82f708fa0bb436384cd08ca120423d86bf037207d48b58cb318fa00c468342f78e263cfa176c48108f611f4230845d09861afc17681f522d630d20fac51b03ea1c02176c7131c6107de23e847b090211fc319862b0e2a110430c8843082220e442d879508d607dc28d8abf03ee130435f89a70e0107de389906722d607dc79f407585ee01d483c866307de476c23f861105da146c7c942f78cc60fbc8ed907905e310d4240801e85db198c1f791db20f210d42408121003d0b9e22e801522ed0b360e080b8817b09fc05e42778b0e2e5a030c27700c1016602c87a1020d01668508059041f4f1c03e403d807a0b3459482e705e21a5c339864905ee272c4d186cd0a662c0442b880f0d32083c2ce88f505da24ea17bc03d1652159c2ad89970ae602e44268c4685e327342b389a085db1b34339864927aa215c3f4880f25e2323434c83df0ec626e2175c50304910b9e85782ec859b2ca41c392671fe109062a8899e8423159c497403d8482260c175824113062ca44c2821112aa0b34495803d0b3a0e4456d8f7312f900f6166892b1652261412089830c9211341789411106a20c44108f2b116e0e341c4830f232e0b9c01e42cd965208444aa89850e160b34324828703e21674178941112f220c421e92e312fe00cc6938c4683e30e4418081f085cf09142e1897e859b19c41734241859a260459489850c9208444aa82f70b3a0bc4a08883510661d04796836f06e60cac405892b048225f217bc2cd1302185c1c8892b15b646bc4be42f18bb217848b0897e84230b344c08b29130a1b541a591b512560844a35859c842319c432483010d3a20c41088f2b279202e2166c2ed21ba2ca44c282cd12ed0bb65948ff085d734e44c042e796522612166c56312f108466118c46841f17648b08f4882df139c373949681870bc4009c013131e0bec009898f0186124417b40c39326004c4c789570ba6030c4c585910da2083c2ce8211125a0dcc2ca8857109e208c795816f208a26342fa851c82df0e8c4c8816f0cee4cc44c642118026263c2e9820f0b3a0c4432f868907460e1499e420f8186262c3688013131e255c1c88617125a197c18e820f13223dac857898d1fa62622107c65312ae185c49683910186262c36884b123562194430822f1036502c3a085ad089e41ea061c013131e030c33f86770b3a4e0c4c640c38026263c4ab80c30bf617b44c8898d041e167430b82cd1259083e2c9816f041e24b20b7c6cd05be0dcc2ca80b910ae4d5c10889768187196406188af0b39030e30b90d11259004e0b7859d12ae030c0098947132505be0b782ed132105be1ce82e713120bac4ab86710186004c4c9892d05be0dcc1d180b91f0a08640b7430588fa311a17dcf6f05ef1cac71842f196522652175c5d90bc245844c6401385da26441c291af1316191417585e500250bb617390af13110bae06189931322179412940c385ce1cdc06142e78e5615e471842df8726005a16cc58900290b4e386843f0a890b46a1f8c4e858311f405542a98966)))) (q (q (q (ReplayFast.packedGroup 6 0xc73780011c9a04040a08ea7005200fc0e38f010a9a155408c87670eb64a4c70a847512f100fe75380031cde071c00087a31c9900a675380031cde071c0008e4d020213743b292748013000c7378f0900123c0426e8107001f264c2978bd280133c2400080091d4e15f408340098866057c8b580fb003e103415883da8003002c7478029000210cc01f4001800200a4004815b201a0aac782857b1e12003c0058e8f0012056c014900d03ca079c00085491e621c94401814b1915003e0058e8f000200a4004815b201a0aac782857b1e124c0c6e684c501f6000c737800f271e4c842fc84a31e0210d402f400f800200a4004800b1d1e056c80682ab1e0a15ec7848057098a3bf40018621021a35542a5885b030e322c2268463012a11b423d84ab001d015e004800b1d1e056c014900d03ce03ec00083b70a96322c6a7847b003d00a601480090002000c2c582d924ce1884784821900b628c429b8a24805300240058e8f00060f449c6400b800639bc0e980031cde041400580b50249002e3bd87bb00163c1400480fb02b610cc00f825f000639bc05a800125021bd41a38ee680171dec3dd80031cde041400480fb02b6051c005801f04be0d0c773400b800639bc21a8f0b0c4a3b9a000c00902b6002c014909f00021624806400180120004014800303ce13bc2138d4f042500060058efd00523c1420f80031cde3a3c06584d100523c140018e6f1d1e04140e987430ef213bc0058efd083e051c004815b008235542bc857b1e12403421382130002097c6e68d03072e3b6470a804d0c3100a6281850500523a3c01fc00902b6000c737900d0372079c0f28ee71df60f2470a859b00c23b3a014c4c11e12000c73781d3020a1c9c281800b1dfa13446aa8539089a02d409387750f364afc78084e30619002e26184c50016000c2778f051e121c9c2bd818502361e84205853907de11fc33c400b8012056c00184ef01f6131408d847d047e0caa004cea700ba000c7378ea7038e3554005800900fa130c26084bb0e4e3bf4784802918420aac33d810d0112134426f8f010a76061c22683dd02f6496c0f980da8053002402c400fa4b63c02004c00b0a063a9c00580031cde071c0a1803f001200a408692b925163a3c6108e1508da05e2004c00b1d4e00fc26084c31dfa144c0ae80031cde071c00492b925163854236800f1e12373433d92ae80133c240018e6f1d4e071c0a1802500ae373433d800908a202e43c692091ffe3a3c96281871c2a0ed44204057804a03dc059847d082a429c09e82c0807f002c26084c31dfa144c75380a902ba000c7378f0109ba003c78480031cde3a9c0e381431b9a19ec004845116dd003e07b81f7003d002e12480030c423c147378ea7038e050c03e82ab0016131477e841f00ad002e75380591e1219ec0c88e8f01124adc84f4003807e000c06a800b001e037c997400f807e0124005803f0492035400181068017021c06a800f0006020401f8ea701c210cc83380a901820cd419b8efb1d9e3b9c132814f041a1e2c005875b0e9e393406384c30982385477e82911e0211d44a440c1807e3a9c00180e10866419c054808701aa003c6aa80e904160394005c78d0ed21e2c3ad808701aa003c0018081007e3a9c91d918300163a3c06092851c2903a601f8ea71aaa0524072c30d1c99038637386f5010e0354007803f1d4e3b9c6f48ed902b2068a06ac003007e3a9c2bc857d0afe3c24782843302b2419c25c84c1009205bc0888ee6810f000c01f8ea7037207049328e8e801f000c01f8c2107724992001c08701aa000c7808d55084e03dc07f8087029a003c232909e810f00fc753814d1e0a15fc06a815109a2003c77e841f09f61fb43ad80031e0202046e6808708ea03c44bd93170701021e040803f1c2a4e54949400f807e3a9c0a68f050afe0354007846108ba19ec02c400f80063c0406a8d4301aa00fc753814d1e0a15fc0b84003807e3a9c0a68f0502a215fc2688081083613ec3f687ef0fbe3ffc3ac83f71dfa003c0018ea7089a118422e8dcd0cf64682001c4d1029a3c1420d8081007e3a9c0a8857f09f61fb43ef87591dfa1fcc110800301d203940708ed91b9a021c70a4171a72a04ec03e414d89c2139c6aa82c6828b03941768dcc82231bd40ac803f1d4e35540d18269000a3bec0e68de881ab00fc17540a981d2039407080a91db2373470a847d010d020608880d50276020206ac03f04920352040c081007e0124088846d09ca3c042378e1520ae41fc019411181aa00fc1248081007e01240888ea724ca0b347474111807e0204236811103de38542378f010092109c20990a7188d04460dc80d50af200fc75380811c9a11b47478195020602a491d40db88de385206ac0d501b60aac06d80d5010200fc2aa855b009245ec4ca40db81aa0204236803f01b6157402480b881b700fc03e8c9701b64e5206ac03f1d4e04ec06a8f050afe01f49ca81c1092e3a3a06ac13b08da35542728f0108de385421980d48103020425d803f1aaa09a41e540818102051401f813b01bf092415540a99aaa03a407280e11db2373470a9287243a116c23382dc810300fc753805d8afa15fc78484c11e0900fe1198e8f02e2020402e8f0502ae12bc088810b007e3c242bd80a900fa3d7c59481d7273213b423a8e148153) (ReplayFast.packedGroup 6 0x9c379861c82172894088810b05e9044639b8f3e821710bc5128bd50216112c33886470d562c940888377236a041a088cbd50216112c000842f0ce2289432386ab164a0dec085844b17aa19c42178a25020e0ddc16f800106f22c92085c0ab090e3cfa083c107021615ac2b88a9682172abc2b28aa2820f27744e88563139d041683c83ef0cc611ac21a91708207041449d80af020e040c02c41078aa6153c9c54103815e041c49585690ac2040c05c4107820a24ec057932101721594819892c820b02bc2b585510ac602e402c8103909a24b2080c87708d502be08080af133a19c480d810504061cac081410593421cac497895905be02e49e38103860a38c2057c47f1f8a12447f84031815e00c4080cb29134500c601880af0a860164594854f130900c62a180af00b2154c05c932120ee26542578d3300621ff2057c0af0a860164395855112b2157c05c8c231c6102be2a180590a9202bc2a889a0815f150c0578543020102be02c872b125e0dcc0c5855f017250dc71840ad876219ac85580ad052608d408f8222815b19ac85582c5059208ec05680af006a0602080c55100b103fe2f7807481f325cc01e89c481e31ff402840bb81e246f405d40f191524c7437383a301e243ac1868a9a81d71adc78a84191e3502ee05d8a4920ba214407540f191520e8c838903d03560ef2075c8a90dce02ec314843881771b9c05d40459f061d547754043808a010c76940e99d76099c766407380e61ae2072c7130b550126024893481c3002c74240df82b205ba06dc15f0a1d0356284813081971c5415440c1895e1b1205ec58505b102d61e4805d0795029ea1b81a8810f146428d801e801b1b9c006405d810e029c07c805d00d20cca053c0bd078a000402e83c305fe085406080cb0672513487791b30656091436186f1055608ac5248317061e0b8417180b50b2e012405380d513f217842e18821106a1a6c2ab864b0c8e2a8206ac37506e2155c55040cb878a0f0c8ee839d2166353c1958869045a4722060c0bd078a0f0c1b680cb01821f0c87d8c28819747749a2882e818302f41e1805d00b20f1406080cb046e26ba065c36d078a03e41e1894f064903061e180bd078a0004187936f21de155c06140bd80ba02f4060813b1c61031ea0c89ca8183055c02e90e6816b0f143e183c304f63d7417e80b4817b055c1e2800100ba03e41e1821f18ea512406090f91eee02f415540c1878a0cb407c805d02ae087c09d83c500020f0c07c805d18ea512406080bd1569030608583c301f201740ab821f18ea07a41e280631eee0cac11b82b91916012c8c5802d07d20ff40ea40bd9f460dc43fa40b5878a43e4392886881533bb478686f71e21021e1e191628103075c70c405d878a0cb402e821b043203e41e1832b04c609ec6f68a49044e144c37889af10024cbc363840280c31eac1368165167501761e2806100ba1314196405d84320f0c1e28f2f00c2060c18785991652017405c821b00ca144c18b84cb0656098c7ae84db039e2004997862b085616ca030c21b00ca12341e1831704360194289821901f2120c6878061213e2a14997833c80bb086c032808707860f14797830f062e086417f805d0a56150c88c80010306144c02480a7188a02042ec869b10623cac05490af0b2d02a63389031116e0f8c1b8893d0ad62cf2040c7070b2e2d9c0cc8e971d161bdc74d405d84360194289808707860f14797830f062e086405480810b2e02d40d8819d017a01749688b6680bb01745a640bd8a263cbc07c80bd213e133c2468183141e4cbc88c82b6816b0f0c1e28f2f010e0c3c0548597043601942898ef31e421bdc0968f248153086c032851301f2510c38380bd1509029e1fa8a8706ea2b22043c3c524cd02061e2800080c3120c6878589099d017610d805d091a019202ec36f01f20f0c0b0404980920dd41b88ac080932a041bb8b50807f1b541c88603273d002e005925f070a002c92f803f06d2012402e93c7046e1bb402889af0af2017e0688c8a80bb417c2564049807e002c94380eb009212b48a089c302ae11f410f4049a4be07a456b832a80130ab4004403f80160e943d340298a06046a005ce99187e4614076800b03da00fc034858b005100fe07681ed078201240e18069222e0eac01f80578a0602aa01fc11b015500a600580ed230a07b41e0803f0092070c01480690af211d402b841b0195016e15294011671015e77f81991ba5012663b81991aa1002e8c28c3f1af637740cc800b03860f14559403f9bae066478140299b4206647364009873228fa001c1030326463a000c009000618840018e6f00023934080814111d604a2004c03f001200a475380a90af2000c73780011c9a04042c2923d1e1100fe01f80298b16002621980090052000c73780011c9a0124753815f01f6029c10f404980123a3c2198029000639bc0a2834e80533a3c0008e4d1aaa093436f400988660004014804901f6002426880011c9a000c7378b970372327a024c00909a2000472680031cde327c01fcea70006071c7374009800200fc00480491d4e39340018e6f0e4e1c9481b93032332126c6e6846d1c2a36248aa4049886634e48b5403f886600a6024815f01f6403400f81e706520f22004c0011c9a000c7378009005203ec05382768053002408393031b9a)) (q (ReplayFast.packedGroup 6 0x2436985a31089009607b80b3004a44ec98c92870af2163402e8385000243d48fa811b1cf23c8478b86c11d31046e0c4819d1cc207746ff40db8a06163407d93192276036c0598025213e10b48fa801f21a209fc1c290f480a301448c240af80b214bc05740e981d2046a0d0c0e926dd066e0749046801303a400440f981d203e20cbc0e90b2d00e60748038832b03a4828419381d214c20c8c0e92901063607485b4813303a404c404981d201220c5c0e913b506260748a0e830f03a429c418581d21c120c0c0e90f9905fe0748a2082f703a44e4417981d22b120bbc0e9134105d6074893882e703a44c9417181d2258a0b7c0e9137d05a60748a3e82cb03a44e6416181d227fa0aec0e91625056e0748c5882af03a4531415581d22fba0a9c0e9178105460748c56829f03a460a414d81d226da0a5c175039a0764741414981d2152c2818014828f03a42a541459af638140a38183028a17441af81a1034a37944038d8a828b20040a241479c0a35ec4128dfb100216da0a2d1e10cd901460288e39035a36c2007c0e90132003a0a1c4b7268103a639b80e88283153c5e840f581ea328209ecb4f158504c633881db0d31042e0dc85710ad6042a094c129165229a2094c12906b21cac53041298c9e1cdc53380b9147a060c0308537017a3a62093c1df039a39a208cc43501f6007a00ec6470039044e0058a531d01029627080a4821b03a4018854a81e301cc51c40e98e221ff4078872b01d20aac79f40e981e2155c07480f10e221ff41c394270f8615445e78257179504161d180b481e700cc623821927e103c639b8b2901e201641be89a30e2215343fe80c281e31cdc0788b290e221ff479f40f181e60df438880f081e7509c0798b290e2243e4557854d0ffa2a8a079c1051f3615e4594844d06fa03a469c82a1014603cc1c3866100020dc4a488b4b0bca184c6ef40f386fa2ca40798b52820b2ca480d8b730e6e406c3888b790a9a098207ac4650c6903a669c80e91652272c39b824106b103a61be8d390e6e0d6487c90e50c4e03a407a8371155604142a88ac6820b43e469c80e90e6e0d64872862701ea0dc45558fc30a9a2a7a07acb3b0aa215345ab8fc3165903ce1b880e9870e000206ac3a501690246179811d210101c609d8b29043207ac0f4805d00e20bcc15585bb012102a67608ec50dee3b22038c21902760aac59480a903d2017403880d5000a327416a809081ab01c410c80d502760e1c0f188ed05562ca419b8135015207a402e82c7000a03cc197822704ea292410980e9191503ce25e80911c621fd416a83910b6a389a038c21903d62ca419b81e900ba01549db80f3058e03d4038803481eb04ec34a8c8a81e718cc9ed40e98d1a012c200847881c70bc408240d583d602d2054cb2903d6085c07982190276078c0f581e900ba085c0dc80051dda3a4470c8c8b04de038c236912d0ebe1edc1a181531e1a318c0c64097a7860cba03bc077166a059451b407782ce05a44fb406f80ee01bc547801e812b193c1cf80b4812727542ee8a9c811f023c4b884ee812344c408c408d8c820a7414d81d4810b316c05c407f8dee3bca038c29901260bbc17c40518336065c6cd4037936a26ec05b402181f6330a006c0210642014401b800d00ba30d201bc037077e0c7402e930b24be07ec191831d215a4d2c3ca84450cba01c42a384910d7101c638980f4806f0084190805d063a003401b805182ba069a010c00d00ba16342f58fc5062e0c8c01083bf06f201c403f93c700a101fe03e8183031205dc4004071a1860ee479f4021801a01742c68fc500e212bc18e8321064606049a5867a801b509c7e280210af20034390801b19150036a1380210af2152c7e2847f19160034a1380210af2152c22e905a8043509c0068021012a01f40bf854b095e035400d83ed0099006e28485050099003600d8021062e0c74042809500fa1304a4892fb00fe008402e800d063a1acc16d87e30d76117a042c01b00ba23b40428579002a08c40284085a84e021200dc05d0982005400d8711010b152c03fc1210449006e02e84c1002a0c5c191801b28ba091c984883f008b509c390401b80ba130400a8021003601f49e3817e8037017400684c10d4a1a84321831d062e4bec086930b02c6045c295869700fe4e8c1e5836f098a006c0fe9473064e05549dc8097053e36fc089804d044a0a0c3698417090a109c30080450d66090c0748085211e15fc1028e251e36211c76a846f05ae0712042d427001a021405187fd16be2e442b685d280ff017435286a10c86005418b831d077e0244294809708b240741cf808d00fe152a048c36310f500860dc8021012a060c1be8fb30a9611fc35c4021812a017401081bb01220554a13804d091e152a048c05d004201ec1df8194804302540dc83170646034c42480230042024403f8720812b01741258014810b0c740068a8d05060dbc1bc8a83010a213c3fc8f4b106e2aaa042c31d001a0de45418ac50c6e0efc1b7831714f214ac9a5805d194e2754116812104ba0254684838f0722276439c8ac6808b36fc0548045010a1e147958f4b06ae0a349cf8b56810b519c0d9820520463ba475f80851dd5025e04b8528824b04945d5854d173904962aa854f179d046e17a82ca82332bfc2a68af08223158c50340278042) (ReplayFast.packedGroup 6 0x2e40c1805b19cd006600c87fd095e04a436682030de619c432380b9010627cc606837513ca52a412d885710aa045451c40838172154429b807d017a35ea00cc2030bb2006404189f30ace4f7a00cc5d90252006451d808514b2164ca1f867714a2434483c89d715160494505828706e60c248844085947604a436682030e5645844f480bf0512021200cc5d90172006405e80fb031214dc83c816c80330a3c00c40838252178410189fa80a7049c221403d98460ee201dc3b90073004c06140378026417406140178026030c9e384990139004e5948053002e00e4594803d0076271c4e583850002004c0b2847d006d00f659484d106aa020a01cc017007242bc02c8559017100ee00b8385016a0e940634039874a0e1405a4017803a020c00b80bb007602841b98655092200e443087410e32447c36681808073005c01d8039003a028430b859d062e00f4041856d04b6515c4bf80b907263e9a050c03d00720844495403d8106121c00bc017007704ec01c4017810600e401e8017003a185c2ce8b2909a214941d4803a802f00e400e861701062ca42688671002e0b7c1c680b90077311c10c859d01a24ccc0fe885b021e029a01ccb29010600e401d89c68073020c8578b29127606844e5815d0b3a096c0b289cb0d2e3d2401c89c081072ca4029d07700b100f62b1892e807702f424380f2803b020c02c801d0a2a43ac00ec08300b205c44b0803d00762594056848712be19c4009801d01ae028201dd17b007500f601e808300b2014c23e8954818f15c405c403b965202e401d8964815b2554594805312c9020e172803d9652259201bcb29006e0684041801306e6040a01bc64706de46bc01b8955130a25f45368172806f46bc1b7832b045e1b34339803712ba17942d440378ce646bc3668647007a26e401b817304b62194430859d101e1d041c887170d3a46bc4398875018e17a42f3825b0b3a19cc1b782810d9a004c17f8303015a1bec927813f026d02b629584f90159031e3238130807b0dbc195822f0c8e16442f2932b102a3cac0b981050b3a0a2416989a280270dbc00980c7007a046c1b98929065646bc117896d0bca4cac40a8b291e5605cc4ba40c781f2004c366812b029a4f544278f2b018e1b543388f7d071a0612063c19b235e46ac4dc80c728f9053607c8013029a25d429989a2829b004c0a6853312b20dcc01b892f04b646bc2ce899907222b6a0a6c0f90256004c08d8969029a00da095c059207e02e483b93c7018503e61b7816e80271a5c07c836f02de05c40ca836f02ca004c12d859d02d24f2c0ba8a6d025505ce01b93cb04b616720b7d32101c905369f68178807319bc00e401382de004c01c80b90ad605da01cc03902e204ec61181728027004c9e381730277158c0bb40138172193c009839302e1004e36a8f7f10c21f040b785e111e60914367814d0d621cac8d7864f02ea05c4143801306a616741b783a304c60cb201cc5e1027600e405c8393026104ee322818b025746bc0a640398bc20d2c33883a50256178436a8671104220342e193670df209147d684d5018500de1a586d50d2e191c366813b030e00dc9cd86150726167405c94370186158c4cd403786961bd41b78039235e00dc40589b0830f191c366885510c61c649e5836f020a167209dc5e1027620d4129413b8bc2191c09886cd1042170c12285e1069619c4385838d07260ce405c813b0186134c1a684f280271b54338864b059e0c04691862f106a0e341ca8391104220340b889f90b864d9c189824509aa3eb400941698daa1674180864b0cea05a42ec862f071a0e440b88f85030b0dbc05a41698b3a0c04325867503e205a41ca93c7014105e62b180c282d305c436686d50bae3dfc53b818510c241e43a08959023614cc86b415d8602192c15086750342059436692ef0b29056e0ad817914f2191c49b815d158e05ec0b4415da1aa05741ac815b126e05e43238a791506061c09493211526153c36c415d965205720b4c1970c2a2a0a0aec15b158e15e449b8255025215ac36c415b965205a40ce857904aa04a40c9815b06ee057418081a38002001402e83bf02964c2462e419d82d22ca40c9815b06ee05741ac853d054d064e0b4815d0cea0c04150864b02f6065c0ce81930f3906760b4817b033a15e412a81290ad62cea0cec3590aae157c0a093c7025105ee1cd81a282d305745948169033a05ec30b89611846169a0d1c3790169067659489ca82d3272c09481690ae205020b4c17b0c2e080c4b0415d8b3a2ca40ae828d162a05a4094856b15f505a6611816882bb2ca458a867102ba0d2c16f801702520aec9e381698772155c0a0c99102d20ee42f98169264205045cf419385120e4433f873082d305a45948bf4830f36ac332410b8e56042a0b4ca2f0ad62f4209cc3750171049651d8533141502be29e80af030d031e4dc80c70bb62702063c5d904b2031a08dcb29163a2c6408d856b13d9046e5948b1d1632154458d884d0772254a07dcd7b0ff903c609c833c80332ca40b4847700fa064c82e80f1003204a206dc553186501a607d80688167061c6bd4077824a2af2034c58b177e01a2012c57901b60ee4997928701ee4c6401284f90a2a145c2899281098612ec00f81bb21764d4c11d81891d8e3acc78b8d7b1d320dbc163807700c2))) (q (q (ReplayFast.packedGroup 6 0x15945f8804d0a0600d410081cb002a044c0a290c31002023a01ac04f089a00ec594803d006a00ac02389c702ce012442c8789006206d48da813c809f2ca401d802b008e15a45e18367009b2ca401581b90155012601d8b29009100c65948047005606e4026818302ce00c429b803d007600d45a9884f10b21fe47a587890b3e154c61981cd03c206cc0da8117013602f4070404d805606e429287a1007100f601e802b06de06e4072403d806200f41ba804c807b00f402790d512bd013e01e804d8076271a01ec03d00620ddc01d91b521aa2b0a01ec02b06de00ec0dc80e516a500ee015856b008d00ae01d8b29009a00ac2bc804f007a271a027c03b009a308c396803b009a00ac2bc803c807700ac026884d009a00ac2bc803a809b2ca45328047006200ac8578563003228b201ac0470062412c68b80348093011c0188537138d00ae01593c700fa00ac0559033092500ae023802b00fa1534516402b805609e41554035971a00d46214047808e2ca402482031671012660b803106961ff49e38cab147626741c9837500b6336466a83c11bc5011e594899d02f6305c02380570911011e13c8bfc808b08641758038806b3cdc539804d0092018c01a8543008a01dc01a846520f210d42a18a73021a014c02283ef01fe011c265916b03920b1a023ca7300ea1a3401a846520f210d42a1810d00a6013479b827d0cc61b1c40890a7202e084c05540359e6e08e483c827d07de198c02791ad099e1b1c2598035086e011c23580f70116021c00f8d970a2e3d5c036404f9e6e08e483c827d023e0484023804f01c5014e53983ef0cc61afc02986370c8204040268a7307de41e4295804900be3cdc031c3270001017e36985d900620a5427c86fd108a02da029cf37047201141f7805f0882011c08f80530dfd017e36186bf008a0fbc83c8f370cc6103c2e3805f064e29bc14a85430dfa45fa02fc04d14e60124000404d809a1b9c1bc8f37047201342f7804520f203fc8b680cb03a20fbc02385f70cc60374044846b00a7150c03b404d8e2a011483c8663009a17c402985cd07b217242fb8123081d014e1bc81f50cc63cdc1f78045047201341bc8715008e02340e8840f06d61a2c0be844a809b3cdc83c827d086a1842022d0890ffa1c4c9e380aa808701bc08c40318086055c9e380308087053c01885690ad6054c8198150806300c45948150806305542b1814e80574c8403b4007816a001c1e74023916a0a14197401b9cca3a42006c0ed03d21f9c06940079652001c00d8eef00a5001e00d8007001a38c2003c02300ba0efc00381f903fa52141c29011017e15dc885402380ba0efc00381fd070a014c2f5810d001a36ba003c01b070a014c02e8023005617ac08681ef28621acc0038243005e17ac097812d006208140cf804500863bc2022c57f1e45010e1398345249e395421084c51e2900c67508eb1068a3ada015c159292e04b406f87008047006c1c283bf00ba07ec011815900560c5c35086a500624054318403180a6017402285ea805702b4036402380ba0efc0fd804d01de014c00d80c30056008c03184db1e7244d402f8f4d0a42104412f827b0bd6010c05882e7094a00c435980eb1b7e0c5416d8d37013e3902031c30f0182018a061c13500ba0efc0fd804d0036030c0258c8a818701741df81fb01de014c00d805f2266214429085eb05ce230430c80cd03a9017e02e83bf03f6006c02f80c1870a1b92026c04d090a48fc7c8801b001a00e2029c01b0556014a056c0d11c69014e1df805d00fa052c06180528037017400d83bf015a1d4c0a5807c80374f1c00d80c1002202aa060c01b278e01742f582bd01820c3c0628d5b00da118c14b8183021a048480b40c581820194213828a8183006c02e80c1025a1c1c07e85eb278e0bfc1b7814920f20e1437281a3226623040948fa5211e02ac2bf870880370174006831d003604342f540bf81fa0c9406293ba815b0efc02e80bf015a01f4061c0d918b902fe1df805d00a6083a056c25500b101a62c58069278e2e82055c229182e036c53240698b1601a40af949680d302ac0388069174e46ca055c58b1fb902560f08dfe80af15e42854025804a16342438056805302540144025892200940148b29142202562b380aa804b00942c580ac804b00a4299844d017200940d792a50dbd009622680951bba4a9401240958002066474c8095030502b601485331e4235ec02e800504021a5c1b7910110ae21643f4878908ae50bc05681170172200473c911b036e01043e48ef301ce0c2a056c0290a66440442b87e908a60f7c2674029805202ae2438082805300a45128b290ada2902014c4870156113401440ab8922281a004c009017102862368029817a140c86180b9031235ec4008028810b020c05092e70109029e39790b522420dd452b89dd06362802050c0850ada020a042ca7b1465020e5948a23010a020c03e4085810a2ca45114085810a284c2b18a14810b021482e801902fd027686e8018810b027428180851425027604e8491140502760bf80bb143e1b340428a13095e43345118a150daa2c0442b8855109e208c4068f2b0de6193c4f793af13c20e8c9988a1b09da0fcc36a84af02fe1b342de86770d5217047b28a190bb24ee2042c4d11f8a02aa041c5511429006610187fd0032) (ReplayFast.packedGroup 5 0x1ec0dd8159014a0cd44334015802a200400c4015802a0bac0084015802a12b43df864f007100560048e7b002200540048143066a052a008c0110ffa3f72008c6c70042002410487130d7211d438986c70d7e00248518f3f09da009402380111386130407a4025828e02ca010d00d0042048426584c908ba051a003c3a5000d006673d8009965200640048027017a0092013c0b9001200a40138a110a7e029c42787f9005628cc52085ff140246d400480b90052009c508853f006a0d944ee4035817a0062015c009017200a40138a110a7e0064050808321ba4fb43a58128804f0064013847d0109009e01380190a8602e401480092112290452b8537014e215c40d908707be20ec82e8a6880530024014802b0032014c042402b803211f4015402d89aa39da015c019017a00ac01681110ba500b6014801900a60022015c019005642bc094402b803200a433880090c8e15e436686d50172062461e885710aa203c406802d1126224401a8eb500561a6201ac58b1e4201fc34c402d8052002436680b9187a21544068857101e1fa437a801908da19c43238563087a115c016858b043606f422a869908a6028c2ec85e5056a0f7c11e909f020d00b636a80090d9a00a43388647003215e41758eb50d322234015cc2b0bd2179c8f2869c805300a400c40278092006659480191482002400c8b290056295c8d789dd0caa01f43278a01017246e442c8857050e009c52f902100f2020c03a8a1080572ca400c8a4100120064594802714be01f4297943910ae203c2a6854f1466020c07d8147040e011a013cb2900e500663278019051e27ca00cc07d0012006401380b90a7a15444f2803f0c2a00b451e40278272002200cc0090272006402683a300fa1cac013803b1dde1bcc01a833b276e00aa01dc07d0012412c1478a3d146e44248d7803a804f096c013402b90ae208c122872b0cee1b6c2e283f30d7206fc02582e9019e019c015401984b601f40048647003202e48dc85570aa228e40848a248033002439580191e7d00b6323804c80571a54379802b09da11e427b815908662014128818e80571a541f983ff0b8a09140c74027851e28e200fc695004e1bcc27684f107fe10140998065003e00b414c94a0803f019499b824f0192007a004c0090c9e0582004c00900561bcc257850d103e339a015cb2901d100261a58008804b00940154029805200aa00cc6970031014e34b809c809f0244015404d817600aa024c4910055011e23f802a807b118c0a3403184e600c201dc579015d003e2bc800e806b1bcc0784031884601aa015c03b005606e402380310e2a2ca402489c702ce)) (q (ReplayFast.packedGroup 4 0x10b410940178026060a00ac2550015004e0dc864e8023004401c839b016a00441bc80388023080c3d08017002201642af93c700110046022800a801f00b473a84d71e3500360c180148017060c0004003a78e0aac001800d001638c2006d3c7055638c400785570319000e99090d50072002c29e8191013100060098015000600044008ba68003005400183c102f6002400681d303ae004c6f88001095a368c0cc87fd0071000e00a800d001207640e98013002212b4739805d100200146e78e4f1dda09bc0014011801a00240ec8080801b002400c801b001a006400480951d21003600a8019001a004c25688010022162c00e90c300a200e2006cfd50019007605e8010803300541e0805d0022086c2c580130af2002474b8e8b000a0cb44008e610082077426b8dff095a36c401780e7008613fc74d401399ce006400987150e26005400884990d8e1afc38a80090b16086c10e83c10e060cac0308d751a9a042c37b84ed114635fa00cca550011004e38986c70d7e1c5400a8011001200e400e858b006e004c27683f300664fac00c8cd9071e007c2ce40198e2a0074389800903b212640b58d591a8a1c744cf86f72251004e38a803920a6004c36386bf0b1608741e084ed0656228c6ba8d4d006235fa00ac0091bc600441248009002a) (q (ReplayFast.packedGroup 3 0x2ca41c2800b1eee01c419c905f000a07fc71b807103fe000c645803d08e100161e0838506f201a4875800b00e20ce4122944d0de21b4c36182170eae08547bb805d000a0804594836f02c6079400a804f0046292408b811d00360064007885b082100660a08b6701520a8c53e8aa3055e29c200ac38507820de403490eb001607940b1807106720914a2686f10d86085c3ab82151eee0174002801504022ca41b7811d0032045c193801b1c5a056c5b380a905463e8a00dc42d084e131c2dc800f0a5605040d98b6701521e1c151882315462a74049882c803308540388339042e047402e832f0046025c13a80550b66) (ReplayFast.packedGroup 1 0x8800301aa0002001c003000a001c000c009002e0002002c0030af2095400480130019000e1bc80030432002a001c3790782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28759 : (runProg 6 (evenMask 217) (s28759,get4 s28759 0) p28759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h47 h64 h78 h90 h91 h96 h104 h106 h109 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s28759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z4978,Z758,Z758⟩,⟨Z1797,(R Z5821 u109 109),Z1797,Z1797⟩,⟨Z2706,Z6934,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z186 1),(R Z4048 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1018 u92 92),Z5111,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 Z2060 104),Z6034,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2822 53),Z7303,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1186,Z5295,Z1186,Z1186⟩,⟨(R Z2268 u42 42),Z6336,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R Z7753 u64 64) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4856 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u90 Z1533 90),Z5696,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2467,Z6713,Z2467,Z2467⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7020,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z4119,Z243,Z243⟩,⟨Z1076,Z5163,Z1076,Z1076⟩,⟨(R u104 Z2080 104),Z6106,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2895 104),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4747 u78 78),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u96 Z1226 96),(R Z5534 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2293,Z6410,Z2293,Z2293⟩,⟨Z3204,(R (R Z7845 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z664,(R (R Z4881 u78 78) u109 109),Z664,Z664⟩,⟨(R u96 Z1583 96),Z5723,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u90 Z908 90),(R Z5035 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1900 117),Z5858,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z7078,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,Z4411,Z303,Z303⟩,⟨Z1119,Z5188,Z1119,Z1119⟩,⟨(R u106 Z2175 106),Z6214,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2936 121),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4775 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5566,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2370 u42 42),(R (R Z6492 u64 64) u128 128),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3331⟩,⟨⟨(R u47 Z709 47),(R Z4897 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1635 96),Z5748,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2634,(R (R Z6828 u64 64) u128 128),Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z5051,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 Z1963 104),Z5962,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2784 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4604,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,Z5259,Z1161,Z1161⟩,⟨Z2219,Z6280,Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4823 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1481,Z5662,Z1481,Z1481⟩,⟨(R u47 Z2412 47),Z6602,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3386⟩,⟨⟨(R u47 Z725 47),Z4926,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1734 u42 42),Z5801,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,Z6885,Z2671,Z2671⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z779 u32 32),Z4995,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R Z5827 u109 109),Z1805,Z1805⟩,⟨Z2713,Z6952,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z206 65),Z4076,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),Z5131,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z2065 104),Z6044,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2836 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4730,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u32 32),Z5300,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2272 106),Z6350,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7765 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4869 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1541 96),Z5702,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u104 Z2495 104),Z6721,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5023,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z5843,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R Z4158 u109 109),Z251,Z251⟩,⟨Z1098,(R Z5168 u109 109),Z1098,Z1098⟩,⟨(R u57 Z2095 57),(R Z6126 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2907 u128 128),Z7457,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4756 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z5554,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨Z2320,Z6430,Z2320,Z2320⟩,(R Z3208 u128 128)⟩,⟨⟨Z668,(R Z4885 u78 78),Z668,Z668⟩,⟨(R u96 Z1587 96),(R Z5727 u109 109),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,Z6767,Z2582,Z2582⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z5039,Z940,Z940⟩,⟨(R u117 Z1913 117),Z5864,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,(R Z4484 u109 109),Z317,Z317⟩,⟨Z1126,Z5192,Z1126,Z1126⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6232 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z2942 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4779 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5574,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u106 Z2391 106),(R Z6526 u92 92),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨Z713,(R Z4901 u78 78),Z713,Z713⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5789 u109 109),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2645,Z6844,Z2645,Z2645⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3963,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),Z5055,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z5978,Z1970,Z1970⟩,⟨(R u117 Z2788 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4620,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7697 u92 92),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z609,(R (R Z4841 u78 78) u109 109),Z609,Z609⟩,⟨Z1497,Z5679,Z1497,Z1497⟩,⟨(R u47 Z2416 47),Z6638,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3413⟩,⟨⟨Z736,Z4933,Z736,Z736⟩,⟨(R u106 Z1740 106),Z5809,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2684,Z6901,Z2684,Z2684⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),Z5001,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1815,(R Z5831 u109 109),Z1815,Z1815⟩,⟨Z2717,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z213 65),(R Z4089 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R Z5140 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2070 104),(R Z6058 u92 92),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2846 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4737 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5309,Z1212,Z1212⟩,⟨Z2278,Z6366,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7796 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z656,(R Z4873 u78 78),Z656,Z656⟩,⟨Z1568,Z5706,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6733,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z885 u26 26),Z5027,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1860 68),Z5847,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z7053,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4200,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1103,Z5172,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z526,(R Z4761 u78 78),Z526,Z526⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z5558,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2352,(R Z6450 u92 92),Z2352,Z2352⟩,(R Z3233 u64 64)⟩,⟨⟨Z672,(R Z4889 u78 78),Z672,Z672⟩,⟨(R u91 Z1591 91),(R Z5731 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2602,(R (R Z6778 u64 64) u128 128),Z2602,Z2602⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z948 91),Z5043,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1942,Z5868,Z1942,Z1942⟩,⟨(R u53 Z2760 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z327,Z4508,Z327,Z327⟩,⟨Z1134,Z5228,Z1134,Z1134⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4783 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1459,Z5582,Z1459,Z1459⟩,⟨(R u47 Z2404 47),Z6556,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3359⟩,⟨⟨Z717,(R Z4913 u109 109),Z717,Z717⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z5793 u109 109),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2660,(R (R Z6862 u64 64) u128 128),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4024 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),Z5064,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2007 104),Z6002,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2808 53),Z7261,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4648 u109 109),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1175,Z5284,Z1175,Z1175⟩,⟨(R Z2238 u111 111),Z6310,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z620,(R Z4846 u78 78),Z620,Z620⟩,⟨Z1508,(R Z5685 u109 109),Z1508,Z1508⟩,⟨(R u47 Z2420 47),Z6682,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3420⟩,⟨⟨Z743,Z4970,Z743,Z743⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨Z2695,(R (R Z6916 u64 64) u128 128),Z2695,Z2695⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z794 96),Z5006,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1822 4),(R Z5835 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z4112,Z225,Z225⟩,⟨(R u117 Z1065 117),Z5158,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2076 104),Z6094,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7394 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4743 u78 78) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1219 96),(R Z5524 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2282 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3180 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z660,(R (R Z4877 u78 78) u109 109),Z660,Z660⟩,⟨(R (R Z1578 u27 27) u32 32),Z5719,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6744,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z899 90),(R Z5031 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,Z5852,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4248,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1114,Z5182,Z1114,Z1114⟩,⟨(R u106 Z2163 106),Z6178,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),Z7499,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4766 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z5562 u109 109),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨Z2362,Z6486,Z2362,Z2362⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z705,(R Z4893 u78 78),Z705,Z705⟩,⟨(R u91 Z1596 91),Z5737,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2610 u122 122),Z6789,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z958 91),Z5047,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1952 104),Z5872,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2780 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z332,Z4552,Z332,Z332⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4818 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z5586,Z1472,Z1472⟩,⟨(R u47 Z2408 47),Z6584,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3376⟩,⟨⟨(R u47 Z721 47),Z4918,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u65 Z1698 65),Z5797,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R Z6877 u64 64) u128 128),Z2666,Z2666⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4035 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),Z5070,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2029 u111 111),Z6022,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4672,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R Z5288 u109 109),Z1179,Z1179⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z7739,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z625,(R (R Z4851 u78 78) u109 109),Z625,Z625⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5692,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2454,(R (R Z6698 u64 64) u128 128),Z2454,Z2454⟩,Z3427⟩,⟨⟨(R Z754 u111 111),Z4974,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1788,(R Z5817 u109 109),Z1788,Z1788⟩,⟨Z2701,Z6923,Z2701,Z2701⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,Z4991,Z762,Z762⟩,⟨Z1799,(R Z5822 u109 109),Z1799,Z1799⟩,⟨Z2707,Z6937,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z192 1),Z4052,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1023,Z5112,Z1023,Z1023⟩,⟨(R u104 Z2061 104),Z6038,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2833 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1192,Z5296,Z1192,Z1192⟩,⟨(R u106 Z2269 106),Z6342,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),Z7759,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4857 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1535,Z5698,Z1535,Z1535⟩,⟨(R (R Z2480 u40 40) u64 64),Z6715,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5011,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1838 4),Z5840,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z4120,Z248,Z248⟩,⟨Z1088,Z5164,Z1088,Z1088⟩,⟨(R u104 Z2081 104),Z6110,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2897 104),Z7449,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z493,(R Z4748 u78 78),Z493,Z493⟩,⟨(R u96 Z1228 96),Z5541,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2299 47),Z6414,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7848 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z665,(R (R Z4882 u78 78) u109 109),Z665,Z665⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5724,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2576,(R (R Z6763 u64 64) u128 128),Z2576,Z2576⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z913,Z5036,Z913,Z913⟩,⟨(R u117 Z1903 117),Z5859,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z304,Z4416,Z304,Z304⟩,⟨Z1122,Z5189,Z1122,Z1122⟩,⟨(R u106 Z2177 106),Z6218,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2937 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4776 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5569,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u106 Z2385 106),(R Z6498 u92 92),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3337⟩,⟨⟨Z710,(R Z4898 u78 78),Z710,Z710⟩,⟨(R u96 Z1640 96),Z5749,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2635,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2635,Z2635⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z5052,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z1964 104),Z5966,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2785 117),(R Z7191 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4608,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1162,(R Z5260 u109 109),Z1162,Z1162⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u121 Z3027 121),(R (R Z7684 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z599,(R Z4824 u78 78),Z599,Z599⟩,⟨Z1487,(R Z5672 u109 109),Z1487,Z1487⟩,⟨(R u47 Z2413 47),(R (R Z6626 u64 64) u128 128),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3388⟩,⟨⟨Z732,Z4928,Z732,Z732⟩,⟨Z1735,Z5804,Z1735,Z1735⟩,⟨Z2675,Z6886,Z2675,Z2675⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,Z4998,Z780,Z780⟩,⟨Z1808,(R Z5828 u109 109),Z1808,Z1808⟩,⟨Z2714,(R (R Z6970 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z207 65),Z4080,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1041 53),Z5134,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 Z2066 104),Z6046,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2843 117),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),Z5305,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2273,Z6354,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,(R Z4870 u78 78),Z653,Z653⟩,⟨(R u90 Z1544 90),Z5703,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u104 Z2498 104),Z6727,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5024,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5844,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7038,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,Z4162,Z254,Z254⟩,⟨Z1099,(R Z5169 u109 109),Z1099,Z1099⟩,⟨(R u57 Z2100 57),Z6134,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4757 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z5555,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,Z3211⟩,⟨⟨Z669,(R Z4886 u78 78),Z669,Z669⟩,⟨(R u96 Z1588 96),(R Z5728 u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2584,Z6769,Z2584,Z2584⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z941 u27 27),Z5040,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1919 u109 109),Z5865,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2757 53),Z7133,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z321,Z4492,Z321,Z321⟩,⟨Z1127,Z5224,Z1127,Z1127⟩,⟨(R (R u106 Z2186 106) u122 122),Z6234,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R Z7577 u64 64) u128 128),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4780 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z6530 u64 64) u92 92) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3353⟩,⟨⟨(R u47 Z714 47),(R Z4902 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5790 u109 109),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2646,Z6846,Z2646,Z2646⟩,Z3608⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3976 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),Z5056,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u117 Z2789 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4624 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,Z5281,Z1169,Z1169⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R u121 Z3037 121),(R Z7703 u92 92),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z615,(R Z4842 u78 78),Z615,Z615⟩,⟨(R Z1498 u89 89),(R Z5680 u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u47 Z2417 47),Z6646,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3415⟩,⟨⟨Z737,Z4935,Z737,Z737⟩,⟨(R u106 Z1743 106),Z5810,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2692,Z6902,Z2692,Z2692⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),Z5003,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1816,(R Z5832 u109 109),Z1816,Z1816⟩,⟨Z2718,Z6997,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z214 65),(R Z4091 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),Z5145,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2071 104),Z6074,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2847 117),Z7379,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4739 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1213 96),Z5310,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2279 106),Z6374,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7802 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,(R Z4874 u78 78),Z657,Z657⟩,⟨Z1569,Z5707,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6738,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,Z5028,Z887,Z887⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5849,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2743 117),Z7058,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4220,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1105,Z5175,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6168 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),Z7484,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4763 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R Z5559 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z6466,Z2356,Z2356⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z675,(R Z4890 u78 78),Z675,Z675⟩,⟨(R u91 Z1592 91),Z5734,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2607 u122 122),Z6781,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z952 91),Z5044,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1945 u40 40),Z5869,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2761 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z328,Z4520,Z328,Z328⟩,⟨Z1135,Z5229,Z1135,Z1135⟩,⟨Z2191,Z6246,Z2191,Z2191⟩,⟨Z2999,(R (R Z7617 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4814 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z5583,Z1469,Z1469⟩,⟨(R u47 Z2405 47),(R (R Z6566 u64 64) u128 128),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3372⟩,⟨⟨(R u47 Z718 47),Z4914,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u1 Z1663 1),(R Z5794 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6865,Z2661,Z2661⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4025 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R Z5065 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2009 104),Z6010,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2809 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4662,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R Z5285 u109 109),Z1176,Z1176⟩,⟨Z2239,Z6312,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,(R Z4847 u78 78),Z621,Z621⟩,⟨Z1509,(R Z5686 u109 109),Z1509,Z1509⟩,⟨(R u47 Z2421 47),(R (R Z6686 u64 64) u128 128),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3422⟩,⟨⟨Z745,(R Z4971 u109 109),Z745,Z745⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨Z2697,Z6917,Z2697,Z2697⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z803 96),Z5007,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1827 4),(R Z5836 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z7009,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z4116,Z228,Z228⟩,⟨(R u117 Z1067 117),Z5159,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2077 104),(R (R Z6098 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2881 u64 64),(R (R Z7397 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4744 u78 78),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u96 Z1222 96),Z5525,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2284 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3181 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z661,(R (R Z4878 u78 78) u109 109),Z661,Z661⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5720,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6747 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z901 90),(R Z5032 u109 109),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u53 Z1874 53),Z5855,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z7071 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨Z1115,Z5183,Z1115,Z1115⟩,⟨(R u106 Z2166 106),Z6182,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2928 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4767 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R Z5563 u109 109),(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,⟨Z2363,(R (R Z6489 u64 64) u128 128),Z2363,Z2363⟩,(R Z3263 u111 111)⟩,⟨⟨Z706,(R Z4894 u78 78),Z706,Z706⟩,⟨(R u91 Z1598 91),Z5742,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2611 u122 122),Z6791,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z961 91),Z5048,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1954 104),Z5947,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2781 117),Z7173,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z333,(R Z4592 u109 109),Z333,Z333⟩,⟨Z1156,(R Z5250 u109 109),Z1156,Z1156⟩,⟨(R u47 Z2200 47),Z6266,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3010 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4819 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z5654,Z1473,Z1473⟩,⟨(R u47 Z2409 47),Z6586,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3382⟩,⟨⟨Z722,Z4919,Z722,Z722⟩,⟨(R u65 Z1700 65),Z5798,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6879,Z2667,Z2667⟩,Z3639⟩⟩,⟨⟨⟨Z175,(R Z4039 u78 78),Z175,Z175⟩,⟨(R u68 Z1008 68),Z5072,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z2057 104),(R (R Z6026 u64 64) u128 128),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2819 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4674,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1180,(R Z5289 u109 109),Z1180,Z1180⟩,⟨(R Z2264 u42 42),Z6322,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3075 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z637,(R Z4852 u78 78),Z637,Z637⟩,⟨(R u96 Z1528 96),Z5693,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2455 47),(R (R Z6700 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3428⟩,⟨⟨(R Z755 u111 111),Z4975,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1789,(R Z5818 u109 109),Z1789,Z1789⟩,⟨Z2703,Z6928,Z2703,Z2703⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z771,Z4993,Z771,Z771⟩,⟨Z1802,(R Z5823 u109 109),Z1802,Z1802⟩,⟨Z2709,Z6942,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z193 1),Z4056,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u53 Z1027 53),Z5113,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z2062 104),Z6040,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2834 117),Z7330,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4724,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5297,Z1195,Z1195⟩,⟨(R u106 Z2270 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3102 u92 92) u122 122),(R (R Z7762 u64 64) u128 128),(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4858 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5699,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R u104 Z2491 104),Z6716,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5021 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1848 68),Z5841,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z4136,Z249,Z249⟩,⟨Z1090,(R Z5165 u109 109),Z1090,Z1090⟩,⟨(R u104 Z2082 104),Z6118,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2901 104),Z7451,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4749 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1231,(R Z5551 u109 109),Z1231,Z1231⟩,⟨Z2304,Z6418,Z2304,Z2304⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z666,(R Z4883 u78 78),Z666,Z666⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z5725 u109 109),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2580,Z6764,Z2580,Z2580⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,Z5037,Z917,Z917⟩,⟨(R u117 Z1907 117),Z5860,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z306,Z4420,Z306,Z306⟩,⟨Z1124,Z5190,Z1124,Z1124⟩,⟨(R u106 Z2180 106),Z6226,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2939 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4777 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5570,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u106 Z2386 106),(R Z6500 u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3341⟩,⟨⟨Z711,(R Z4899 u78 78),Z711,Z711⟩,⟨(R u96 Z1646 96),Z5751,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2639,Z6841,Z2639,Z2639⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),Z5053,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z1965 104),Z5970,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2786 117),Z7193,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4612,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,(R Z5277 u109 109),Z1163,Z1163⟩,⟨Z2224,(R (R Z6290 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z3028 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z602,(R Z4825 u78 78),Z602,Z602⟩,⟨(R Z1495 u89 89),Z5673,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u47 Z2414 47),(R (R Z6628 u64 64) u128 128),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3390⟩,⟨⟨Z733,(R Z4929 u109 109),Z733,Z733⟩,⟨(R Z1736 u42 42),Z5806,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,Z6897,Z2677,Z2677⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z781 u32 32),Z4999,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1813,(R Z5829 u109 109),Z1813,Z1813⟩,⟨Z2715,(R (R Z6981 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z208 65),Z4087,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),Z5135,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z2067 104),Z6050,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2844 117),Z7358,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4733 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,Z5306,Z1209,Z1209⟩,⟨Z2274,(R Z6358 u92 92),Z2274,Z2274⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7790 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,(R Z4871 u78 78),Z654,Z654⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z859 u89 89),Z5025,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5845,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2740 117),(R Z7042 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z4184,Z264,Z264⟩,⟨Z1100,(R Z5170 u109 109),Z1100,Z1100⟩,⟨(R u57 Z2102 57),Z6154,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,(R Z4759 u78 78),Z523,Z523⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z5556,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨Z2350,Z6442,Z2350,Z2350⟩,(R u47 Z3230 47)⟩,⟨⟨Z670,(R Z4887 u78 78),Z670,Z670⟩,⟨(R u96 Z1589 96),(R Z5729 u109 109),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2585,Z6770,Z2585,Z2585⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z942 u27 27),Z5041,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z322,Z4496,Z322,Z322⟩,⟨Z1128,Z5226,Z1128,Z1128⟩,⟨(R (R u106 Z2187 106) u122 122),Z6236,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2947 57),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4781 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1448,Z5580,Z1448,Z1448⟩,⟨(R u47 Z2402 47),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3355⟩,⟨⟨(R u47 Z715 47),(R Z4903 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5791 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2647,(R (R Z6847 u64 64) u128 128),Z2647,Z2647⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4016 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z986 4),Z5059,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨Z2806,Z7253,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4639 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,Z5282,Z1172,Z1172⟩,⟨(R Z2236 u111 111),Z6302,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,(R Z4843 u78 78),Z618,Z618⟩,⟨(R Z1499 u89 89),(R Z5683 u109 109),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u47 Z2418 47),(R (R Z6650 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3417⟩,⟨⟨Z739,Z4967,Z739,Z739⟩,⟨(R u106 Z1749 106),Z5811,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2693,Z6908,Z2693,Z2693⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),(R Z5004 u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1817,(R Z5833 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2721 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4092 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),Z5147,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2072 104),Z6082,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2848 117),Z7388,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4740 u78 78),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u96 Z1216 96),Z5311,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2280 106),Z6386,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7811 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z658,(R Z4875 u78 78),Z658,Z658⟩,⟨Z1573,(R Z5717 u109 109),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6739,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z888 u26 26),(R Z5029 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5850,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2744 117),Z7059,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,(R Z4224 u109 109),Z277,Z277⟩,⟨Z1110,Z5176,Z1110,Z1110⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R (R Z7485 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4764 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),(R Z5560 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2357,Z6474,Z2357,Z2357⟩,(R Z3259 u128 128)⟩,⟨⟨Z676,(R Z4891 u78 78),Z676,Z676⟩,⟨Z1593,Z5735,Z1593,Z1593⟩,⟨(R Z2608 u122 122),Z6783,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u91 Z954 91),Z5045,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1948 u40 40),Z5870,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2762 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z329,(R Z4524 u109 109),Z329,Z329⟩,⟨Z1137,Z5231,Z1137,Z1137⟩,⟨(R u47 Z2194 47),Z6256,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3000 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4815 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,Z5584,Z1470,Z1470⟩,⟨(R u47 Z2406 47),(R (R Z6568 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3373⟩,⟨⟨Z719,Z4915,Z719,Z719⟩,⟨(R u65 Z1689 65),(R Z5795 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R (R Z6868 u64 64) u128 128),Z2663,Z2663⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4027 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z5066,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2010 104),Z6014,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2810 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4664,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R Z5286 u109 109),Z1177,Z1177⟩,⟨(R Z2240 u111 111),Z6314,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3052,(R (R (R Z7732 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z622,(R Z4848 u78 78),Z622,Z622⟩,⟨Z1510,Z5690,Z1510,Z1510⟩,⟨(R u47 Z2423 47),(R (R Z6688 u64 64) u128 128),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3424⟩,⟨⟨Z748,Z4972,Z748,Z748⟩,⟨Z1782,Z5815,Z1782,Z1782⟩,⟨Z2698,Z6918,Z2698,Z2698⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z804 96),Z5008,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),(R Z5837 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z237,Z4117,Z237,Z237⟩,⟨(R u117 Z1069 117),Z5160,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2078 104),(R (R Z6100 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7429,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4745 u78 78),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u96 Z1223 96),Z5531,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2285,Z6402,Z2285,Z2285⟩,⟨(R Z3182 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z662,(R (R Z4879 u78 78) u109 109),Z662,Z662⟩,⟨(R u96 Z1581 96),Z5721,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6748,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z903,(R Z5033 u109 109),Z903,Z903⟩,⟨(R u53 Z1879 53),Z5856,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z7072,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z301,(R Z4392 u109 109),Z301,Z301⟩,⟨Z1116,Z5184,Z1116,Z1116⟩,⟨(R u106 Z2169 106),Z6186,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2929 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,(R Z4770 u78 78),Z541,Z541⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R Z5564 u109 109),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨Z2364,(R (R Z6490 u64 64) u128 128),Z2364,Z2364⟩,Z3317⟩,⟨⟨Z707,(R Z4895 u78 78),Z707,Z707⟩,⟨Z1599,Z5746,Z1599,Z1599⟩,⟨Z2613,(R (R Z6792 u64 64) u128 128),Z2613,Z2613⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z966,Z5049,Z966,Z966⟩,⟨(R u104 Z1961 104),Z5954,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2782 117),Z7179,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨Z1158,Z5251,Z1158,Z1158⟩,⟨(R u47 Z2207 47),Z6274,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3011 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4820 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R Z5655 u109 109),Z1475,Z1475⟩,⟨(R u47 Z2410 47),Z6594,(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3384⟩,⟨⟨(R u47 Z723 47),Z4920,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1706,Z5799,Z1706,Z1706⟩,⟨Z2668,(R (R Z6880 u64 64) u128 128),Z2668,Z2668⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4045 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),Z5106,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z2058 104),(R (R Z6028 u64 64) u128 128),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2820 53),Z7297,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4676,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1181,(R Z5290 u109 109),Z1181,Z1181⟩,⟨(R Z2266 u42 42),Z6330,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3086,(R (R Z7747 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z639,(R Z4853 u78 78),Z639,Z639⟩,⟨(R u96 Z1530 96),Z5694,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2458 47),(R (R Z6710 u64 64) u128 128),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3430⟩,⟨⟨(R Z756 u111 111),Z4976,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1792,(R Z5819 u109 109),Z1792,Z1792⟩,⟨Z2704,Z6930,Z2704,Z2704⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,(R Z4994 u109 109),Z773,Z773⟩,⟨Z1803,(R Z5824 u109 109),Z1803,Z1803⟩,⟨Z2710,(R (R Z6945 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z202 65),Z4068,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),Z5114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2064 104),Z6042,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2835 117),Z7341,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4727,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u32 32),Z5298,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2271 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),Z7764,(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4868 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5701,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2493,Z6719,Z2493,Z2493⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5842,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2737 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z4156,Z250,Z250⟩,⟨Z1093,(R Z5166 u109 109),Z1093,Z1093⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u104 Z2904 104),(R (R Z7452 u64 64) u128 128),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z515,(R Z4750 u78 78),Z515,Z515⟩,⟨(R u90 Z1331 90),Z5552,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2310 47),Z6422,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z667,(R Z4884 u78 78),Z667,Z667⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5726 u109 109),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2581,Z6766,Z2581,Z2581⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z938 u27 27),Z5038,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1909 117),Z5861,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z307,Z4480,Z307,Z307⟩,⟨Z1125,Z5191,Z1125,Z1125⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z6230 u64 64) u128 128),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2940 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4778 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5571,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2388,(R Z6518 u92 92),Z2388,Z2388⟩,Z3351⟩,⟨⟨(R u47 Z712 47),(R Z4900 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5752,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2644,Z6843,Z2644,Z2644⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),Z5054,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z1966 104),Z5974,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2787 117),Z7198,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4616,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1165,Z5278,Z1165,Z1165⟩,⟨Z2225,(R (R Z6292 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z603,(R Z4840 u78 78),Z603,Z603⟩,⟨(R Z1496 u89 89),Z5675,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u47 Z2415 47),Z6634,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3412⟩,⟨⟨Z734,Z4930,Z734,Z734⟩,⟨(R Z1738 u42 42),Z5808,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,(R (R Z6900 u64 64) u128 128),Z2683,Z2683⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z782 u32 32),Z5000,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1814,(R Z5830 u109 109),Z1814,Z1814⟩,⟨Z2716,(R Z6985 u92 92),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z212 65),Z4088,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),Z5136,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2068 104),Z6054,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2845 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),Z5307,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2275,Z6362,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7793 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z655,(R Z4872 u78 78),Z655,Z655⟩,⟨Z1567,Z5705,Z1567,Z1567⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,Z5026,Z864,Z864⟩,⟨(R u68 Z1859 68),Z5846,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z4186,Z270,Z270⟩,⟨Z1101,(R Z5171 u109 109),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6162,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4760 u78 78) u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z5557,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨Z2351,(R (R Z6446 u64 64) u128 128),Z2351,Z2351⟩,(R u47 Z3231 47)⟩,⟨⟨Z671,(R Z4888 u78 78),Z671,Z671⟩,⟨(R u91 Z1590 91),(R Z5730 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2598,Z6775,Z2598,Z2598⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z945 91),Z5042,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1929,Z5867,Z1929,Z1929⟩,⟨(R u53 Z2759 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z323,Z4504,Z323,Z323⟩,⟨Z1129,(R Z5227 u109 109),Z1129,Z1129⟩,⟨(R (R u106 Z2188 106) u122 122),Z6238,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2948 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4782 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,Z5581,Z1450,Z1450⟩,⟨(R u47 Z2403 47),Z6554,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3357⟩,⟨⟨Z716,Z4912,Z716,Z716⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5792 u109 109),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2649,(R (R Z6855 u64 64) u128 128),Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4020 u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),Z5061,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1995 47),Z5994,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2807 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4644 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,Z5283,Z1174,Z1174⟩,⟨(R Z2237 u111 111),(R Z6306 u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7723 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,(R Z4845 u78 78),Z619,Z619⟩,⟨Z1500,(R Z5684 u109 109),Z1500,Z1500⟩,⟨(R u47 Z2419 47),Z6674,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3418⟩,⟨⟨Z742,Z4968,Z742,Z742⟩,⟨(R u106 Z1755 106),Z5812,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,Z6913,Z2694,Z2694⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z792 96),Z5005,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1818,(R Z5834 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z7005,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4108,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z5157 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2073 104),Z6086,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,(R (R Z7391 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z440,(R Z4742 u78 78),Z440,Z440⟩,⟨(R u96 Z1217 96),Z5312,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2281 106),Z6394,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3179 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z659,(R (R Z4876 u78 78) u109 109),Z659,Z659⟩,⟨(R (R Z1574 u27 27) u32 32),Z5718,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6740,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z895 90),(R Z5030 u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1864 68),Z5851,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z7064,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4243,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1113,Z5177,Z1113,Z1113⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z532,(R Z4765 u78 78),Z532,Z532⟩,⟨(R u91 Z1387 91),(R Z5561 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,Z6478,Z2358,Z2358⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z678,(R Z4892 u78 78),Z678,Z678⟩,⟨Z1595,Z5736,Z1595,Z1595⟩,⟨Z2609,Z6784,Z2609,Z2609⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z956,Z5046,Z956,Z956⟩,⟨Z1949,Z5871,Z1949,Z1949⟩,⟨(R u53 Z2763 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,Z4548,Z330,Z330⟩,⟨Z1146,Z5233,Z1146,Z1146⟩,⟨(R u47 Z2196 47),Z6258,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3001 57),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4817 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,Z5585,Z1471,Z1471⟩,⟨(R u47 Z2407 47),Z6582,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3375⟩,⟨⟨(R u47 Z720 47),Z4917,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u65 Z1692 65),Z5796,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6874,Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4031 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),Z5067,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z2013 104),Z6016,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2817 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4668,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1178,(R Z5287 u109 109),Z1178,Z1178⟩,⟨(R Z2241 u111 111),Z6316,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3072,Z7737,Z3072,Z3072⟩⟩,⟨⟨Z623,(R Z4850 u78 78),Z623,Z623⟩,⟨Z1520,Z5691,Z1520,Z1520⟩,⟨(R u47 Z2426 47),Z6694,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3425⟩,⟨⟨(R Z753 u111 111),Z4973,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨Z2699,Z6922,Z2699,Z2699⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u78 78),Z5009,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1833 4),Z5838,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7017,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z242,Z4118,Z242,Z242⟩,⟨Z1070,Z5162,Z1070,Z1070⟩,⟨(R u104 Z2079 104),Z6102,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u104 Z2891 104),(R (R Z7433 u64 64) u128 128),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4746 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1224,Z5533,Z1224,Z1224⟩,⟨Z2287,(R Z6406 u92 92),Z2287,Z2287⟩,⟨Z3183,(R (R Z7832 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z663,(R (R Z4880 u78 78) u109 109),Z663,Z663⟩,⟨(R u96 Z1582 96),Z5722,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u90 Z905 90),(R Z5034 u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1885 53),Z5857,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z7073,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z302,Z4408,Z302,Z302⟩,⟨Z1118,Z5187,Z1118,Z1118⟩,⟨(R u106 Z2173 106),Z6206,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R Z7513 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,(R Z4773 u78 78),Z546,Z546⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R Z5565 u109 109),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨Z2368,(R (R Z6491 u64 64) u128 128),Z2368,Z2368⟩,Z3319⟩,⟨⟨Z708,(R Z4896 u78 78),Z708,Z708⟩,⟨(R u96 Z1634 96),Z5747,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z970,Z5050,Z970,Z970⟩,⟨(R u104 Z1962 104),Z5958,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2783 117),Z7184,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4600,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,Z5252,Z1160,Z1160⟩,⟨Z2217,Z6278,Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4822 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z5660,Z1476,Z1476⟩,⟨(R u47 Z2411 47),(R (R Z6600 u64 64) u128 128),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3385⟩,⟨⟨(R u47 Z724 47),Z4923,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨Z2670,(R (R Z6883 u64 64) u128 128),Z2670,Z2670⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4047 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),Z5108,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2059 104),Z6030,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2821 53),Z7298,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨Z1182,(R Z5291 u109 109),Z1182,Z1182⟩,⟨Z2267,Z6334,Z2267,Z2267⟩,⟨(R (R Z3099 u122 122) u128 128),Z7750,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4854 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u90 Z1531 90),Z5695,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2461 47),(R (R Z6712 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3441⟩,⟨⟨(R Z757 u111 111),Z4977,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1796,(R Z5820 u109 109),Z1796,Z1796⟩,⟨Z2705,(R (R Z6931 u64 64) u128 128),Z2705,Z2705⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28759 ok28759)
