import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s17069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886979388424246) (lf 90117) (lf 90117)) (node (lf 12550791339) (lf 882783598598979598) (lf 12550791339) (lf 12550791339)) (lf 138553499295962) (lf 3424633)) (node (node (lf 13624270987) (lf 981886980193992762) (lf 13624270987) (lf 13624270987)) (node (lf 11585104750433446281258) (lf 7969714100451206758426) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 811051) (lf 837764092583575580)) (node (node (lf 2214797333) (lf 1008926170144309338) (lf 2214797333) (lf 2214797333)) (node (lf 5973286983) (lf 120952588042320) (lf 5973286983) (lf 5973286983)) (lf 3178761) (lf 6862963501421172195358)) (node (node (lf 88521357615247) (lf 747674510265991180) (lf 88521357615247) (lf 88521357615247)) (lf 102762974726248130400632900) (lf 3227973) (lf 8043618180232095678508))) (node (node (node (lf 1335443) (lf 1008919572671742006) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 6936696429023057936404) (lf 130304812916909) (lf 130304812916909)) (lf 53332690018337) (lf 112159246352412)) (node (node (lf 81605370651179753903570950) (lf 112157031825484) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107757) (lf 84668704227354) (lf 8389107757) (lf 8389107757)) (lf 16980484325) (lf 113254932594716)) (node (node (lf 50029859676187) (lf 972874283179769904) (lf 50029859676187) (lf 50029859676187)) (lf 6107553867) (lf 3277077) (lf 7527109338470707314718)) (node (node (lf 123156108132504) (lf 8117414146134136815628) (lf 123156108132504) (lf 123156108132504)) (lf 66526963769429) (lf 3260753) (lf 1008900881376870444))) (node (node (node (lf 1171591) (lf 1135030259721961526) (lf 1171591) (lf 1171591)) (node (lf 11879702671) (lf 8117540251321749930004) (lf 11879702671) (lf 11879702671)) (lf 15101264032) (lf 86870478979102)) (node (node (lf 10805715087) (lf 113255469711438) (lf 10805715087) (lf 10805715087)) (node (lf 499745) (lf 87967239110688) (lf 499745) (lf 499745)) (lf 958515) (lf 112155958018076)) (node (node (lf 33537319477275) (lf 6936642381429482881036) (lf 33537319477275) (lf 33537319477275)) (lf 121509793849541) (lf 3277089) (lf 9298086841542593069086)) (node (node (lf 1368103) (lf 5682263785514463297550) (lf 1368103) (lf 1368103)) (lf 104576584825607806998102042) (lf 3391835) (lf 8264979110216524578862))) (node (node (node (lf 1253521) (lf 8265069188806141919290) (lf 1253521) (lf 1253521)) (node (lf 103366442385556) (lf 6936804516513626652694) (lf 103366442385556) (lf 103366442385556)) (lf 13208364209916567371814) (lf 123154228772960)) (node (node (lf 83418980732527781374738436) (lf 119854821228628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907571876035) (lf 7969885253729721565240) (lf 125907571876035) (lf 125907571876035)) (lf 1007707) (lf 6845808668)) (node (node (lf 51131384569877) (lf 5903651734897633214476) (lf 51131384569877) (lf 51131384569877)) (lf 13893189830) (lf 3408183) (lf 9298185920734395400222)) (node (node (lf 12416524455) (lf 6789122473134578204686) (lf 12416524455) (lf 12416524455)) (lf 68725718605853) (lf 3309929) (lf 981880382318886958)))) (node (node (node (node (lf 286731) (lf 102262634922038) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 972855591146553358) (lf 33538393350157) (lf 33538393350157)) (lf 53332690034775) (lf 3219847)) (node (node (lf 42333143965709) (lf 1008908579166224442) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107371) (lf 6936768489915630878746) (lf 12685107371) (lf 12685107371)) (lf 1941675) (lf 837765192095219740)) (node (node (lf 10268893333) (lf 1135026961187127386) (lf 10268893333) (lf 10268893333)) (lf 5973352521) (lf 3293449) (lf 774706005379743774)) (node (node (lf 10805829775) (lf 7969786150348663422988) (lf 10805829775) (lf 10805829775)) (lf 52232775720983) (lf 3211591) (lf 9297996777246626889772))) (node (node (node (lf 106501) (lf 119852807913526) (lf 106501) (lf 106501)) (node (lf 8707709976289488486564) (lf 6936768486617095995412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332555800657) (lf 119855827861532)) (node (node (lf 7600770206283894702214) (lf 1008918473160179788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980091067) (lf 7969741125347505913888) (lf 16980091067) (lf 16980091067)) (lf 16980484269) (lf 123151745204252)) (node (node (lf 50031738707979) (lf 990910671921840216) (lf 50031738707979) (lf 50031738707979)) (lf 13758980235) (lf 3227927) (lf 8043618172535514284062)) (node (node (lf 11208532131) (lf 891789697402585100) (lf 11208532131) (lf 11208532131)) (lf 103972048137830297449857048) (lf 3473749) (lf 1135001672419688492))) (node (node (node (lf 204817) (lf 138546787582006) (lf 204817) (lf 204817)) (node (lf 792729753094504590) (lf 7231817313704694988822) (lf 792729753094504590) (lf 792729753094504590)) (lf 811043) (lf 86870479274014)) (node (node (lf 11879587985) (lf 981897976518230094) (lf 11879587985) (lf 11879587985)) (node (lf 1441184869865881632) (lf 6936768495413189017636) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 679987) (lf 1135019264605519900)) (node (node (lf 51129237069845) (lf 666609716973174796) (lf 51129237069845) (lf 51129237069845)) (lf 121509793800333) (lf 3309861) (lf 86869472346142)) (node (node (lf 783718705347707014) (lf 5903633721598635327502) (lf 783718705347707014) (lf 783718705347707014)) (lf 120960977551514) (lf 3539291) (lf 9297996778346138517550))) (node (node (node (lf 1646745) (lf 981886979388637242) (lf 1646745) (lf 1646745)) (node (lf 12617810068) (lf 7305757412386998288406) (lf 12617810068) (lf 12617810068)) (lf 13282128667113555558440) (lf 138547525812344)) (node (node (lf 47832447049751) (lf 1135030259721961556) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 7969885255928744820796) (lf 1630279) (lf 1630279)) (lf 139104127525053) (lf 1026940568519524380)) (node (node (lf 18144022454295) (lf 7969687071156861091852) (lf 18144022454295) (lf 18144022454295)) (lf 12396644407632502292552) (lf 3309881) (lf 783720896786710572)) (node (node (lf 15637749925) (lf 8117288046444081840142) (lf 15637749925) (lf 15637749925)) (lf 68725987057741) (lf 3539307) (lf 981880383124226094)))) (node (node (node (node (lf 1138821) (lf 112155958018102) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 675621314274443284) (lf 103915728511147) (lf 103915728511147)) (lf 52232909938767) (lf 3441021)) (node (node (lf 81000834017446539126980612) (lf 102262635282490) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 8117396139432208695322) (lf 1548349) (lf 1548349)) (lf 7315693645) (lf 95663283355676)) (node (node (lf 10805780629) (lf 123153356210272) (lf 10805780629) (lf 10805780629)) (lf 14564270279) (lf 3260685) (lf 837756396002263070)) (node (node (lf 2214846493) (lf 7231952416195958210572) (lf 2214846493) (lf 2214846493)) (lf 12617996333166656897046) (lf 3391821) (lf 981879282807242796))) (node (node (node (lf 1155205) (lf 123151745466422) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 8117396136133673811988) (lf 1433647) (lf 1433647)) (lf 6510321697) (lf 9060679708)) (node (node (lf 1187857) (lf 981896875798642764) (lf 1187857) (lf 1187857)) (node (lf 1532079) (lf 7969822190140798730272) (lf 1532079) (lf 1532079)) (lf 7449731119) (lf 927843783054671900)) (node (node (lf 120409073868947) (lf 7969633027961332547596) (lf 120409073868947) (lf 120409073868947)) (lf 14698504387) (lf 3162395) (lf 9297996769550045495326)) (node (node (lf 10773096719422698307588) (lf 972854491232206860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14564262040) (lf 3473751) (lf 981880382318624814))) (node (node (node (lf 598057) (lf 8043699252721969889338) (lf 598057) (lf 598057)) (node (lf 11879702697) (lf 6936696430122569564182) (lf 11879702697) (lf 11879702697)) (lf 107598678076771388835266596) (lf 102263641767994)) (node (node (lf 1812127763) (lf 1135020364117508174) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 6936804530807277813808) (lf 13624713411) (lf 13624713411)) (lf 8389566549) (lf 5772050460)) (node (node (lf 18143888187405) (lf 6789077436038792790028) (lf 18143888187405) (lf 18143888187405)) (lf 1695823) (lf 3440941) (lf 86869472362526)) (node (node (lf 2751782949) (lf 7969669057857863204878) (lf 2751782949) (lf 2751782949)) (lf 53332555817037) (lf 3457381) (lf 9298077843139431333934))) (node (node (node (lf 1812045835) (lf 1135009369000935482) (lf 1812045835) (lf 1812045835)) (node (lf 1396146674501730326) (lf 972859989193064470) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15638241449) (lf 918821190502694940)) (node (node (lf 711652314142883974) (lf 119854821228630) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 98531217821735768226848774) (lf 891820483728162884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1024121) (lf 123152148201500)) (node (node (lf 52229017165847) (lf 6789122472035066576908) (lf 52229017165847) (lf 52229017165847)) (lf 12396644407632502259728) (lf 3473723) (lf 9297942734051098345516)) (node (node (lf 8560118009301034123428) (lf 747675609777618958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 51132995575837) (lf 3391859) (lf 9298167915131978907694)))) (node (node (node (node (lf 1597575) (lf 1135019264605519926) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 7969687075554907602964) (lf 103915460059277) (lf 103915460059277)) (lf 1843297) (lf 86870478536732)) (node (node (lf 1171471) (lf 927853681478058060) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 846761398649716762) (lf 33539064438813) (lf 33539064438813)) (lf 1941733) (lf 95664357097500)) (node (node (lf 14563942553) (lf 138546787582054) (lf 14563942553) (lf 14563942553)) (lf 15638143177) (lf 3260687) (lf 981871586225602590)) (node (node (lf 123705863954585) (lf 8117396131735627300876) (lf 123705863954585) (lf 123705863954585)) (lf 53332287348821) (lf 3490127) (lf 94566053756972))) (node (node (node (lf 122887) (lf 119853613269046) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 8117459186528457113620) (lf 97318524510375) (lf 97318524510375)) (lf 6510223393) (lf 86870478733342)) (node (node (lf 5435957261) (lf 9298167931624653324364) (lf 5435957261) (lf 5435957261)) (node (lf 4094107697) (lf 846764697184600096) (lf 4094107697) (lf 4094107697)) (lf 1933488) (lf 102261426962460)) (node (node (lf 981886983952621706) (lf 5682263784414951669772) (lf 981886983952621706) (lf 981886983952621706)) (lf 44535388872717) (lf 3490079) (lf 918821193455861790)) (node (node (lf 15369281699) (lf 972854491634925580) (lf 15369281699) (lf 15369281699)) (lf 104576584825608357357961290) (lf 3227993) (lf 7600896323561772761134))) (node (node (node (lf 1384583) (lf 9298077849736501100602) (lf 1384583) (lf 1384583)) (node (lf 3959873587) (lf 8117288050842128351254) (lf 3959873587) (lf 3959873587)) (lf 127558718357668) (lf 9060401236)) (node (node (lf 84672462880915) (lf 6845808724) (lf 84672462880915) (lf 84672462880915)) (node (lf 55531042086981) (lf 7969840213335401267248) (lf 55531042086981) (lf 55531042086981)) (lf 8120901689) (lf 8053751836)) (node (node (lf 51129505521677) (lf 675616915288408076) (lf 51129505521677) (lf 51129505521677)) (lf 52232104501263) (lf 3440943) (lf 9298140884738121613342)) (node (node (lf 3825606697) (lf 6936669404126758780942) (lf 3825606697) (lf 3825606697)) (lf 68725718605909) (lf 3457383) (lf 981880382318870574))) (node (node (node (lf 11476770955) (lf 102261427191866) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136297) (lf 6936696432321592819738) (lf 66524279136297) (lf 66524279136297)) (lf 893003) (lf 1008893184392282140)) (node (node (lf 1677910037) (lf 1135032458745249878) (lf 1677910037) (lf 1677910037)) (node (lf 113263053914246) (lf 972886377472131142) (lf 113263053914246) (lf 113263053914246)) (lf 3416479) (lf 8053899292)) (node (node (lf 52228882915343) (lf 8117288045344570212364) (lf 52228882915343) (lf 52228882915343)) (lf 6107619411) (lf 3473729) (lf 94566053494828)) (node (node (lf 3959808043) (lf 828740403070435342) (lf 3959808043) (lf 3959808043)) (lf 139103322218715) (lf 3539315) (lf 1135002771931463726))))) (node (node (node (node (node (lf 548869) (lf 1008908577555300406) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 8117459183229922230286) (lf 12550758563) (lf 12550758563)) (lf 1135030266232520908) (lf 3449251)) (node (node (lf 11476885643) (lf 981886981401952314) (lf 11476885643) (lf 11476885643)) (node (lf 11585104750433446281242) (lf 8117288053041151606810) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 614443) (lf 1008900880973791260)) (node (node (lf 3825410069) (lf 1008926171352268890) (lf 3825410069) (lf 3825410069)) (lf 7047028807) (lf 3211529) (lf 774706002963824670)) (node (node (lf 10805829787) (lf 6789194529629104635916) (lf 10805829787) (lf 10805829787)) (lf 102762974726248130400632852) (lf 3260741) (lf 8264979109117012951084))) (node (node (node (lf 1597587) (lf 113257751363638) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 7969714097152671875092) (lf 130304007577741) (lf 130304007577741)) (lf 6510338129) (lf 113258757996572)) (node (node (lf 81605370723237347941498886) (lf 112158239785036) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107741) (lf 8117540254620284813338) (lf 8389107741) (lf 8389107741)) (lf 15906676941) (lf 5637586972)) (node (node (lf 50031738724379) (lf 972878681226281016) (lf 50031738724379) (lf 50031738724379)) (lf 13893214411) (lf 3326229) (lf 7600896314765679738910)) (node (node (lf 123156108132496) (lf 846753702068322316) (lf 123156108132496) (lf 123156108132496)) (lf 103971162662587912732344344) (lf 3342673) (lf 1008900882584829996))) (node (node (node (lf 1237127) (lf 1135032458745249846) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 990873288190951444) (lf 11745452199) (lf 11745452199)) (lf 827491) (lf 86870478995486)) (node (node (lf 11879456911) (lf 981897974504915022) (lf 11879456911) (lf 11879456911)) (node (lf 466993) (lf 8117540257918819696672) (lf 466993) (lf 466993)) (lf 1007667) (lf 981896874993221660)) (node (node (lf 51129505521691) (lf 666609716033650700) (lf 51129505521691) (lf 51129505521691)) (lf 112713566560397) (lf 3326241) (lf 86867190644766)) (node (node (lf 30239724216359) (lf 8117234003248553295886) (lf 30239724216359) (lf 30239724216359)) (lf 121510733373595) (lf 3440987) (lf 8412553062806469427246))) (node (node (node (lf 1384593) (lf 927843785873408058) (lf 1384593) (lf 1384593)) (node (lf 12617973924) (lf 7305739397988488773654) (lf 12617973924) (lf 12617973924)) (lf 13208364209366475784230) (lf 123154362990688)) (node (node (lf 10182981044251920580612) (lf 1135026961187029076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 918844288368394372) (lf 891813887597920312) (lf 918844288368394372) (lf 918844288368394372)) (lf 1007675) (lf 8053768220)) (node (node (lf 51131384569869) (lf 6493947545257412608012) (lf 51131384569869) (lf 51131384569869)) (lf 13893189774) (lf 3424567) (lf 86869472493598)) (node (node (lf 15637749927) (lf 6936696425724523053070) (lf 15637749927) (lf 15637749927)) (lf 53332555767885) (lf 3359083) (lf 1008901980485763118)))) (node (node (node (node (lf 548875) (lf 1135009369000722486) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651620) (lf 990869989656068110) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332690034719) (lf 3375485)) (node (node (lf 42334217805837) (lf 9298167921729048674362) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107355) (lf 8117360110635189665818) (lf 12685107355) (lf 12685107355)) (lf 1663147) (lf 918829986595848220)) (node (node (lf 10805780631) (lf 1135026961187274842) (lf 10805780631) (lf 10805780631)) (lf 7047094345) (lf 3326217) (lf 9297933719155262193694)) (node (node (lf 10671579279) (lf 8117360102938608271372) (lf 10671579279) (lf 10671579279)) (lf 48934106488855) (lf 3227975) (lf 918828887621337132))) (node (node (node (lf 172037) (lf 123151745450038) (lf 172037) (lf 172037)) (node (lf 8707655931444491223180) (lf 8117360107336654782484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321753) (lf 6845333509)) (node (node (lf 7600842263877932630150) (lf 112158239801420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 139100906021037) (lf 6936768493214165762080) (lf 139100906021037) (lf 139100906021037)) (lf 15906480301) (lf 125351036895260)) (node (node (lf 85231410240267290920763402) (lf 118753900347480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13893198019) (lf 3277079) (lf 8264979101420431556638)) (node (node (lf 11476983971) (lf 7969885229540465754124) (lf 11476983971) (lf 11476983971)) (lf 15034163400) (lf 3490133) (lf 1135001672419835948))) (node (node (node (lf 598033) (lf 7600977394952135344186) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 8117261029244364079126) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 1134993976576671774)) (node (node (lf 1204243) (lf 1008919574282502222) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 6936768496512700645414) (lf 1597507) (lf 1597507)) (lf 13651140117477859147826) (lf 113255335444508)) (node (node (lf 33537051025421) (lf 5682272791614206427148) (lf 33537051025421) (lf 33537051025421)) (lf 130305886822541) (lf 3326247) (lf 1134993975838146590)) (node (node (lf 92370185240710) (lf 6789077437138304417806) (lf 92370185240710) (lf 92370185240710)) (lf 14698496154) (lf 3318163) (lf 918829987132964910))) (node (node (node (lf 1646761) (lf 1008908577555513402) (lf 1646761) (lf 1646761)) (node (lf 31339772698647) (lf 7969840199041750106134) (lf 31339772698647) (lf 31339772698647)) (lf 13282196222757367775272) (lf 783713199668314140)) (node (node (lf 84022336846697872777953286) (lf 138546787434580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687948871) (lf 891816086621175868) (lf 56630687948871) (lf 56630687948871)) (lf 16980476124) (lf 119853613269020)) (node (node (lf 18144022454287) (lf 8117261023746805940236) (lf 18144022454287) (lf 18144022454287)) (lf 101553310987325458780586000) (lf 3359035) (lf 8043564137036567134252)) (node (node (lf 12416589993) (lf 720654012013346830) (lf 12416589993) (lf 12416589993)) (lf 53332555702301) (lf 3285391) (lf 981880384332185646)))) (node (node (node (node (lf 1204357) (lf 981896874993221686) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 5903651739295679725588) (lf 97318390292621) (lf 97318390292621)) (lf 52232909938719) (lf 3506557)) (node (node (lf 774698310208405636) (lf 1135009369001082938) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094124077) (lf 828747000140202010) (lf 4094124077) (lf 4094124077)) (lf 8389501005) (lf 981880382318559260)) (node (node (lf 12416393365) (lf 1135030259722010720) (lf 12416393365) (lf 12416393365)) (lf 15638012103) (lf 3162383) (lf 918821190502891550)) (node (node (lf 6509830175) (lf 7305739392490930634764) (lf 6509830175) (lf 6509830175)) (lf 12617969311018801217558) (lf 3457357) (lf 1008900880974118956))) (node (node (node (lf 1220741) (lf 8053768246) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013457958) (lf 828743701605318676) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 6510288977) (lf 138547525812252)) (node (node (lf 3288473615) (lf 9298140910026889052236) (lf 3288473615) (lf 3288473615)) (node (lf 1532063) (lf 828750298675085344) (lf 1532063) (lf 1532063)) (lf 1933544) (lf 102260353220636)) (node (node (lf 837756402512576650) (lf 8117206980551277395980) (lf 837756402512576650) (lf 837756402512576650)) (lf 14698504331) (lf 3490077) (lf 918821191039942686)) (node (node (lf 10773348921001831055364) (lf 990868890010124300) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 123159866572952) (lf 3490135) (lf 1008901980485500974))) (node (node (node (lf 79791760605869320014184452) (lf 8265060181606887161914) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 7231844335302459260950) (lf 11879686313) (lf 11879686313)) (lf 128108474179749) (lf 102261426962437)) (node (node (lf 10134659219) (lf 119852807929940) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 7231970450385677025328) (lf 13624729795) (lf 13624729795)) (lf 7852564565) (lf 119852807913500)) (node (node (lf 33537319477269) (lf 6936651388628737638412) (lf 33537319477269) (lf 33537319477269)) (lf 52232238784583) (lf 3457325) (lf 1134993975838162974)) (node (node (lf 3825541159) (lf 8117243010447808053262) (lf 3825541159) (lf 3825541159)) (lf 68725987057755) (lf 3506533) (lf 927837188803641390))) (node (node (node (lf 1812062219) (lf 981886979388653626) (lf 1812062219) (lf 1812062219)) (node (lf 1396146124410372118) (lf 990874387702579222) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 128108407095464) (lf 86867055984668)) (node (node (lf 86871620378758) (lf 1135026961187029078) (lf 86871620378758) (lf 86871620378758)) (node (lf 927851487757353094) (lf 891820484667686980) (lf 927851487757353094) (lf 927851487757353094)) (lf 1024097) (lf 123153356161052)) (node (node (lf 52229017165839) (lf 6936696424625011425292) (lf 52229017165839) (lf 52229017165839)) (lf 12396644407632368042000) (lf 3506491) (lf 94563771793452)) (node (node (lf 1400875) (lf 6936768483318561112078) (lf 1400875) (lf 1400875)) (lf 68725718556701) (lf 3424627) (lf 9298185929530488422446)))) (node (node (node (node (lf 1204363) (lf 113255335444534) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 8117261028144852451348) (lf 103915728511141) (lf 103915728511141)) (lf 6510338141) (lf 94567060045852)) (node (node (lf 43432789811215) (lf 112155958083660) (lf 43432789811215) (lf 43432789811215)) (node (lf 68723570860077) (lf 8117459189826991996954) (lf 68723570860077) (lf 68723570860077)) (lf 2072813) (lf 95665565057052)) (node (node (lf 14564139161) (lf 828739303894351884) (lf 14564139161) (lf 14564139161)) (lf 1044953874296258756) (lf 3178773) (lf 1008893184392478750)) (node (node (lf 123705863954577) (lf 828739303558807564) (lf 123705863954577) (lf 123705863954577)) (lf 66526426882133) (lf 3178833) (lf 1135001672419557420))) (node (node (node (lf 188423) (lf 119854821228598) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 891794096388620308) (lf 11879702699) (lf 11879702699)) (lf 123709890961569) (lf 837756401169678366)) (node (node (lf 5436088337) (lf 112158239932492) (lf 5436088337) (lf 5436088337)) (node (lf 4094107681) (lf 891800693458386976) (lf 4094107681) (lf 4094107681)) (lf 1900720) (lf 102262634922012)) (node (node (lf 981886983751221386) (lf 5903624713299868942348) (lf 981886983751221386) (lf 981886983751221386)) (lf 51132727140365) (lf 3522847) (lf 9298077834343338311710)) (node (node (lf 11611218085) (lf 8560262104693537964044) (lf 11611218085) (lf 11611218085)) (lf 104576584825608357357961242) (lf 3277145) (lf 837765193840148526))) (node (node (node (lf 1646727) (lf 927843783457488954) (lf 1646727) (lf 1646727)) (node (lf 12685090965) (lf 720658410059857942) (lf 12685090965) (lf 12685090965)) (lf 129757741613220) (lf 9060679764)) (node (node (lf 1220629) (lf 8053768276) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 8117414165925346115632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500640313) (lf 138546787287068)) (node (node (lf 51131384602653) (lf 7969669056758351577100) (lf 51131384602653) (lf 51131384602653)) (lf 100949364644900102929465414) (lf 3457327) (lf 1008893186003435550)) (node (node (lf 7046897705) (lf 7231817309306648477710) (lf 7046897705) (lf 7046897705)) (lf 51133398294557) (lf 3506535) (lf 1008901980485746734))) (node (node (node (lf 13624254603) (lf 102262635151418) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289750265880) (lf 7231844337501482516506) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 892971) (lf 86869471903772)) (node (node (lf 2214797335) (lf 8053899350) (lf 2214797335) (lf 2214797335)) (node (lf 1646665) (lf 990900775981645894) (lf 1646665) (lf 1646665)) (lf 3514795) (lf 138546787434524)) (node (node (lf 52228882882575) (lf 720652912501719052) (lf 52228882882575) (lf 52228882882575)) (lf 51133264076821) (lf 3547567) (lf 1135001672419295276)) (node (node (lf 11745468587) (lf 846754801579950094) (lf 11745468587) (lf 11745468587)) (lf 139103053766861) (lf 3252619) (lf 927843783054671926))))) (node (node (node (node (node (lf 90119) (lf 1026922976333217846) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 891790797853736974) (lf 12550758539) (lf 12550758539)) (lf 138553297944780) (lf 3473785)) (node (node (lf 13624369291) (lf 9298140900131284402234) (lf 13624369291) (lf 13624369291)) (node (lf 11585104750433446215706) (lf 720660609083113498) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 109412288176133264657432618) (lf 1135001672419213340)) (node (node (lf 5972893717) (lf 9298167939321234718810) (lf 5972893717) (lf 5972893717)) (lf 5436416069) (lf 3227913) (lf 8043555122140730982430)) (node (node (lf 88521357582479) (lf 6936768482219049484300) (lf 88521357582479) (lf 88521357582479)) (lf 102762974726246480931749908) (lf 3342661) (lf 837764095536480300))) (node (node (node (lf 1597603) (lf 1135020364117164086) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 8117288049742616723476) (lf 130304812884133) (lf 130304812884133)) (lf 53332689952801) (lf 9060384796)) (node (node (lf 113811198713999) (lf 1135019264605585484) (lf 113811198713999) (lf 113811198713999)) (node (lf 68723570745373) (lf 972862188216320026) (lf 68723570745373) (lf 68723570745373)) (lf 15906676909) (lf 5771804700)) (node (node (lf 50031738740763) (lf 101161714303032) (lf 50031738740763) (lf 50031738740763)) (lf 13758980291) (lf 3162391) (lf 837756397747126302)) (node (node (lf 123156108083344) (lf 882782498147827724) (lf 123156108083344) (lf 123156108083344)) (lf 103972048106303450790821912) (lf 3375445) (lf 9298167914032467279916))) (node (node (node (lf 1368199) (lf 8053899318) (lf 1368199) (lf 1368199)) (node (lf 11745452175) (lf 5903651740395191353366) (lf 11745452175) (lf 11745452175)) (lf 843875) (lf 981871589245796382)) (node (node (lf 10805715085) (lf 113257751429198) (lf 10805715085) (lf 10805715085)) (node (lf 466977) (lf 972865486751203360) (lf 466977) (lf 466977)) (lf 811091) (lf 1008918473160097820)) (node (node (lf 15944730714125) (lf 7969660049559096819724) (lf 15944730714125) (lf 15944730714125)) (lf 121509793849485) (lf 3195173) (lf 981871586225848350)) (node (node (lf 56628540203047) (lf 666610816484802574) (lf 56628540203047) (lf 56628540203047)) (lf 14765744330) (lf 3473755) (lf 837765195048108078))) (node (node (node (lf 1646737) (lf 9298086856935755857978) (lf 1646737) (lf 1646737)) (node (lf 12617973908) (lf 7969822184643240591382) (lf 12617973908) (lf 12617973908)) (lf 1908841) (lf 1135030260460388448)) (node (node (lf 83572884127876) (lf 123152148201556) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412634141899923931268) (lf 8117540271112959230008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2072701) (lf 138546787303452)) (node (node (lf 85837127663781805736280076) (lf 6789095450437302304780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13893157006) (lf 3473719) (lf 1134993975838294046)) (node (node (lf 11879653541) (lf 7231844330904412749838) (lf 11879653541) (lf 11879653541)) (lf 68725987057749) (lf 3391851) (lf 95665565384750)))) (node (node (node (node (lf 548899) (lf 927853678659469366) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651596) (lf 5682272796012252938260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332690001999) (lf 3391869)) (node (node (lf 80999653353768227677749252) (lf 1026922976467779642) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758555) (lf 792718203121172506) (lf 12550758555) (lf 12550758555)) (lf 15839346858) (lf 927837185984806940)) (node (node (lf 12416393367) (lf 1026943868396666976) (lf 12416393367) (lf 12416393367)) (lf 7047159881) (lf 3195149) (lf 783713204634501150)) (node (node (lf 10671546511) (lf 792710506539778060) (lf 10671546511) (lf 10671546511)) (lf 52232641372183) (lf 3260743) (lf 8265060173910305767468))) (node (node (node (lf 303109) (lf 138546787287094) (lf 303109) (lf 303109)) (node (lf 8707709976289488486540) (lf 792714904586289172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321745) (lf 6845333511)) (node (node (lf 7600842271574581174406) (lf 1135019264605601868) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16980091053) (lf 7969786161343779700768) (lf 16980091053) (lf 16980091053)) (lf 7449927759) (lf 8053506076)) (node (node (lf 85232590831888008332066826) (lf 5534662810227242549260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14698537163) (lf 3293463) (lf 837756398955085854)) (node (node (lf 93469629776035) (lf 8117459182130410602508) (lf 93469629776035) (lf 93469629776035)) (lf 123159866572952) (lf 3408215) (lf 927837185984872494))) (node (node (node (lf 335897) (lf 918836584202731578) (lf 335897) (lf 335897)) (node (lf 3288719405) (lf 693636812295585814) (lf 3288719405) (lf 3288719405)) (lf 57731139018789) (lf 1135002772669693998)) (node (node (lf 1543675923) (lf 113257751560270) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 7305757421183091310630) (lf 4765294659) (lf 4765294659)) (lf 8121131093) (lf 113257751363612)) (node (node (lf 51129237069837) (lf 5903633720499123699724) (lf 51129237069837) (lf 51129237069837)) (lf 130306960629901) (lf 3375405) (lf 981871586225864734)) (node (node (lf 95668787273862) (lf 6936651389728249266190) (lf 95668787273862) (lf 95668787273862)) (lf 1810525) (lf 3514795) (lf 8043699246124900122670))) (node (node (node (lf 7379454317793767374980) (lf 102261427175482) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1396146674501828646) (lf 846759199626461206) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 13282196222757233557544) (lf 86865042718748)) (node (node (lf 84023517438318590189256710) (lf 1008926169741606998) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98530627489893313900199942) (lf 8117540273311982485564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980476092) (lf 119854821228572)) (node (node (lf 52229017165851) (lf 693631314737446924) (lf 52229017165851) (lf 52229017165851)) (lf 12396576851988690042896) (lf 3391803) (lf 8264925065921484406828)) (node (node (lf 15637815465) (lf 7305658328797149446158) (lf 15637815465) (lf 15637815465)) (lf 68725987057693) (lf 3482023) (lf 9298140893534214635566)))) (node (node (node (node (lf 1138823) (lf 1008918473160097846) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 6789095454835348815892) (lf 103915460059301) (lf 103915460059301)) (lf 52232909873183) (lf 3539325)) (node (node (lf 918813498284261508) (lf 1135009369001230394) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094124061) (lf 7969840201240773361690) (lf 4094124061) (lf 4094124061)) (lf 8389500973) (lf 1008901980485435420)) (node (node (lf 14563877013) (lf 1135030259722158176) (lf 14563877013) (lf 14563877013)) (lf 14564270277) (lf 3211535) (lf 927828389891850270)) (node (node (lf 6509830173) (lf 828739302619283468) (lf 6509830173) (lf 6509830173)) (lf 12617996332616565440534) (lf 3408207) (lf 981879282807259180))) (node (node (node (lf 1351813) (lf 138546787303478) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013457934) (lf 7969840197942238478356) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 53332287299617) (lf 774706006386376734)) (node (node (lf 5435957263) (lf 1008918473562914892) (lf 5435957263) (lf 5435957263)) (node (lf 1433759) (lf 7969840204539308245024) (lf 1433759) (lf 1433759)) (lf 15839592624) (lf 1008908577555300380)) (node (node (lf 981871590588432522) (lf 639588119208902668) (lf 981871590588432522) (lf 981871590588432522)) (lf 8043708269824413548682) (lf 3522845) (lf 8043699237328807100446)) (node (node (lf 11611185315) (lf 76972122832908) (lf 11611185315) (lf 11611185315)) (lf 123159866572952) (lf 3178841) (lf 95665565122606))) (node (node (node (lf 1187975) (lf 918836585410691130) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 720658409120333846) (lf 11879686289) (lf 11879686289)) (lf 129757943210180) (lf 102261426962439)) (node (node (lf 10403094675) (lf 123151745466452) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 7305757426680649449520) (lf 1613893) (lf 1613893)) (lf 8121032793) (lf 123151745450012)) (node (node (lf 51129505521685) (lf 7231799293808627335180) (lf 51129505521685) (lf 51129505521685)) (lf 44535523106831) (lf 3359023) (lf 8412697169198452523038)) (node (node (lf 7046766631) (lf 675618015739559950) (lf 7046766631) (lf 7046766631)) (lf 53332555816989) (lf 3408231) (lf 9298086850338686091310))) (node (node (node (lf 9597722763) (lf 1008908577555529786) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 6493974574551758274586) (lf 1515577) (lf 1515577)) (lf 893027) (lf 86867190202396)) (node (node (lf 86871553228934) (lf 123153356161110) (lf 86871553228934) (lf 86871553228934)) (node (lf 109964519030918) (lf 107758448410692) (lf 109964519030918) (lf 109964519030918)) (lf 991329) (lf 1135030259721961500)) (node (node (lf 17044242358287) (lf 720652911562194956) (lf 17044242358287) (lf 17044242358287)) (lf 5839167571) (lf 3522875) (lf 981879282806997036)) (node (node (lf 3154485291) (lf 792711606051405838) (lf 3154485291) (lf 3154485291)) (lf 68725718491165) (lf 3473779) (lf 95665565515822)))) (node (node (node (node (lf 1335435) (lf 113255469662262) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 693635712783958036) (lf 130304007577765) (lf 130304007577765)) (lf 53332690018385) (lf 9060139036)) (node (node (lf 43433863667727) (lf 981896874993287244) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723570860061) (lf 891797394923503642) (lf 68723570860061) (lf 68723570860061)) (lf 1941709) (lf 1135002771930857500)) (node (node (lf 1269787) (lf 972854491970469900) (lf 1269787) (lf 1269787)) (lf 5302231115) (lf 3195157) (lf 86869472100382)) (node (node (lf 88521290481808) (lf 846753701128798220) (lf 88521290481808) (lf 88521290481808)) (lf 53332287348809) (lf 3211601) (lf 8265123224305089069100))) (node (node (node (lf 319495) (lf 1135026961187029046) (lf 319495) (lf 319495)) (node (lf 97318524510351) (lf 990873288056635412) (lf 97318524510351) (lf 97318524510351)) (lf 15101296856) (lf 918821194462494750)) (node (node (lf 5436219409) (lf 1135019264605732940) (lf 5436219409) (lf 5436219409)) (node (lf 499769) (lf 972865486348484640) (lf 499769) (lf 499769)) (lf 958563) (lf 1135009369000722460)) (node (node (lf 18143888236565) (lf 6493920523659648335884) (lf 18143888236565) (lf 18143888236565)) (lf 100344827939109294114947084) (lf 3211553) (lf 927828390294700062)) (node (node (lf 15369347237) (lf 990868890144440332) (lf 15369347237) (lf 15369347237)) (lf 104576584825608357357895706) (lf 3342681) (lf 837765193974366254))) (node (node (node (lf 1253509) (lf 927843783591706682) (lf 1253509) (lf 1253509)) (node (lf 12416491669) (lf 6936768487716607623190) (lf 12416491669) (lf 12416491669)) (lf 57731273252903) (lf 9060679766)) (node (node (lf 46731190542357) (lf 1008926169741606996) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 846773493277622320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13872496542763149099064) (lf 119852807929884)) (node (node (lf 33537050976269) (lf 8117243009348296425484) (lf 33537050976269) (lf 33537050976269)) (lf 100949364644899552838074382) (lf 3506479) (lf 9298167906335885885470)) (node (node (lf 11342766245) (lf 8117261024846317568014) (lf 11342766245) (lf 11342766245)) (lf 68725718605901) (lf 3539303) (lf 95665565368366))) (node (node (node (lf 10403045515) (lf 1135009369000951866) (lf 10403045515) (lf 10403045515)) (node (lf 12416516248) (lf 7305631313796454940698) (lf 12416516248) (lf 12416516248)) (lf 909387) (lf 1134993975837704220)) (node (node (lf 3825410071) (lf 138546787434582) (lf 3825410071) (lf 3825410071)) (node (lf 4899528773) (lf 990910671452045392) (lf 4899528773) (lf 4899528773)) (lf 3547567) (lf 138546787581980)) (node (node (lf 10551960966121102983190) (lf 747674509326467084) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 48933972254741) (lf 3178821) (lf 7600896322462261133356)) (node (node (lf 11611234467) (lf 7305793436785970806798) (lf 11611234467) (lf 11611234467)) (lf 139103322218701) (lf 3375481) (lf 102260219002934))))) (node (node (node (node (node (lf 548871) (lf 102261426962486) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 990869989521752078) (lf 1417261) (lf 1417261)) (lf 138553499295948) (lf 3187075)) (node (node (lf 1155085) (lf 1008908577958264890) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 8117306067439661121562) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1941707) (lf 95661135872028)) (node (node (lf 5973155865) (lf 119854821326938) (lf 5973155865) (lf 5973155865)) (lf 5973286981) (lf 3260681) (lf 8264916051025648255006)) (node (node (lf 10805829783) (lf 792710505600253964) (lf 10805829783) (lf 10805829783)) (lf 52232775721031) (lf 3162439) (lf 837764096744439852))) (node (node (node (lf 7158066364012550996100) (lf 5772050486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 720657310548230164) (lf 130304812884109) (lf 130304812884109)) (lf 6510338081) (lf 9060401180)) (node (node (lf 6420178585566483398790) (lf 981896874993303628) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685107373) (lf 990876586725834778) (lf 12685107373) (lf 12685107373)) (lf 16980484301) (lf 119852807667740)) (node (node (lf 50031738707987) (lf 972880880249536572) (lf 50031738707987) (lf 50031738707987)) (lf 14698520779) (lf 3211543) (lf 837756397881344030)) (node (node (lf 2617548835) (lf 882782499087351820) (lf 2617548835) (lf 2617548835)) (lf 103972048137830297584074776) (lf 3424597) (lf 94566053888044))) (node (node (node (lf 1630343) (lf 138546787434550) (lf 1630343) (lf 1630343)) (node (lf 11745419407) (lf 6936669408524805292054) (lf 11745419407) (lf 11745419407)) (lf 811075) (lf 86870479126558)) (node (node (lf 11879456909) (lf 1135020364117229646) (lf 11879456909) (lf 11879456909)) (node (lf 401441) (lf 990879885260718112) (lf 401441) (lf 401441)) (lf 811059) (lf 112157031759900)) (node (node (lf 33537051025429) (lf 8117234002149041668108) (lf 33537051025429) (lf 33537051025429)) (lf 130306960629957) (lf 3260709) (lf 1008893184392724510)) (node (node (lf 88859811084653856798556166) (lf 5682272792713718054926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14765744282) (lf 3490139) (lf 837765196256067630))) (node (node (node (lf 1384601) (lf 102260353433658) (lf 1384601) (lf 1384601)) (node (lf 12349374612) (lf 828744801116946454) (lf 12349374612) (lf 12349374612)) (lf 66527500755045) (lf 138547525812326)) (node (node (lf 1237015) (lf 123153356161108) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 972878680890736696) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 114852565098911132447113276) (lf 1008926169741606940)) (node (node (lf 1302559) (lf 6936669403027247153164) (lf 1302559) (lf 1302559)) (lf 53331750412365) (lf 3522871) (lf 1134993975838441502)) (node (node (lf 12416524453) (lf 7969714093854136991758) (lf 12416524453) (lf 12416524453)) (lf 53332555767837) (lf 3457387) (lf 1135002771931185198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155823800374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 8117243013746342936596) (lf 97318390292645) (lf 97318390292645)) (lf 53332690001951) (lf 3416479)) (node (node (lf 81000833945388945089052676) (lf 9298185936127558189114) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103366643761306) (lf 6936804518712649908250) (lf 103366643761306) (lf 103366643761306)) (lf 8389501029) (lf 95663149137948)) (node (node (lf 14563877015) (lf 9298185957018279116896) (lf 14563877015) (lf 14563877015)) (lf 13490512069) (lf 3244301) (lf 9297942726354516951070)) (node (node (lf 720663361889681550) (lf 6936804511016068513804) (lf 720663361889681550) (lf 720663361889681550)) (lf 12617996333166656897094) (lf 3342663) (lf 94563772039212))) (node (node (node (lf 565253) (lf 119852807929910) (lf 565253) (lf 565253)) (node (lf 8707709974640019669132) (lf 6936804515414115024916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332555735073) (lf 9060532252)) (node (node (lf 7600842271574514024582) (lf 8265123241897275113548) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138551150198956) (lf 6936804522011184791584) (lf 138551150198956) (lf 138551150198956)) (lf 7449927727) (lf 138546787041308)) (node (node (lf 120409073901723) (lf 6789041407241773760524) (lf 120409073901723) (lf 120409073901723)) (lf 13893197963) (lf 3326231) (lf 837756400163045406)) (node (node (lf 1351717) (lf 891789698342109196) (lf 1351717) (lf 1351717)) (lf 15034163352) (lf 3424599) (lf 95663149203502))) (node (node (node (lf 598041) (lf 918836584336949306) (lf 598041) (lf 598041)) (node (lf 11879702701) (lf 6789122477532624715798) (lf 11879702701) (lf 11879702701)) (lf 107598678076773038304280644) (lf 138547525812278)) (node (node (lf 1812111379) (lf 1135020364117360718) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 891803991993270310) (lf 13356277955) (lf 13356277955)) (lf 8389566565) (lf 1135020364117164060)) (node (node (lf 51131384569883) (lf 6493929530858903093260) (lf 51131384569883) (lf 51131384569883)) (lf 1062962225558880396) (lf 3391789) (lf 1008893184392740894)) (node (node (lf 1384489) (lf 7231799294908138962958) (lf 1384489) (lf 1384489)) (lf 53332555817045) (lf 3391845) (lf 918829989548884014))) (node (node (node (lf 1006739467) (lf 102262635135034) (lf 1006739467) (lf 1006739467)) (node (lf 1396146674501828630) (lf 891795195900248086) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 15638241481) (lf 837756396002066460)) (node (node (lf 84023517546404981246148614) (lf 119853613269078) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217785703672605851654) (lf 972880879913992252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104060407996) (lf 1135026961187029020)) (node (node (lf 18144022421519) (lf 6493974566855176880140) (lf 18144022421519) (lf 18144022421519)) (lf 12396644407632502292496) (lf 3440955) (lf 783720901215895596)) (node (node (lf 15637881001) (lf 747675608838094862) (lf 15637881001) (lf 15637881001)) (lf 68725718556749) (lf 3359091) (lf 1008901982096457774)))) (node (node (node (node (lf 1204359) (lf 112158239719478) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 6936669407425293664276) (lf 95119232770189) (lf 95119232770189)) (lf 52232641437727) (lf 3383707)) (node (node (lf 918828891648401540) (lf 927853679062138956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107771) (lf 8117414153830718210074) (lf 8389107771) (lf 8389107771)) (lf 7315497005) (lf 1026916379263352860)) (node (node (lf 12416458905) (lf 1135032458745266276) (lf 12416458905) (lf 12416458905)) (lf 15638012101) (lf 3244303) (lf 86867190399006)) (node (node (lf 87046200935750735069642768) (lf 7969822179145682452492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1777753) (lf 3457359) (lf 1008900880974135340))) (node (node (node (lf 1613957) (lf 1008926169741606966) (lf 1613957) (lf 1613957)) (node (lf 11142328842320922066958) (lf 8117414150532183326740) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 6510288929) (lf 783713205641134110)) (node (node (lf 2214731789) (lf 1008918474770874444) (lf 2214731789) (lf 2214731789)) (node (lf 12483674270) (lf 8117414157129253093408) (lf 12483674270) (lf 12483674270)) (lf 15839592624) (lf 1026922976333217820)) (node (node (lf 981886983952621714) (lf 5534689831825006821388) (lf 981886983952621714) (lf 981886983952621714)) (lf 1679437) (lf 3408159) (lf 8265060166213724373022)) (node (node (lf 125905692565667) (lf 8117540246923703418892) (lf 125905692565667) (lf 125905692565667)) (lf 52233044189211) (lf 3211609) (lf 1135002771930923054))) (node (node (node (lf 1253511) (lf 918836586618650682) (lf 1253511) (lf 1253511)) (node (lf 797232803100295312) (lf 7969714098252183502870) (lf 797232803100295312) (lf 797232803100295312)) (lf 129757943210148) (lf 1135020364855738446)) (node (node (lf 10403111059) (lf 125351037157460) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 846773492338098224) (lf 46734412161093) (lf 46734412161093)) (lf 8121032761) (lf 6845792284)) (node (node (lf 33537319477261) (lf 7305586270103599759372) (lf 33537319477261) (lf 33537319477261)) (lf 52232238784527) (lf 3408175) (lf 981871588239163422)) (node (node (lf 7046766629) (lf 5903651735997144842254) (lf 7046766629) (lf 7046766629)) (lf 51133398294605) (lf 3424615) (lf 95663283666990))) (node (node (node (lf 10403029131) (lf 1026922976333447226) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 6789122479731647971354) (lf 8120639543) (lf 8120639543)) (lf 1007725) (lf 981871586225405980)) (node (node (lf 1253401) (lf 1135030259721961558) (lf 1253401) (lf 1253401)) (node (lf 113263121064070) (lf 990900775847329862) (lf 113263121064070) (lf 113263121064070)) (lf 3195139) (lf 1135032458745249820)) (node (node (lf 52228882915351) (lf 7969714092754625363980) (lf 52228882915351) (lf 52228882915351)) (lf 6107603027) (lf 3350935) (lf 1008900880973873196)) (node (node (lf 3959791659) (lf 6936804512115580141582) (lf 3959791659) (lf 3959791659)) (lf 123709890977997) (lf 3506547) (lf 1135002771931316270)))) (node (node (node (node (lf 1597579) (lf 981897974504865846) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 6789122476433113088020) (lf 103915728511117) (lf 103915728511117)) (lf 6510338137) (lf 102263641554972)) (node (node (lf 81604190059559036492267526) (lf 1008918473160163404) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4094009373) (lf 990876586591518746) (lf 4094009373) (lf 4094009373)) (lf 1941677) (lf 112155286749212)) (node (node (lf 32437673631771) (lf 720660609418657818) (lf 32437673631771) (lf 32437673631771)) (lf 6107537483) (lf 3227925) (lf 1134993975837900830)) (node (node (lf 1008894837821472912) (lf 7969840193544191967244) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 66526963769431) (lf 3244369) (lf 981879283612598316))) (node (node (node (lf 581639) (lf 123153356161078) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 81370169344020) (lf 11879702695) (lf 11879702695)) (lf 15101296800) (lf 927828393717252126)) (node (node (lf 9731956877) (lf 1135019264605880396) (lf 9731956877) (lf 9731956877)) (node (lf 499761) (lf 990879885126402080) (lf 499761) (lf 499761)) (lf 958547) (lf 112155823800348)) (node (node (lf 18143888236557) (lf 6789068428839538032652) (lf 18143888236557) (lf 18143888236557)) (lf 100344827939107644646129676) (lf 3244321) (lf 927828392710619166)) (node (node (lf 8412490009117514285188) (lf 5534689832924518449166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 104576584816600607743361050) (lf 3359067) (lf 8043618181331607306286))) (node (node (node (lf 1384581) (lf 8043708259921224646714) (lf 1384581) (lf 1384581)) (node (lf 12684927125) (lf 792716004097916950) (lf 12684927125) (lf 12684927125)) (lf 13208364209916567371846) (lf 138547525812310)) (node (node (lf 10182728842672787832836) (lf 119853613269076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97926681115943860034904068) (lf 8560136023695180660784) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1024123) (lf 123151745466396)) (node (node (lf 51129237020685) (lf 675616916227932172) (lf 51129237020685) (lf 51129237020685)) (lf 113813078204559) (lf 3522863) (lf 1026907584512950302)) (node (node (lf 11879653543) (lf 693632414249074702) (lf 11879653543) (lf 11879653543)) (lf 51133398229021) (lf 3211625) (lf 1135002771931168814))) (node (node (node (lf 11476787339) (lf 8265123232001670463546) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 720660608143589402) (lf 1531963) (lf 1531963)) (lf 811083) (lf 783720896249823260)) (node (node (lf 5972893719) (lf 138546787582038) (lf 5972893719) (lf 5972893719)) (node (lf 5436416071) (lf 118753564754000) (lf 5436416071) (lf 5436416071)) (lf 3383707) (lf 774706000950558750)) (node (node (lf 10551960966121102950414) (lf 7969741114352389636108) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 51132995510293) (lf 3195205) (lf 837764094462738476)) (node (node (lf 12550774955) (lf 882783597659455502) (lf 12550774955) (lf 12550774955)) (lf 123160135155916) (lf 3408249) (lf 102260353220662))))))
set_option maxRecDepth 524288 in
private def p17069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7c1dc4b1187ee0f12529c4df03f20a745a148b386ee185e19083b88c1f0e042c285c28c130b642274603891e139a300c0c3015917ee16782f48abf0c7c2af4139807e04e22fcc4e316ad17de26f8b188beb01045c7447780622c9a23ac47708e917be2718b1086b712b41ad45ed82aa294a2f5c15316d9179e01d88b28b9f138c5ac45cd89c22d422afc4e10abd0a162718284889f110c22740df8056037a0d9c02d036506c601681b085bb00bc16e42db805e0b6a048c02901210236014808c811f00a404740ef807603ba076c03b01d903ae01d80ea81c700ac071409f8072027a051c0390145028601c80a0838f00f40e342df805e0b7a070c02b01c10bbe01f82ee85db00fc17642f1807e0bc2230c44508c1153e307854e8b23183c2c845a18c1e173a284c6170a11160e2f585828a8f17ac2a345118bd6144228cc5eb0a3116362f585a08b1717ac2c645818bf61602294c5fb0a51147e2fd851e8af717ec2c545678af6159a29dc57b0a7514d62bd85348b6717342d945ab8b9a16aa29cc5cd0a7114ce2e685328bc317b42f345a78c0618022c2c6030b4d15de2bb85848b7b15dc2de458f8aee163a2e5c5cb0bc115262e58548801f1824007457f8c1215fa265c5f9099517a62fb84ca8a1717d426545098bde132a242c5e90909014e28580528a07142402945018a06014a27bc50100a5003e27b800e97270b6424884d3067e021c11781af08a10a062718280850f138c143428389c60a0a273c4df09cd0ef627083bc878313841e043b989c20ee21ddc4e107750efe27083be88a3110c2284b8580822e125c8c49d0971024e0638092875f010c1d7402583c600920e4c0450391072e02281ca85eb011c17a42f9808e0be2179c04705e50bde02382f6881b011c20641cd808a07320dfc035037d0256018809481cb00cc07240ab808202aa057c041015d03d602180f481e7010c07940ad808202b2053c041014d02a602080a8812f00c404b40f1808603c2172c03705c90b8e01b82e285cf00dc173413985fe04e25c7c0a700fe2e36040848c9717014c06f851d0a052e265658ad104d629725c3cb87155e0b0c5554b87858a0b1c56843358046006c19a4b85810202a25c1c041008a092248bc443088a245a5c0c1890881294e09e815112d528fe1918362947728fc4e28355147527964f28a5302ea29ea5bfc015002e04d25becb7d0322064c37a4b7d8eba065433e4b79888a12bc5bc4b7b88ca12d25bcc1c508c1158e074856f0c06158c1374b7788ca2dd612584b48aa717b42a94b0786422c1a5b9c1f916712dc6108848c8b2f17b42cb4b6f96da25cc0a28a7896db04f40a8896696cf07dc1498b38962f156c2b845d1962e132a2aac6170aa9168e5b380528a8717b42e845058bf6141402943718b46065c2bb854282730dc409c80528c0f16d4292c6070a492dae2ec85c48be3183c2f884ca8a7f065c29f852896d316dc28ec6090a392d9e286850296cb0f4c5b248af91ba0fbc4574b6587ba0f6444f48b3819a03b21f1c3e3116622e41eb88e891670f3c1e888a487c7241445983e311c52d8e30185628be7180c2f984ca8b7317ec2dc45138c0e144a29fc5fb0a7d1436304850c96c30464064806c96bf0b541c04b5d8b4a0e0a5adcb0b0ac1141e02985070b7504e628285fb0b3d04de09c801b026d2d660fb829b05092d5e14283c10aeb15d42bd85c88b5f180c2d745998b9a16625aac57b0ae92d4e2b285d98bda1762305cb150c152ce62718b3896a30de420483b8967b111459e4b4f81d209ca22fc2eb08bd0fae24d84ec867b0fac24b808b06792d3604582d9067d2d2e18b806c87930f2414745318c0e14c25a4c50700a50f2624583c88ad3172c2b4439186f20e42306c49d0965179e2f3848482ff0644074809d02fd13e627c860c8b7f185c2df4b47813a27aa1d7c0d701e90eae1d58069075d2d160f68256865f0cbc195802688c7111423145e386462d0227fc4ff0bc612122f2c4850466179430785569687139c242860b0c2e178a2e3c1df047e095a27dc4fb0b8d170630785c0826302140988331004d0ca61948325004d164e2f68592968312ac597455f86ee0f5c1dc44fd89fa157a2ebc2b904d915662ac86030bad2cfe0fc8232967b0bac2314b3b8bb217b42d84b3984b20a0259bc1f904b20a1a59ac5bf0c2e182a2adc5ed0ab5141e2f58506843f03240d240938062087c0494b338a3a182429e4b318066044c036402586260092597c1ff091900960228024965b0c9c24640258396009417a4b2b822e0672594c047062601b2593cb23012a12ac1144b25851604ca591c0310125130e26384c3090a11842f2860f0ba915163048544964308fc58fc04503be0732000c00b000a000402982ed0a02161e30385868adb15b43078536963b137c2b583bd050616fc26084ff0c16139a2b5c4df0ad615cc27f84fb0c16171c1dd83bd097e11e42734b1b894213b258cc47509ce182c27f856b0bde0a0424084ca88eb11d423d84cb05022c5e2f986030add2c5630b856a867b0d9c18e833c962714a42fd8516962304941434b0f81d205f2586c32d07892c2e307856c9613144c303859a960f13841bb83d907712c1627081250509068e14f808b02c906860d080610345103616982f886b7103418e82eb06b52c0e0fc81f70edd) (ReplayFast.packedGroup 6 0x15f607c803b009a006c18b8ad715a630542be898496270d4c56e404d809a31cc5684453962603aa0eac1190061074624f84b8839f085c2bb809480a3114c239404d839e00846478ad903a228a45da8aab04d207545f88a5d00a20134065802317fe2b4c1be8c170a36148c29285bd192a2dd40c983a2992b2fc4649cc7b14b907460e7802103a2319a648c1c91595323e0e78c8d823609f2645c14518c1322618b82e6990f2ffc5694c8586260bd2641c145130a0314640c349012931fe08d8c7d86320ec263dc38915b931e616d898518ef0cdc63ac0c5012931ce0e7802103a6319a638c38715b931be09e8aaa83ab2b7c0ea8c6698db02a44f94bf181a6073c5f8826498d70cdc19c8c69812a2612633c1cb159531961be82e315a50b3e167830f05c5318e05c8339011d3186038808e98bf0bfc176453f81f605a429f80ec98bb0c540364c5b80c609f45c34c5980ea02fc04a43b7876e05e40a6867683a3074c0e88ad104ba2b2262bc0d51875302601f8c0898ab004c00b806c8023004400a806c98a70bfc1a9836a98a30d241714b9d807e0b345ce4c4f83de11ca03dc17116e901e603c807b09192ffe18b8bfe989b0d540504c4b82ea0da2618c02b186131260158105061230c2623c18518313116166845d05dd2d960c585da84ab127c12a48af817e2c8a018c031018a01b21f1cb6507c50fa624c84b287c70f8c45783e507d222725b2cb6507c5310e1af848c847b08f42464c41819e05241bf854a8afb0bec032857d181e0cdc04a4c3f871603b261ec0cf01bd30ee08a80e4987307440d381b2986f07bc0f38456986b162c5a4800305d92cce0cb8b3301c1027e039809e8bd717ac49c8141128130ce15684ec845308a411780c7012916862d085d498632d2429080e0811b02dc038808c985f04541da41098212034c0724bf597ea09f2616c01500aa02520c3c10b030e0672615c5330ae5307e07f838917d703b430383a29747006c04a4b7581f603b25a1c483077d1a6e24882d91685095612a84b88b97172c281469984a607bc25a42838b922d5414145078a0e0e8a34bcba306d51a46087868f86220ec2346c2cf05cd1a2619683628d0f031c1a7467f8182176a1e4c12f0791174e34d84f109ea174a22fc44508bd03ce08680f28cd70cb41b045fd83ca095a2e9c6950d3a0e3e24d838f08ca129c34584eb07f21a4c34784ed05220f3434d85af0d120ab433f81f70ba61a5c23386988ba70ddc60f845508ae0b540d785d30b5230aa2e9c4970aa62dd410545af8936113e15484ec871f1a44253868b093613ac1fc8693063e0f3434783770d3613b422786970ba60ee42e185af183e0e6c307838f05aa0ba422d845503d21a64175868d09720d9410d8bea8ba70ddc2708c1f0d321a44343844508260e6c33582b30d1209dc12c85fd09b9113e1bb8c1f09220b6422785d30b5630ae1c0839b0d2130a626a838089ff13fc2a64c278bc2142a612c19b0881308e2a185c49843126c2754c1f8d1e133434d4c1d855a2c6a0d4c1a90391306e1348263022603925e2c4a5178914560a681750a29306603a80bf164602545fe80a706462f7260bc37d019a038a2bbc34d068a12321b8c0bb06e20daa101c203051d152e17e82cd01c215dc16d41c788ba071c178858f0a95305601480b909ed304e24c84729823163c2974c0f86fa0b3416d4c0d80ce0eca605c11703492f762558bdc8aef15dc2914c0986061412603c105019a0e2c0774c058bb2142a601c0cd01c1300606a80e497ff114c173451580de0284047850d0a292f8e5f1808e97cb037c5f280ec8013037c29085110a8e023c00481b2814701bc0514bfd80ea02fc0544bfb865a0f2a5fcc1e7037d2d2e01b8b4a97ef1e0c150888a8bfb14242fe436f84b217da1b4c0730141012e1b4804b06dd2fd6089826897e7030c12085f488db140c2e5846c97e3043413e4bef97de1eac14b878697df0a8414988948bf70c3c2fd41b1834e06c25f6c24117d7030c12b4be9821603ca5f3c0df17cb14742934bcd855213b4244828e96b313445e642a5854a13445ac4bd989222f625f1c5110a410cfe18f833e855712a415584ec97c307e42fc4bdf895213b25eec1fb09192f6e1bb83ba97b30b642284bd7837a09a25eac32f09192f4e2b384ca97a313f42424bcf88ca2de25e6c49309cd2f2e1cd8380979303a41758394978f04240784bc5837a115a5e1c1c504652f060e28b7916a72d4c1364235813a12c411a4bbf81d20e425dec259050515ae2b582829777043c0794bb98a7617220f0c1e103992ede146848c976b045c13e4bb3823e0a0a5d8c28b026d29c6538816f14110896112848c975f06f4252845a975b0a4c5d5c1f7050901fe03f80ae975301e45914b11864e2c425d3c3df07792e962998164974715ec2cf4ba18a86113a5cfc2cf05e5129e1fe84a6973b0b6c2bb805294a70b6430745db80fa029a2d9c31d14a5166619083790baa176c2e085990b660f041ae817507292e6e1c78b998b5e170a5cbc12115012e56233860989221822307c3d70c1e157a5c7c1bd04c52db62e0855e966b2cd42734b59892a139a5abc52509ed129e25384ea96a301f405445cd86460d821e8c3d1063e173258cc3d116312d0e22783810b56174a1b3c4a707f613aa1adc36706b52c9e1bc83dd1633)) (q (ReplayFast.packedGroup 6 0x15040cb400180022b5a0e7c35915b902de5f380ea800300fc026800915be0c0c0248a290056000455580bb1692148401180b700d201840e78ad303aa05440aa898518a22b6a0eac0491452032c06f41cf945200ac01f800915be0c0c0268049017614042bf801b039d02de514802b007e002456f8303009a01240008aab017614042bf801b016e315418a8ad3039f0b3463582dd007e01340048adf06060124514802b01762d2429080cb00360084225844d159206fc06f815102aa2614080c1cf15b502de01f804d00122b7c1818049145200ac0008aab01762d2429084f70a4a032c03280b714ba037c0c88c8f0bcd02de0248a29019631bc06f400195ba040456a80b714ba00ec0048adf15ae0c2c08c8049145200ac026838d06a6000418a8ad3059a0bb42c3858f09ee305429780b5023726142f389f302ce3062000c353071a00ec0268017002600c403689850162030460a800113e6144c0bd8c4c820302dc52e803b00122b7c56b830b02320124026801700260c44018806d130a02c40608c1513e6144c0378add02f60d5c05040b78232005c00980d7151202dc56a8311006201b44c280c1075a27cc21d819b15b60f1c1db8adc816f035c544800915be2b5c08c8049145200ac02680170026008c0278ad3062a31bc018806d130a02c40388c090a1e023c19b82e2809f00fc06b8a89061600ac026804f130a051403880b90b46318a027c0d715120464015804d0036031463b8b1318822b6c21d819f188e059c4f980b51812145c1b44049945203dc027810101f204145558a5d15b2035c5448049130a0514038811b15a61a3c56a82cd016e2b5a08dc315076102de19c8c630a1e160416d837f15b610ec1d540499452041456c81011556012402780f700122b7c00d8017004200c4188831515aa2b4c56b8b1318ee02dc2c3859b06d902de6228c66801328a400b8009016e04040828aab03aa2b6205bc009016e2b6418c83b1002e075408d8b86816f00241308a290196008c08180e10a42160c05b83370a8a2b4c1838c0f05be2b54225831308e5152e0858117171102de51482611946002401181031746013406580b68a8b032c011810301c2148c2de8ca3009a005c1a48adb15ae31241848429016202ec1d18b4b1556042c649410386fa0dec5698adb062e314205bc0b1016d00265148103130a305c5148261130a002465180cb009a30c4087c2fb00460bd42a240b798922b5a004cca304c228a4015804d0196002456c810515ae02e41848b8a801309845148023063215f456d837f15a60b9c171844b066e0c64130854b159228a402680cb021e297407c8c7d02322aac05b800897c701c45f18c3c8afb0c642be8a5d021f043c1d8457d81f20c6401580cb18d22aac05b80df00760c64026851b0a4214945a483b11932151656a82ff15ad01ee03d8adc84c3152c5648a2904c203745ce8c5b130a05140af8a8915b6035c52e857d0a8a2b64634c43b02320ed22a2c57d007600ac026802100460df456982e715ae112c05c83090a02151461c8c6698b7006c00b80c5012a075456c837d06f62b4c1a48ada83ab0c640ea4b9d80462aac09e815102aa2a244c28adb01ae29742be847715b231fc5c3447786fa31941a48ad284c328a46348c6f14ba0984555815102aa261456d847715b231cc5ce830915ad2e7607c803b005601340658c8688ef2aac07c802b009a006c0118c5115a6316c56a8b9d012a018423b4b9d85fa0cdc6398b9c98b703e406584771932149c594c51d01c511de62d8c5484c328a46348c6f14ba152c23b898502be2b6c1308c55192a2ca456c4c9595ae02c407c803b005601340658309190f2d2429080e284c3152c08b826088ef03e4564804d0196006c01080c5164611dc10381fb01c614842a381b1192131be00b80d7151204f40a28aab130a042c0184c6980ca0bec1898319062e2b5456b8ad915a604142be8a5d01ae2fc46378a888afb0c6456c8105062e2b4c1898ad5059a2b5c17d80650196006c1c5857d0b0e149462f8c07987e0d441aa8c9497e300ac026801b01ae2a240a28985188e02544f9833718d1152e514802b009a006c00b8bf114ba035c5448c9d190e2aac0858103180e152c0a28149130a2b6c01880c5188e0254641831313e60cdc56b8ad315aa31a605a8b9c980f042c0118bff15a60df41bf8ad915b60c64594c43b0769152e5148bf114ba040c6518c871556042c64e804d0196006c0098c0718622b4c0588b2915aa2b5c2a580b9066e31a2081c10502062b6463f8ad0994700846524c878046321c6518ad6994b00f46334ca397e2297406b8a891452328456c810f18f9328605d813d0202032c1be843516672ccc64fc16d15b932766038ad3060a2b5a5f8cbf115aa0c4c64dc02305e9326608c8aab0236032c56e80e702e203ac0128b88992f2aac639c0bb15ad2fc6514802318e62fc456c809b190d305e05c8ad6813703e401582cd182e0e2c01d804d0196006c28d85210b0e14945a482ed187e02c41a8809b192b059c6364bf198e62fc40738021192a072c13e8b88992b039c08d81cb171131ce17e8c0715a52fc651480f900562fc456c8c73191f0e3456e4c7398fe0c6401d804d0196005c00980ef0a562d24058806d02322e1a603c02317fd2fc60118c87180e149c28e80f9182d) (ReplayFast.packedGroup 6 0xc4014898501f605a419b834915b6050c217811b06e101c601180010062001455580bb01a6297407d80d5151205a401d804d09ee144c0388ad5011a27cc1b4835105f1023600080d314ba001455580fb0076008c01880bb009a13dc0388ad5019603545448029130a005c00980bf011a2b6408a831100d90236065804d0002035454480d314ba00145558023006203ec01d80bb09ee05a429282da80e300040698a5d0196001455580fb01aa2a240b48525191e03b2025c0731899012601180010062001455580bb01a6297407d80d5151205a401d804d0196012c27b852500922b5461f8ad900a7045463e404b804600bc0168ad317fe2b22024c3130196013400080d51512034c52e80051556008c0188029130a02ec07d8169002e0084289852501d6072c1798b8906a22cc462580bf13e500c617d804a805304fc0388029017603ec0b4803b09ee2d2428081d50a4a14c42a0850d01d603b4096812b032e0234047837916ce15d458c40058002005c011811115ae001462a8031130a0124025c2ff05ea2b52024c0d51512034c52e80c113e605d40388029016200ec026805315aa0d5462680490a2e2b6c28280ff00962b62029c0d51512034c52e8175005200ec026802300a62b6407f84f70a260da408dc35105e5014e0698a5d01aa2a2456e835700922b6c025c43b185d012619d8514800b001456c8039863212ea002c2fb15ae00040698a5d01aa2a240028ad506262b7c0038c7b01a6297407f80cb01da14bc2de8add083a0db2003c17715b9001600080d314ba03fc17d806515ae035454480cb003600841c5800515a60c5c56f80070b0e149461f816702ea27cc05180a906a20bc2003c0d314ba03fc17d80650076013400d859b182a261404a8add066e0d4c20e804a800b034c52e838b01fe0bec03280cb00360b3400285870a4a301c1764005859a00bc0698a5d071603fc01d804d019613dc60a80b5130a27cc60c8add02ce0d4c61f8c1118bd000656b80530272042c0008ad9145200141be8ad3000e00fc01c8ad513e60c3c0608c5480130cdc63040079452032c00d805301ae2a2409c800115b200141be8ad306f62b6c641804900122b7c186804d023600ac5c540058272046c02980d71512002456f800115b20c340248a29005601340658005028a261462389f30072321a002c0530272042c08d800915be000456c830d009228a402680cb0036005c0098c3101c200fc01c8005000e148456a89f30a22160c060806d061e2b4c6318c788273046c02980d71512000456c804914522aac56b813919422b4a09cc43501ae2a2409e80cb166610d4015804d033e0c3c56a8b130271067e1bd8adb086a035c544813d0046319423b8337130a01c4047850d0a7a327c0cb411b80a62b5c05d80b9016a2aac4c28c4713e5026e6388ad480df0df41bd8ad315b60c3c23b8c171309014e0048adf00022b640248a290196297404d805315a60df463d830d09aa046a029c09b14ba002456f800115b201245148c7b00a62aac186803b005601340658ad701762e2a029c09b00122b7c0008ad9061a012451480cb0036005c0298ad5061e01bc4c280c5190200c456d811706f62b4426d811a80df014c56a830f0136297401d800915be000456c830d009228a4015804d0196008c0cf8ad1022e315405880c10a0230c44f9850d00dd067e56a830f061a00ac026802309b60b9c2258ad7007602e4236411b81c22da41d240539452002456f804900022b6452e803b061a00ac02680210146046c4c2819f13e62b5c1aa80b505e2163c029419f8042002456f80a30136000456c830d009228a4065818917fa037c1a8851b0b0e0bc208dc09b14ba00ec0048adf00022b641868049145200ac02680cb15ae02e45c540a388ba319a037cc6500de0cdc047409b94ba00ec0048adf00022b641868049145200ac0268021048e2b541c5831b1556026c569811b016203140608c0909ee26144f98ad70a2e161c1aa80a305e208c422e8c908137000456c800915be0c3404d8a2882372b5c01d800915be000456c830d009228a4015804d0036046c034819f130a320456d837b02920c0c2148a8903020b7c283419f80122b7c0008ad9022e2b4426d806900760c340248a29005601340658021004602e40af8c1516922b6c29285bb01de0e942a58c6503920d041a382430919046e01d830d0056013400d811b06f62b6c6408985017230545a485250b76179c0b3819f08320db626a83a686372b7c56c830d003605440aa836d130a2b6c18d80651901091e52e800915be000456c830d009228a40268247061e2b5c569837d18f6046e01d802b15ba10741d185070b6a02e405a852502350db6015804d004605440aa898515b62b5c6398477086a141a181c03b00122b7c0008ad9061a0124514802b009a005c1bd815f130a306401889f3022e2b4426d83a50b762d2416ec0b515ad091e52e830305ba2b740b3800115b20124065801700260e240b8817702f603bc5558a8913e603042ed82470a9601b2181c03b00122b7c0008ad9061a0124514802b009a005c009852b0a5e2d242de80b100da2b741c48ad7061a02ec20e8aab074e045c26d8ad085bf02d44f942dd94ba000456c804901960b6e63d80ec8003008c0008ad504c30c4417a41d58176109401d81711692))) (q (q (ReplayFast.packedGroup 6 0x4fc54442e580ca0b7e034819c85bb28c4548814513310b6e064819c858f2b9c532838d15c10a9613e826684e717642314245893a0c8c51f8361025a043c1a74135826a0912123c5710ae6154c299820d058e0592122c24501aa09a45fc8264848b306c0df806703ce0394132424383f209640e2826d0466085e2ad856483ab12c412681f503a907c6193849d176d07be19883c483d32fd413141dd836a06b20eac32117a208d20e7c1c516a6071e2338b788377127c1968b2e826b00740108134836f10542cc417f882e05fa05dc309017501260ba804883670ddc30741b189a6294a069c0ff01a5032e18080ca8353127c34c405183d201420d3c4ad08bd067e1f982a4832f03e42f3413989c62cda096c075115d04ae0ee81a882370444600410f861e1a32086c30f173d040e0b7817113f104062b984fb077d03ee5ee8343045503be06f88e881c7064455740e186f217e206fc4f111cd035e2f8856104d9014618b805081a70e2c06880ee81970e1c1a982ec817710741ab836a8163127c25b4031818e00c2054c0c30bb5028e584836a81370914246408f85a20b8a042c0130dce1b4c1f286ee81070214041848c811b0c8c24e848c80f709641398b5b050101c624e8323147e01be11e804f818617d2026c1110339012662580d108a500fe0db81ac807b03045a8403180ee2c8a009c013079e0f541e986da805f1b9c46e83f3120900a601486d507de1b12014c3f507e6227a00dca0915fe0d5457c401380261bd41ec86d480270f841ed88e8801b03e46014007821a03c2001c2e3059e0b441b040018002019c03580070006026c000806b1935000e009800314ba034c51480010196003456a810f00362b7c0f7802915a22b6401780e30a4616f426c83a4805f000400d8adf03c62b2c01e800d15aa00a456c810f0026000c52e80d3145200ac06b8a8900d60134011806f020631942808985066e1434645401b80622b4c00d802f15b2003456a8013000629740698a2901ae2a24000806b004600fc0378c6506f60cdc56d834917c6261201fc03115a6006c0178ad9021e004c0018a5d01a628a406580e10a4616f41d18add083a2b5a00dc00314ba034c51480d715120004031801b0292051456d8c81130900c60178ad9000629740698a2906fa0b54232800111b6136c56881e71592116422688d6805f0004016c06700d60ec2014c0030d222972006c00100ce01ac0068301000d0036009800314ba034c51480d715120004031801b00522b2c0f18adf001a04f40a48aab15b6320c5698ad717e20df40278ad8801b000c52e80d3145200040148acb03ba2b2400980d7151201ac0268023187a146c29085870a8e2b7401682ed001a0b340d98ad308960b9a016c03f0002018c00d835106b227cc01680a8805300a44f98013000629740698a2901ae2a24065802f006230f40718145173a311c4c24031800200bc0f48ac9005227cc031801b007e00b4054835105d201ac011851b0a42161c2a382ed18720b342258ad30b9a0b92017c02f005227cc0008063003600fc01680a906a20704009800314ba034c51480cb15be07c422e82f10b12147406f800314ba034c51480d7151205140248984805f00a44f9801b0002018c01f802d014e08c40548351009a079c0f78ac915be069c0e3402d8026000c52e80d3145200ac06b8a890002019c035804d02ce061456e8aab027a325c5a48541032e106421083ad15b100a60e7803f0026000c52e80d3145200ac06b8a890002018c026801b00520bc422e8adf03d22b2416e8b490a0614842a48c3d005e05144c240298006297401f801301a628a4015804d0b0e0b7427b4013800629740698a290002019c0358105000d000e000806700d6000c003c3b115b1000e63d8002800b019c03181a480072b5c00180fd15a200040f784ba800700ec0008063009a032c00d8023005228a406a8a890062000c002800701da14ac2928b49182a00b44c28b2303762b22003c00100c6006c0b3817518d900160018023005228a401880d5151200ec0008063009a032c00d8351000a2b4c00980ed0a56149428c8b49186a3054625802d15aa2614591809513e62b241af834b042e1232002c003005228a406a8a890076013406580050a56001c076404b86a6317a014c02b0076000402680230052151c001800516922b4c1858adf03c607a45658ac9034e06cc2258c88800702d44f980b9130a000c5558189183101260008063003605240808b22805f06c41038b22805314ac2f3801382ce000c55580010013019c031819c800700ec02680cb004603ec0018a8901aa28a40158ad7017600c45a4852b00f5000e56b803b01f6032c0b48b750a56000c293850d000201ac0268023017614fc2178adb000a2b4c628898500120b8a002c02f060a2d22001c00100c6013400d8023027e26140248ad3005e2b5c05d80311691000656b8005155600040698a5d01aa2a2402680cb0036008c05d803100522614038802f15a6000c05f801315b210d40248c7b0a7d01260a18c8115b5004e00b8013022a3172001c0710006012456f8023000200c40028aab0176034c52e80d5151205a401089f3011a2b5402583550a2e15ec05182ee811b01c40178ad300460c3c1718071005e2b4c18780cb009a000406a8a8901a629740028aab0046) (ReplayFast.packedGroup 6 0xdd41cd80f3089e1c1c2b0826d056a1db40e287a087c713340438457061e0aa461084e907c60eac2a38459056a10bc429880310ea1f04443808b04ee0e6c0e2899703c225fa217c4cd061e0eac14880870a820dd41cd842f0116247427b87b3049a14844c485510a9a0eb410f8585162a25dc1c18bac885f10bc22288b48a8322a42a087e30ae211862a9852088b30c3c22b82a907561184401887508b21caa230c461011606841d5830f0522021c266854506ea0e6c48e897709ee064438d4545906215146158b6687c71ad41f184450de1115e1d584f1010e101c45c87a50dea23dc04583f1073621044db827708ad151e17984b888af115c57243e38d520f8c36f45458dbe22a43a783f10a7f022c28e44818c16173a177c39b14c900de01b82ee879307d41268bc2861f0f242d7830e88c30eac043881511521b1439b845984ee0e6c07943c985a20f22014c02911720fc437a43c9810e04d418783c9080e0ac427888b90fe21bd412683f108b10f2620383c90342101c3c687a50d061c1c1f78191156d115e1a58096885f205445483e386ea13da1b7c035006609a2187c3eb09e21334217888b0f4a0eac47b83750736249c27b884085a31184150829f0de904d61b782d105522f3458d82b3055604d2168c4f108ae0dbc04383e3120a0c7c24082a703fe0dac24f82d1023a243c1878312890313c442087a509020ac43f84481892e0c7c270824d03ea244c23cc445095e07142f244618f4a0a8c341445786de021c22b84f1055222e222bc08709e20fac45c436f86de126c275808707fd0dbe2788841120a222c0f9836e88a30a8c14a888a885f10bc5fb436f8d521bd435a836f0dcd07ce14a84cd06ee048c0f9436f899a0dba227c4e3161612021c1c143070501c60388b90885f0a5c14987a4850b13c4445424589e223da0f9c3db08ad021e0f98087075613c41b3888b11ee0e6c42082770dea10bc079c16701d206440d08a5701e62ac20f9c08706ce138c04383ab09e2133437a88f706ea0e6c0f9875d056a210448987f104ee096418d41f3852a09fc24e816703422df408f8ab5055e0f3c0f98211050a12d4556856f08ca0b0c2d384dc810f1144278849d010e118422784ed09d621fc3958803055a0f343c18875056a1f040fa824d048a12c428985c50ab608cc0e28886848b12744308b91147e0914259847117d91186445842f85661d72043c45109e21274266854709da13ac14882ad079a0eac2a283770a92152c1cd82b5010e09dc22b81230d0614fc34a408786ee127435487770f66048c23081f7049a136c2a685a50ae60e0427d82d5085e0efc4108479010e14f22a5c6df1062048c22b454986ee133433c812308ae1c6a2a2c8ed0f3a0dd441b84f7088a240229fc24d09ee248429f892288a313c424e816708a215242a2844f02ce06841d588750d6a04dc1cd8191172d15160d083ab16fa23dc1cd85448a932414227887e88a3059c278849d04fe114409b854b024a0ddc26684ed09d60a441e6845702ce06841d586a9106206442a4454b84fe059c09b81a107561b9c4768191023e15261cd8a8088a3059c5be84508a8f1bd414a84cd120a004c1bb812308ae21022a2c401120a004c561445184fe1bd42008905002611422a0c83116e61f8a240c4810be10dbe1bb83d906dd14fe1a583a28a7b0c8c1a740b7819a03e405b453196ae03b222bc4e304b2115c5de452782ba2582292c2d5175d148e1a58c0a88a3059c08f81a1026e2a0a080c1f70526040218bc37708a100de01b803508b50bbe177831683630ddc0d8444b86ea112a1b7c29706dd14860fa824d076d147608f851b83220592106c25909a20832240c481098e0a02106c3750bed021e043820c8a0b0644587430b8616141228ac14512f1144e20888b28a230c742f0450f82ea282a283c493096216ca281c1230851118658a85bf06ee048c2304383827a0e0a214c3770851140608e836a89ef138c12c85d116cd136e0fc8284896f17640d3445d852a07e422e4477870216ac2f4445d82461174236c57505090cfe1eb833e88b3022c22c4461877e120c142445f86ea2f2a22ec1230625116656d82f31341115e21a84538ade0efc23f85f2845306f41e9801f0451114621a8312889b08cc2ac846088970e6c1c1443589c6170c2e485f316aa12041434315862a0b8a189c3d7062506de17581b7034d10be1bb83db08530c841df41dd83fa077207dc1fb05a212ac0fd8baf037a03ea168c4a5175e0b441e94425864217e204dc32301360d8a080c377024a0f5c18f810116090c5e22d831708ad0f9614a82930d090f5600f802302650f4e5d78bc5062f0c5c17143cf893a2cb218dc44506350ede045849704190eb6033806104ad0e9624b85e0874707ac12b437f94ae05ec4f3437b93c629440bd8ab885770aec1b8c37114da05cc4e6437182e205bc4fd436d82062acc527817b13c1040e0818a6702e6272a089c11318010dae0ff82a7051d0d4619083c08697018c030827c86932cac0318bb4868728ac545814513150cee2b0826e8637071406b42fb89a60b6417d831386ee0c12187c5c50a86164c5c94305863e0efa181c079012901de1148077045d0bee611845085a30b4424642f3818e025a178c1eb04f90bbe0dc802685cf0b9c55542e994ea052c4b742e7930a)) (q (ReplayFast.packedGroup 6 0x59444684d305b212440d881b3025e03ec19f838503ae0c3404480dd0b9611aa0b2c86d050a157c2e4853504de1cb40908b1b052206440b2808b055a1e120d9c55f184606ca142c287110e09bc3968127050a2202143c26f0e5a103c43c4285882621e2137c239110e072443c826f11020de4142886d056a201c3e288910736133413b84a709da215414886b9050e0f8c3c24287845209342a8854d0aa616142df857906260e0c164428589360722137c239110e049c0e4423989ea22420e4c1c91125077e1f08246839313c444841ab83be06ac11c81c884db0d8c1958c848493165c1ae4105820a033c643424786f2104430b424580d20692115c1fb049e08ac1244229853e14820e1c29707c902ee05a80ba8367134c5ec4135893a14f207dc4d30c1103ce0208364800713c400140d78ec21d940e3870e800711fc0018127048a133413b80d7052a06cc07982b5026a11141f88277099a096427181c306ea114c27b82d50e1603ec3b041c387e20a543a985810ae215cc2a18533050a147447c808b01f61e6a09ac2590eca23f42b1858081e71334001812704ee035c122829503660fc414a8277099a09642718135088a04a43f38375073613dc2f482d50ee216ac07987f2826b0fc414a84cd09c61fdc47e8b7306ea0e6c09a85710ade245c2a985850a420e0429287a8836722f445684450252114c3e882b50e75035e12c84e30df61b94222837508a6035c33e81c5056a1a72094c25908ae2dca093c3f909d6121c1e240fb849e03ea007c49f049e12e2001c4f1001e000c18d400f8006003c14a849b048a049c1ba88a704ee0fc4094874d0b0215cc1f185330a7e1e52094c2b511de1f842578454824f000c0078295048a133409481b3024e003c14a84cd04b2070a0f9c27704dd049e271825918420f34001800f052a07cc16a849b048a0f8c2a3839b099a049c3aa8277011613dc48d891d186e32320f9c245099a096439a81c384ee03a419d41b384b2229c3a683f107c6160408f84750f2a07dc045824682530ad41f18259048a000c0078295099a113c2b085d5025206cc5b9842f0ae211843cf41b38fd21dac22284f682531f3421788b0824f0f8c382400f8006003c2718259048a000c37781270522133413b844f0ac2175413786dd01d219dc15a83a50dd5049e24d86c3163613bc37483cd05aa003e1ba86dc800707cc0018377099a06cc1eb8125001e19f42668259089e15842ea82b50df610bc34e400f893613341bb83d7024a096423f800f0cea0e6c13b844f0bfe137423284b2801f126c271825906ee0f5c16a831f099a0ad41c781f916e60c5c23a844f0ade04a409382870ac217fc2c285f30c5618b43708447089209dc1cd800f04da13741c085df03860b5c23441b380060ddc12284cd04b209dc22785610baa09bc36080e90ce20ad4363842f0d15000e0f9829106ee091412c84e308f20f5c16a83eb0dee1264148824504ee0f941e98baf04520b840fd8003036511e61f586c888ef0fbc106431b899a23cc1ba8277063611dc3ac431b84b2138c15a87ed0636242223bc4cd08f2114a22ac2590afa090a229c25909c60dd4074858285ab133422941b386ee11dc1eb84cd0a1223f426a84cb0366249449582d518fe1152284c377099a0964271844501ae132c2bf44d591fa10444674477899a096427184d507361f9c23b88fc88a7110c22982d909221422285c37707b204921d2c42f0d2509161d2847f09e2129c2668259048a2c4437788f30a9209dc14a83750675091626681f30cfa091437243a589e20e9423fc4f500510e9615a84a709c60e94588847f0ddd0e96266825909c60ddc3068465074a1bec23b869c8677113c19d44cb86ea133412c84e3099617cc28585670b86176428988cf085e1f522c1cbd304dd160612c8bb28aff07143f3457d96ee2f02066c0cd17c915660fc82808a8b0a542a2454b81fe2faa288c4930a210e9609184e3099a0ddc1d245498eb203a4479454582462ef22a0c49b09710c161ef83048a13142c26a8ba08a070f6c28144e183f6092226bc4870969130e5d28572843b083c10e848c88ff23cc3f6813508f311144844477888a30145bc445388860b6423b422d845a104c5b685ac886b07fc12b4037893200da1d2c3db086a114c1d2413583f2096426683750be615bc09c8281029e051c09a4287895e07142228479184e092c5bd84c2838f071c2d08284825f1334097422d8736104c5df412584b21384092822d08a60a1a22cc2810c16139a122c4130489112e266844a88af07142b78b6304d90086010813284e709cc2d8422b98b208aa217c1c516f2135c13643c187e60a7410643a582460a1e5a18286872303a4209812107222e641dd430f89c607dc18e83a4850b13345ca41e383c60732122c25909c60ddc092822d0782120c23f85d10bdd08b612c8125086904d62668375073614245ae412f85b230a430440f396be2eba043c49f045900a607983e301e604d40438285054e0dac09781a1080e00a41d5824507362bb41608ac2850b0a140438029061e101c26684e3075613c437a884111ee09dc12c837507362b944948aed04b60d2c60585f314822b0c2b7813d17790c3e228830f0d690f8e2548c32861f0a5c37a40f3861e0a4426683ab08ae0aa41f187830eee1a0c3cb827704b2) (ReplayFast.packedGroup 6 0x1b21eec3dd137a25240a4896c87bb0f74553815f14390f760a2814d14850f4e21c843715fd04ee1c483b88023004462a813a879f29340b789de877f20140e287c285e70e6c179407b80f60e3423141fd89e2000201fc1fd007d0eee064821b0bf90dce05e8372877303fc1d3860701d90d16243834500f231d21dac29516e50e9618f83df07710e8e0f28262825f048c09743a188da10a21cac49b09650e4623281b6833706640cd806c80bf0bac02f438f84d602da019c03317a90e160198b60865f00cc197432980660ca2013c033004d01b6019806c8707015c0ce4381899e180a0d9c123036506d626881b486df134428542fd899a117a0dbc4ad036d0b1617e82c48303060433f436786f20e421aec4df0a210d560238041158227ac1aa8aba86a310c42168ac0869f0d3c4d8830113510d3e17f830913550a060fb8293050103b607f80ec869715142ba830485a70b4c642433f89160d3a018c1f900610cee0e2817e805f00bc4ff8a0106a627f2193c49716990c6e5118977028a2a0218bc17902ea296a189c9eb02ee2722141c28307750c36512851515050bee4a08a21027e285a11cc49504710bce269869a85db126422d40f3808e03ca170c2170da90b5e1098ba8859b13c435e40fb89ea1ad2042c40701f61002017c02f15ea0d54579402f86b20d5c5784013810a004c01742c5859a0bb213ac0c304e90a96068854a81f3015c0d240cd81f20332026c0c500990a661e6843c8513034407642878306068213ac24116c909a60608b2a84870304026423983ee116211bc4af048508d6034806b04f908ce085819c845708ac21c843715f908ae5618433157d021611c8013010a0f9c471421780520002105c54f0aad081602b805b0761080e5808a0b06aa2bea0f8c05700b60ed20f3c31106c107560c58bfa8393025404b849f00f107062588259038a05fc2ea85dd161613f42b38b730bae2cfa0dfc2990116130c09741a3969e085c11b412f85322eaa078cb6b02fd037618f8ba6806312bc018405f882e03a4537405d86f20d42000c12f122a1bcc00088890936017c02e80f101ba1fba078c05d025e245424d805f000222245b9883e80bb04bc48a849b00be0004444857100ba1fbc0fc81be80bf04bc48a829109d9017602e8903025e245447386f30002222402f8533056a0d9c3ad88b7023e0fc40c881a301e106fe0df8001111224442578031107d06fe2ec812f122a126c12584b508ca24445bc883e825f1bcc0008889053a04bc15a883f0fde244409cc1f9095e00c41618128825f20fc3ad800111121bcc08f812f0fde04e41e6829d11ce083447a412f8eb61bcc0008889053a16045aa86150ade2d8c12c812f0f46017448181fb11ea2d3c0e081bf064e12ac24641bf8de60004444829d116e124c1fa84e7099e243425281bd045504be3ad800111121bcc09788e68273000444481f900ba240c09c85710ab62c34465809d096208dc0e2891080bb017448a80f1037e072422289108393000444488f5107e0de427b41bf897e017448a805f09f6000444488e709a62434379829502460f6c5ed83bf090611f40df8c1d0f4506fe0008889039224443ad883f056a1fbc126803080bb01740008889052e23d441f820d11cd044e26284bd098e17da078c3e30f45017e078891507c6017a078c001111215cc14b80f1167220fa078c001111215cc0fc87ef0de60004444829701bb20fc2c082b50eb5024e24884cf07ba139a02fc5730f4600044448b67107d00c65b981c5162e08ca003c079012500061598113006203c4158800704ea20fc131812b035e0994147848b0912017c3d187ef049a07d4101875b0002013c0f281bf1636245424a820b0a9a155411a8363119500060008bc71711001e0788031051e081402f87a305621fbc12681a10eb603741a583a3014e044c00080071555044e018805f02261e8a06ec05f0f4600c406e811385422f3448a40dd81ba03c60d0883f0eb600c402f87a305520ac437989150fde064426f8495049a03c448f8a750512044c04683cf1196075448141138de600c402f87a3116e0bcc045896081e3017c3d1824d03ea00c4090890317f6232c11a855d022623d2054c26904ca079c5da40078152001c07883ad170d02a616280a906960e8c52e816f13e502a64fb816f14c100c602f87a30de60a7c146828b05660ac43ad81a10fde06441268aab006202a44b989e30116027445b808d119505fe2568b3c822714e40bf40e385162fea06ec6f30eb606840714077854e0dac5eb8113171d017e331849f054e198402f80dd120622dc37983df06d607fc03b81bd121a04740d7849105f6239a02fc49f06d607fc0f886f312060ac4159875b034206443ad87ef0106023405788cb082a2d1a02ec3e10de500d615382868067017c01a803300ba0a9216ac71500061c8a164c72700061c5a143c36f01b90a1639480030e3109ce42d824710cd09be23381a684730fb404240dd81ba0daa01ec1810079075e1d080288393102c20988f4836b2c1c1ec8b3483670f8414e8b1c836309cc1ca419f87ea141a0b2c413164d04c625b85c4825f067c08f848081f70c9c1e540dd851a2edc03b81b5026102260e48c21011208e44434089879a0a1443686550ca60ff41fc86b910aa22041bb855f0b8a170c2a185930b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x70446f417f8f5a1174406412d9192000c40f410d87b60c5a01bc427021a00da089c12306950436086808d080a10f4188843e811b17341918a3f011a2e442fd812d067d04360ea868881b7226c0018810806f109c15a8113006e21f443287c9112a202c04484ad05d6071413b846307e217542ee85d90982170427e85670c0a0f241388789021a223c23384dd072e036c14c888481b72c4406d8858821b2ebc5e2810d08ca11c426e81cd07122b3a06dc1c710e100de01b87e7106a23fc47e8277052a04a201bc295006e1184218829503f206cc1d08368806f0a540bf845303660e840d98b11104a206417581df0ae216a42d8855909b6132408e83c7079611f4199833107360e4c07383cd1032193c22582d9006e036c06c41df895e11142ec830f034e09bc3bd8465178a210a0d9c8d1038221220bfc8471232000c4754113856a044c0bf819f89e221ea0bfc4f1053a1f94419813911f5044e15a811302fe0f840d980890546067c0ef84ad05d6171427d85d90c26118c0d38381077e11941f441b386f20a7409182fd064210440d9847b0bf10bf6091829d07c20bf412c84f100f615aa17ec4f1104505fe0bf84f1110505fe0bf84f10fd620ec0e0890682ff13c44644113856a044c0cf84f10546022458887c71012215c0e2849307ea05fc2ea84f909ce1344437419f89e2218a089c4f1056a2c4417e8113088a12b423f819f0f6a0f043ee419f853a07e40cf835d098211aa23fc7cf0382205a089c29d09be1fd445d884503f212c45b9849307ea0c745aa811309090bf614e84f110461f4c09c88cc80f7208c3e988cd076a07e425781c500f50b66424884305b20bf223ec7df16e620b223cc24b016111ae2b88558833f0a741fa819e85330a6412344318f6e1fb43ea84310a890da641e882506f2048c1b44461919e11ac48487f706f2048c2088be088a71edc3fc80030fbd03c60e280f088a307043ec443595d62ba41c48a68886315d402ec41100b9109e17081fd856607f2212c4af041507f60fe849b09da0a440008029056a109c10b886a86d3104421241fd856611440fe8841000209dc15a8368826b04d42fd85cc884f20ac3ed83a111c90fc60e28b5302fd0da644587f1122604a442040a3816a028c1b4420b8452082c1e4405d824601721e9c5d9179d01ee2b885d900f50f3e04283c686f7114c1bd43a184ee04a20cfc113033d0806100843486f7287c4b8814514ed0d36546898d028a28b2113c4870965025e4c78a2f028a2a3a03cc079044e025a03cc34d00f10dc653c817714a10b2624d8bf285430b241e982a085930f4c562842315790a86219841f1581088e4b9814d14f104b6111812c84d7265c4ad826b12fd0a7e3a182c90ea108ae1b8822a83870a840e1829e86e3106c215843115890d8e1b18a2712f605145424313884e0c4a1b1c363143a04fc4a4436382a204f44b6435189e21d72195ca730a1e2a9a193c4f309ea1d9a0b5ca0b02d62a9a18bc1230741008624384b8803b0074010423d970a08f2189c423157d08ee11d848c835b06b418983cf02e20caa180c3f1064d08661b8837a83c3078423041ad823a0c5a07fc30101fd058620d8350820b00ac082415582da05cc4ee407980f205520acca39153605144d6415584322c8a0a9c48b035a0cba0a1c47902a6050c0ac896c82a72a140a6897a829f11f40a9814f144a050450d414f82aa053c509415388fa05840a9836288fb11f45108155146d11f60b08ab7027a2a5a23cc9bd154e04fc56344618256098a186c30d08c211e44b0815f142511e60a68149127511d64e18933028a27720adc47502b605b40b88a4a88eb2a0c52c8177158d11b64b0894d02ee25ea1acc35915ed040e1b68103057a0dea188c189062111ae467832112110d661ac8a0688a7114c09f813d127d05860b08155029229e2234c67b0ce619b4001866e8543070c34082a10d7908662558219091911862f6830d0286056449c445f828a05240a389a0886f090430043e7888e10dc55b4227812a089c03c416f93ca05bc0b58169139d0c361f3830c889328f44d98145153d056e553816914e505560aa815b0286285a19fc489067d111e2238449134204fc54b4163829e058c4b044478282056c223445b970a0f2a14fc2a3053e1e2222cc67d08af13c433d4363828e2a0a0f3c1e706c5115603280610761102e1108b7087cf17b450d813f128d0bee20582fb07ce149c509445392ca054450a444f80d63032224c1590286259a036c1ed00d9111e0ab896a886f25e40a58a828447084c111848c844b1bf414b86ba842b0854112436385ea0d82188c36506220aea0b7c9db02de2922195c173138d0aee1b1836506560bd2081c2bb02050f4e21383d280db0104036442f936202d4498427b84d609ea216c3171382284c0b78a0c885303440bb8c1e861725ec542814b1571076e0ed830a88170bec0ab85ea87cf051c0a5893a85f72dbc17d431786260c5c0b4816d13a90f961f283e68627102c18b83128817275c522817b1509101e00186ca8347071420b82eb03450ca61bc8b9b048d09261948b40834702742588b4f03461594241824881ff03fc1c583a6854b034418482a503ae0ee2108c2110442310a18bc16b062d0fb61fc83c686eb0dd45e443e7950a10e455043e58846109c53f406d8186) (ReplayFast.packedGroup 6 0xcc01f802900f60acc04480df01f61aea06fc03709ea1e1c42b84250f8d00ce019802904fe037c5818223167215c42a980f3076e1f3c01888ba81bf00fc03d84f5084d00fe01f82b3006600a415a80df17de045427987f90062246208ac02902a603ce2e980310df1037e2788029006600fc15a827701be13d40a986fb0062174a06fc29705261dc411b87a8807f00fc278803f056613cc0a986ba807f0acc42c878900520acc15a80890f9212bc10586bc80670acc01482b5057e00cc01f80df09e21dbc09c87a681bf13c43c340d989e21e6201fc033056a093401f806d89e21f9201fc24d00660afc15a82b3005200fc27887c6807f13c43e7847706d100ce15a8033056600fc12682710ff100fe15f82b500660acc01487890ee21eac13b81290f5100ce125854080530ad4046803f1842126c1e682b3005210641fc84b3006600dc35384650d5609bc351869f0d5a0ddc1794029856601b440180010052037a036c03f18420ffc5fd8183029d00fe01f82b3109213d401b86ae807f13cc27881530d5900ce079849907d212e4238846f03c6066c15d8441031606340368bed022a00fc06c8033065e084c1078361026a0b3c1764339889e3232189c2950322047c2c0856d161d0bfe536816915710b562328478858b0e2420e82a4814f029c1634285876608aa0a7c3ab0541001e24e814f000e2e42017ca0514de05d454e401b805e28ec1be801a836f022443388690e4a06dc42d42198832054a10bc73f00061cf20fbc4af038a11320f9c2ff06721a5c16241e7842e03be06f886b0b5e03ba06fc0df11d200041f183eb0f260a440fb88d5084e20ac3a38259167203a406dc56f16c607ca057c0af115a036c2d7884e815f13c4455407f80fe2e3405740ab831e0ad405540a787160e245714081850a1d1200fc441005a323422a84e50072007c1fb80a701020ac401a825681030adc00782af04c9007e0168039018e007c272840500e21834040831908e6045422b802d08aa079c158807704ad079e09b831306c60b54142401f805a11545dd84e50072079c10c82b104ae007c24f8b2f078606b210cc2b7001e090410c41e7805a00e46468bbb09ca101424e808117e604540d68bb104c9029e08a8c0118fa089c1e5408187620c64306401f815a029c00f808103cd00e601c81de86df237c469882911861144434435d847612e2191c49f165d0c461ae873d08221d0a16ac31106460a7c20882d486db11cc259436989e21f72096c12d10bd0c46209841506210d76209841511810d661f1878685b30b642a340db81b622aa1a8c7210e26000c39c434b832206fa19fc2910a350b5e09082d686770484091872486671be435686bb0d9a0704371420d852e0832198c6a1080e1ac2194ca9d149a0e2c552426f8dc61a9436880030d65071e21a81c704dd0c9e39887670e96000c38f43238e7e10443a8430387aa0c0a190c17309b20db218ec12102461cc218dcaa509b22a4a142c2850ead03c60788872862f0bf459d81a6862713c43a44311903a23041b7885c861f13c4371430386620f2a0d8c4c9036104c60988246806b127c01a416f885a0df40b7423d81d20ebc52d40c38c02030c11e417386060dfc0b9817113a10c0e5388ac484330abc0e1821884f70dc40b68171148d074e20d831281fb03f40e9827a85fb105c1ba429b81a213641dc4239876211020fcc29b0471072635b82970ded039600b805701c9031e06381f903910ba60f6839485cf04ac13341d5936e075455141b383660b9a16ec32706a2000216cc49f04aa0c0a16bc1230e5d0a76000802901dd077e25d8c130971025e0ef80968533266c549814514650a0e26c83a6827b04f418d42238ef21e1c3b780310f4d07fe24484b883bf077c0a5815d1429077e49f814712c9058e0b181570282252a0b1c94d02962912043c1ff010d057e4d081df152d053616e815f029a052449f415f92ca057c50a415187ce111c0b18222827f0d641a98357140504f609e8945027e286209ec151027a25a2139ca95133e051451a42718fbe1edc00187c8848b0194122426f95de0e2c53641f9818e0b5c2bb41df828a28da07cc05501f107560a28a40839b0eb410f41c7870e0e3453541b385d205040ab896282a70acc01b410d895e0f2201bc427006e038402e40f1905e234c00188f081c3038403dc2b509361504259807b168903862548bdf0a8212cc0798b210436102c169815306ca062c5c0818d00a6036203dc4551849017601b842700ba0ad404480e1094e30841e680f1021a12b403d87bd0ffe213c105817f87c61dfa086c7b90ff6212c257820b07c61df2078c86710b61eec3fe80f104e5038604482b5024e217c3df8801095a129c428820b07c61e0203dc2eb0822091c19485c5073617643e3833b1011017601b8427024e0ad403d805d01c2048c28185c916aa126c276812f052204345de81f907c61da2070c127094e038400187eb120e070447840e189c61ec441c881303f212c422283e3063a1dd424b84ff045101760d98123093613b414880e1177a15cc27d805d0fae236c1d088d881c30c843d7882703f21044070407b856a049c0e3812d02460f6c1bb817f04b2000c462829500f60a0a0bfc127025a129c0bf41c7824e2304461881b06f2048c1a584a7112d06ce3ec88d31052)) (q (ReplayFast.packedGroup 6 0x11c01a8055101609dc39880e900a62fa4028834914ce105c4328b0d08760bbc43840538e62202c13b84f5111611045dd805303221af2029c80b01d2293c0168c8c806b015c029803480b7126c16484b880a7126c6108057008e0cdc093813700a6016c21d839509720d74044846504820b6c169836500d204440db808f00ba1fec20b801a80bb08b418b885e80b711045dd84b9048206b2029c127026e126c19b82d900ae1c44020827700b611040168c8d072a014c1bd405b80ae011c610872507360104388849b066e0b645f4843b001e12e43808251047e022c5da826a80af0164023889500ae218c15a872f10121aec0c8805b024e2fec00081a1081e08f202dc6bb10121cbc0748883026e104c16b8a8517d2293202bc05b00ae000402c88950d76164419e835880b7015c00080470b2a0d6c0444057808e202402c8895056a049c39788830826016c29b805680b7049c44183790b820e9435d4059808e139402a84f100b2218c044805b0b6216b42ec84f9034e1194113800f078a2fbc43783cd16b1016e02384f109ca015402c808910c60ad4397880905fa21ba02cc135056a2c3400f83030cd61a2417a80a505bd015602382b500aa2254397888302ca172429d8883056a1cbc209880900af1aec16b850480ab0ad409b84f500aa13c44424055856a011c278880b0d7a1cc444580e907be0c742098367149a0e5c5f4844080a313d4445404790f6011c27a8874808f067c43e8867024e21cc15a8727008e081c0bf40478d660ddc09083050b9214d42e2859307ae0c7c3bf808b060221dc19f8b1a808b2f6c1de831f006301143e588a1008e2134018878b101e037c13b88a28063011c42680450f96228412682930062203a023c5af008d01160228047914a13c44514045808a0ad4399404585622134022880f1136049c077840f06261afa022c2b1109a010c44d86bf056a203c39984130625010e021805111c5010e47086d3008e011443482ad0f2213d407784a70086308444e8745079a047c1a5405189e22382023c8e109e20fac471404591c201141f588e109e20aa4471404589e2238a021c07b056a0acc1b7404188b216bc234403589ea079a003c0070069007e003801e804f001c0cd4019800e0e1200ac015054e127425c84b303da006406482b104ad006600c8015054e1274259831909720ac41d683b08033110400bc2a103cd00565c882b1093a00541b5828f075a122c178826303ca095c343805109650056003849d051a123419280830562078400a807703ba092412980d504ca08d42398226802b001c24e83ad05e2099413180d503ca009c12b81b900ca0db2008c95f02ea24d2003c00701e6015c023804100860164008841906ca006402a8015056209f400b828b020603cc02380450c72191c321863f0c6e0bac0e282a31599005e0208043035a054a00ac05501e6004420c804700820d9400c800709ca005c00a8043026606b40c1405581e6004420c804700820d9408a801985660172008c135000f01040218007002203e400c864b03e204fc0b9401981e6001c0088665032a03e402282b503e204e409f8aa8802300640088007002e0054020804300aa04cc0d6864a80ab004420c803701e50066008841901e6015c02a80370339004602b805500220acc0ce4011800e010400882b30c962dfc34486570032001c20b865e803303cc0c883548023001c02080430252063c325400781e6015c02a8017002a0064020804300b616bc008819d026603ec00381a507fa039404a82e3031618ec102865102de04f20c5c0f300aa015c0ce81290c8a190431e812306ee0c1422e85c90c6e2d540c58bad0c69069600b85af002a0044099805500ae06740208043035a079c27a8648800f005c2d78015002204cc02a8057033a03cc072830d000e30b207dc01100aa015c0ce849b01f606a402b805b050a079a07dc0f301ca005402a83fb012a0fe400b85af002204cc02b819d03e204f407d81e68023004461083f901f20fe40f880f3054207f2008c05500ae01642d7805b00220104021818f01e6015c02a8219034906a61fc84ea831707ec1278b828307192c0a9c4f10c9104fe332865f073e19a209cc64d0cce0714327413589e213cc00040fb81f6196c1cf865881f7075c1cc865c81e7189402b8055026a069407d8633033a060c1f686290272011c02083650c4603cc1eb84a70c4104e609a805500ae069407d8633008e0064020805b08760ff41b2862501ca0b8c31186270822006a09ac13501f60fac319413581f618cc09a82ad0c3504d630e81350272187c5b385710ab60ad4317810d0ba504e607d82a90c6504d600b8015164a1864094c041008606b208ac055070503ee278863081e704fc10140df84b208dc16a8bc0806722fc47f83d1121500a615a807b056600a406f803f0066174c37c81390d7500ce014803300f60acc15a80df007e054c07984f30ff103ce07984f3123103ce07984f3112903ce01883b5049615c41e980b081bf037c27a815281bf00a403d82b3056a00cc04682770ba6037c2e98291059a09640798b8f0392073c14b86fa81e7127c0d4823503d22ed464681bd0882313c21384b504560874196840281bf13c437d81290d7901ee1f18032807f08941518295112900ce046803f056a00cc14883ea8067) (ReplayFast.packedGroup 6 0x2072023c723042e1c52022c3cd0242104c0238bb9008900c61e68419006e010c02480310676029406e896d0b92022c29d8703008e1e3a024c377083200dc02480af053e00d408081130ee501261bb8419006e0f3412384110b9214ec5aa804706a200d409781130dfd011e090819102fa2a1407382e508760bdc023404380860204078812d082e012203dc4b304da0d92024c081009221441898812809302040c8803500920c4c0df877480ef0cc43664073856200d442b403d818200f422d406781060b1c533838714c501860bb817913a501764fc817514cd01660d6818f0081014e0b8894a8093047c0918080805700ac2d7844105420a72015c02b03fe0a3c25d8c5718fe099201dc24d007500ae024802b00a6315c14784550401014e2208053045616bc14e40538882012401585af002a100c0f482b3000e0974084805305ba0a8404f405380562fb2024c26500560ac413e8235075a01dc24f836c807707d40fb402b83d60e8a012c3e100810036012810b0222046401d8199001a00ac07c82e0801b00ec0cc8111023200344a280ff1285003607b81190222045c08580eb004a00ec0cc806700c201ec02c82e100a6012400689b501f6145c02e838f04620b9c4c04059823a0162033c11d00e6019c02cc14704e6267402c89a280cf01cc03d80d100ce01244da898d061202f4059810480f704744cb80970092266a039c93f127a0ae44a0400d8a3e14a400683990511014e4a280b700a609aa01dc03b0341019e4cb89890572267a029c23f0b8e06ac095809480930e24066403b804a03ac08e810b022e044408c84190082025c0158049128a250c077803b1291012608e814704e6267406f89a280770c24029402b926e051c4a9402581d6042c08b8111023203dc0338069019e040c20c8199022a009449b895b12a225644af830909b2013c4968073016a0d5c05080a30a2e0cdc2bd85b901960ea2012c119022e042c0678103083203cc08a819900ce03ac08880f700f625144dc802b017e0e344d580c9004a01bc1af80c2804b26c44cb803b126210bc05d83570a2e01240ed826b004a26ea064c22109d20eb415882ae817f065c2958519009e02ee4d88931085e0d5c625407b81a2046408b810b019e040c20c80f3022a066403480eb022201ec49f899513360c241c48053085203b41be852b017e16342c580e5066e0d1c1a080bb00de24ba03dc0d1022e042c081841901d6044407b807b136a252418484d901a60e2c4d780c907522ca42db40c986fa17ec4d3407b81a2046408b810b019e040c20c80f3022a03ac088838901da14b429785690b7a04a406484d900f60d3c08782cf01fa128c1a0897d04760b9a094c0eb01a20e24076852f0b7a040c20c830900f504564a789891306261c06f898c820f10740f34103820e046407f8102820f04644d881191372108c0f340b381660e6421341058076266c4a481d9005614c2067c10501d6042c08b8111023201a4161893f132e254406783090866266c1c4842901da14ac2c6858b06e60cdc0724105822e0b0c4ca4103936206844da841f084d03e64ad841f12bd02ce0ec803b0712109c4a480fb073a02cc08240f381e6066407c8103020e0b8420f89bc820f040c085895d01f2041c1c489bc820f03cc0888103023a042c4ae80f9033203ac083841f07b9041e08e82a50891040e0798199084e10ac07c40fb831224d207cc0f30332044408c89b7128a0524170841b137103ce0758111023203cc075804101f226cc07d80ff8866079a07dc0f91366044408e8075128e033c015810b12ba045c4cc80eb01ee10644de80b5061200ec1ab838900a6012413c853081f3046421e842b03cd03ce4db894502920102077c4d9127d03ae08580ef02ce042c08b806701e62544496804f01d503ce0bb80f2809f013c5f640f382ce045c033899b126a03e45f680f281f3013c079c2c31319013e120849f009d03be0ba817912bd03ae161894e81970df44aa82cf05c6032c4ab40e5927e0df44c882cf05c6032c4c940df8612136402940cb8596032a069c41912be0a6c4cd40c9932a2694183807a817f13644c840ab93ba05ec52540a7869a0b0c14c40a58622010a04fc321000100be1758417005d025624f822e803f007c21f405382ee014a046c0b903e5020e07380a680f7041c141407588ea01ec03a80bf18b230640c4818d011a02aa03dc07b0106050c0e981e6810710fc03dc07b0182044404a407b861a06241ee830d0182020c03d80c9013e029422440c9941e05144ae40a5861a067408c81d50612068420c8b2b029a05dc13b8052813f020c18680c10312061c0ce8b2b034204640a6841903aa1364052814512ba027c4d680d30c0e03fa04fc30d0182020c052845f03122cac0a68009013d029618680c10312067407b81870106283c06880a501d605dc52140a58106251c0a5815f061a03040c38a0f03122cac0a6819d0232075426c81a10832002429785bd01fe056404fc09f17da084421b4083861a0304041809583120672041c30d022e053450d896b02ba057c04a8a870106027e1618342812b0c3408b81af04cd020e10d8241075901ee06081850465017605a809e80b305dc162405783ca006202ac1a301d2105c17581b080a7034409d4051875a0b6a023c413065100d615a805700b2))) (q (q (ReplayFast.packedGroup 6 0x2c0098011183203040ce800d0296008a008c013001e002c0008023028e052c00840138026008a008c011009a0062009c0130016003c000801b002203140268019029200a41a2801f00f229b200fc345018a05d403c89fa8037004c0058009001e00040a2801902220b6c00d82c300ba097412d8bf4803327140ba8a108027002c0048c19048609a402780a70045003e001800f001600241728019176a0c6c01f801f1531003e005802700062fa415b8001001e007c05f8012804f002c00482e5009e077a011c003000d004e01189d88017004c220800100162eec0d6400b8006009c0848001000e007c00540279832000c018801f805e02f2009c0270212007c04c80c900263064039807505c20684012401f819201cc0d080010192004c00f4027819200040d080730026056a011c17902f6291a000c03309e6000200dca5f151a05d44fa400b9832006c17d824305223064005815100fa03540998275010e10fc01280c28017090c005807d01aa04cc148802a8017090c60c803907ca00ec0ab8a7f052230641218157061600d40058441004d002e05c81570522306461d802304c229f41c68353011a29ec18a8341066e0d1c629859f0b3a15ec286804b00160244104806f036500ee16089608073090c0848c1902960504022897b12ea108c000c00103cd00d612181091832058c01a8039129a315c220895b0842079a01cc1091832058c0ab8c5714ae110401a810714a900d64af815714b500c617d8006804b074c01c4001806600d42788001004a1d5c588871d00061ce439784770e91009601984f1000200d4012849d09321ce4020875e804b00c401984f1000200d45f980250ebe123c0208739147e00ec20881b50e910096259846500622fcc01984f1000211bc3b182bb007600940984041899e110c26f837901261844001871d0be609643974033800600ca01dc0a509e21cfa01cc161158e10e4580403580060a8c003402986560184055401f803e2a0c4f48179158d007e0aa816a800f001c00f826f007200a401a8076807309bc00f809f000e010401780890116096407480db050100d615a80890ba60704040401f89e2007c27982e10d5a00d436c401f89e2174c15b80290665001e35d84f101050006371800705660002003c001000e00da000c001002b000c15b4001800e00040478833006a236a003c4f3011d000e00182b3000e0054038843f0056038c02140158566000c003801f08820ac401c82b30006001c2208bbb05620054015828b054e01640d6803a807310dc0568063007100ee03480a30142014c2128046800f001c15982b100120b940ef836b00a1001e15982b1000e0a2c0c082e5057600241728019176a2fa417b8067057a071a00cc01903bd000e0f38003000e0ac4159803b09e613d402f80650136016c02a810d012a155c038854f012e08a427984f5013d000e0f3800705620acc01d84f309ea017c032805b00aa02540dd8002800f0214003800f0091001e04282b30092127c191807b00fe103405a806d000e20cc47d88c5015e07144f889ed06a627ba003c4f10176015c05b80b3038a02744f8841500d6005400340b583c62c7c26b407b893e09542fa807a8093036402440af8ea21f9404e88c4810b0ac400a80af016a01b4066830f01090336212805709e223ea05ac83309e202ea036c06d016901560e284af00a9032e62b8026803709ec17f8a988007000c00d403f800600fa064c003079d030e00182d0817f000c0e140138006004a05ec003055d02ee0018834816f000c3a940b580061f9a059c003118d029600187408147000c38740a180061c7a04fc0030df9026e00187aa812f000c45f409580062342047c00311fd022e00186848113000c357408580061b92041c0030d79020600186fa80ef000c367407380061002035c00311e501a6001876480cb000c48c405f8006212202dc0030ff1015e00188fc80a7000c39d404980061e6a023c0030e150116236804502da014a022c95f02d225b2021c003080900d601a8b11008601ca01ac03507e60f643764035808a083402282b505621cbc44180350112215c24e809b0c1a0e44431404591e20114158887a808b0ddc15a875109a20492021c2b504b21344588804303f201140078798808b0ad4588820d00870f341f78b0d078e07bc0578739117622641d782f900bd00ee00182dc80632e4401d803109e21cbc3a887490e720fbc106871c807700c4019c003064d00c600180310ece1d2c001871f17221cec25c84990562035a018c4f10e3a12ec0e882b10ec61194384803b0e1900be00782b6804f0214001c0270006109c017802700060f8c2a082b5039900be001814e804f000c0d080178756005a00dc90b08120acc2f187670066064c2e4853b0a022c3a001c00300d601a4032849b09720e5418c8441033a0ad41f182568007000c070805b0575000e0188b1b0942308417b83fd0006049c01384b90082016c5d8804304de0adc11d8335011e03d4176805904be015c03b8417005e006c36b404385560ac40214031893612e40138031056e0aac021c051075a08e2018c49b097209442398394804f126c25c82b507c60eb41d8844105d2009a001c49b094e0b64093841918420f8c2d783cd006e04dc02d82b700f6010c0188047008a2314460885d0006) (ReplayFast.packedGroup 3 0x1c15a8523048a00140058267015202f41dd81bd08e602c2005c005048a044410f81de800f068409b800a8003001c0018009026e0002004c00d00060024220802d08aa323400880150002315c00e830303960984132866b017a2d440074011800e0032004c00d000e000c00083d50236005400e800905ca072c17a80a90cd602f401e800f849e1382006c0c9050e005a003c0030432001a000c027001600241728001001e00440bb8179001a004c16d81de8027042c0888029137e0524011400d804e0004007801102ee05e4005801305b6042c08889bf018e00340a280228027002c00482e503bd00460058be9001e)) (q (ReplayFast.packedGroup 1 0xc0008009000e00dc002800b00220034132400b800a002405e800b001e004615080cb0049003e133800d867201cc115400b842a086c01040058012) (ReplayFast.packedGroup 0 0x46)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17069 : (runProg 6 (evenMask 217) (s17069,get4 s17069 0) p17069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u127 (R u120 (R u117 Z2834 117) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u31 := (R u95 Z1553 95)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have good : Claims4 f s17069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5423 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1064 117),(R Z7013 u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2397 u78 78) u106 106),Z3860⟩,⟨⟨(R u65 Z214 65),(R Z5561 u115 115),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1469 u31 31),Z7302,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2732 53),(R Z4754 u78 78)⟩,⟨⟨(R u4 Z557 4),(R Z5818 u115 115),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1827 4),(R (R Z7837 u104 104) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3351,Z4907⟩,⟨⟨Z733,(R Z6815 u111 111),Z733,Z733⟩,Z2157,Z3635,Z5107⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5457 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,Z7072,Z1117,Z1117⟩,Z2461,(R Z4004 u78 78)⟩,⟨⟨Z303,(R (R Z5667 u106 106) u115 115),Z303,Z303⟩,⟨(R u32 Z1515 32),(R (R Z7385 u104 104) u111 111),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u117 Z2784 117),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z603,Z6473,Z603,Z603⟩,(R u53 Z1885 53),Z3417,Z4967⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z6844,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,Z2254,Z3692,(R Z5173 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5492 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u95 Z1163 95),Z7163,(R u95 Z1163 95),(R u95 Z1163 95)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z4084 u106 106)⟩,⟨⟨(R u68 Z365 68),(R (R Z5708 u106 106) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z7476 u104 104) u111 111),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u57 Z2918 57),(R (R Z4840 u78 78) u107 107)⟩,⟨⟨Z655,Z6738,Z655,Z655⟩,Z1955,Z3472,Z5010⟩,⟨⟨Z917,Z6885,Z917,Z917⟩,Z2321,Z3735,Z5228⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5535,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u90 (R Z1335 u89 89) 90),Z7238,(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,(R Z2635 u59 59),(R Z4662 u124 124)⟩,⟨⟨Z462,(R (R Z5765 u106 106) u124 124),Z462,Z462⟩,⟨Z1741,Z7713,Z1741,Z1741⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4871 u78 78) u107 107) u115 115)⟩,⟨⟨Z671,Z6764,Z671,Z671⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3574,Z5045⟩,⟨⟨(R u68 Z1004 68),Z6935,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2358,Z3799,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5428 u91 91) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,(R Z7028 u111 111),Z1090,Z1090⟩,Z2402,Z3868⟩,⟨⟨Z243,(R Z5569 u124 124),Z243,Z243⟩,⟨(R u95 Z1475 95),Z7333,(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R u117 Z2741 117),(R Z4770 u78 78)⟩,⟨⟨(R u68 Z574 68),(R Z5830 u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1836 4),Z3357,(R Z4918 u124 124)⟩,⟨⟨(R u95 Z739 95),Z6824,(R u95 Z739 95),(R u95 Z739 95)⟩,Z2196,Z3644,Z5113⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5465 u91 91) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1124,Z7108,Z1124,Z1124⟩,Z2465,(R Z4020 u78 78)⟩,⟨⟨Z329,(R Z5673 u107 107),Z329,Z329⟩,⟨(R u90 Z1533 90),Z7418,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u117 Z2788 117),(R (R Z4806 u78 78) u91 91)⟩,⟨⟨Z619,Z6673,Z619,Z619⟩,(R u117 Z1907 117),Z3425,Z4971⟩,⟨⟨(R u65 Z840 65),(R Z6863 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2268,Z3712,(R Z5185 u115 115)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5506 u91 91) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1178 u119 119),Z7180,(R Z1178 u119 119),(R Z1178 u119 119)⟩,(R u57 (R u53 Z2525 53) 57),(R Z4112 u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z5729 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z7502,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u57 Z2928 57),(R Z4847 u78 78)⟩,⟨⟨Z659,(R Z6745 u111 111),Z659,Z659⟩,Z1968,Z3495,(R (R Z5018 u106 106) u124 124)⟩,⟨⟨(R Z964 u91 91),Z6902,(R Z964 u91 91),(R Z964 u91 91)⟩,(R (R Z2346 u105 105) u125 125),Z3741,Z5233⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5543 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z7250,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,(R Z2689 u56 56),(R Z4724 u124 124)⟩,⟨⟨Z512,(R Z5772 u106 106),Z512,Z512⟩,⟨Z1765,Z7749,Z1765,Z1765⟩,Z3204,(R Z4877 u78 78)⟩,⟨⟨Z706,Z6774,Z706,Z706⟩,(R Z2051 u56 56),Z3586,(R Z5058 u91 91)⟩,⟨⟨(R u68 Z1012 68),Z6942,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2362,Z3809,(R Z5287 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5445 u91 91) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R Z7050 u111 111),Z1104,Z1104⟩,Z2412,Z3876⟩,⟨⟨Z251,(R (R Z5578 u115 115) u124 124),Z251,Z251⟩,⟨Z1500,Z7349,Z1500,Z1500⟩,(R u53 Z2759 53),(R (R Z4775 u78 78) u107 107)⟩,⟨⟨(R u68 Z583 68),(R (R Z5844 u115 115) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u68 Z1853 68),Z3376,(R Z4952 u91 91)⟩,⟨⟨(R u32 Z761 32),Z6831,(R u32 Z761 32),(R u32 Z761 32)⟩,(R Z2212 u59 59),Z3672,(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5474 u91 91) u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z7124,Z1129,Z1129⟩,(R u64 Z2470 64),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z334,(R Z5682 u115 115),Z334,Z334⟩,⟨(R u127 (R u95 Z1594 95) 127),Z7439,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R u53 Z2822 53),(R Z4815 u78 78)⟩,⟨⟨Z644,Z6726,Z644,Z644⟩,(R u117 Z1914 117),Z3441,Z4977⟩,⟨⟨(R Z885 u26 26),(R Z6869 u104 104),(R Z885 u26 26),(R Z885 u26 26)⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3721,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5524,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u120 Z1215 120),Z7192,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2585,(R Z4384 u106 106)⟩,⟨⟨(R u1 Z398 1),(R Z5750 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),Z7633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2952 57),(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨Z663,Z6753,Z663,Z663⟩,Z1977,Z3530,(R (R Z5026 u107 107) u124 124)⟩,⟨⟨(R u4 Z973 4),Z6912,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2350,Z3780,Z5256⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5549 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z7284 u111 111),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u120 Z2705 120),(R Z4739 u78 78)⟩,⟨⟨(R Z540 u91 91),(R (R Z5793 u107 107) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1790,(R Z7797 u104 104),Z1790,Z1790⟩,(R u64 (R u32 Z3277 32) 64),(R (R Z4884 u78 78) u115 115)⟩,⟨⟨Z712,Z6782,Z712,Z712⟩,(R Z2055 u56 56),Z3594,Z5071⟩,⟨⟨Z1018,(R Z6968 u111 111),Z1018,Z1018⟩,Z2366,Z3835,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5452 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z7063,Z1110,Z1110⟩,Z2454,(R Z3976 u78 78)⟩,⟨⟨Z281,(R Z5660 u124 124),Z281,Z281⟩,⟨Z1508,(R Z7359 u111 111),Z1508,Z1508⟩,(R u120 (R u117 Z2780 117) 120),(R (R Z4779 u78 78) u115 115)⟩,⟨⟨(R u68 Z590 68),(R (R Z5866 u115 115) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1864 68),Z3386,(R Z4958 u91 91)⟩,⟨⟨Z791,Z6835,Z791,Z791⟩,Z2243,Z3686,(R (R Z5162 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5483 u91 91) u115 115),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,Z7154,Z1156,Z1156⟩,(R u64 Z2474 64),(R Z4064 u91 91)⟩,⟨⟨(R u4 Z347 4),Z5691,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1617 32),(R Z7450 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),(R (R Z4821 u78 78) u115 115)⟩,⟨⟨(R Z649 u78 78),Z6732,(R Z649 u78 78),(R Z649 u78 78)⟩,Z1937,Z3465,(R Z4999 u124 124)⟩,⟨⟨(R u90 Z899 90),(R Z6875 u111 111),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2316,Z3727,Z5224⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5530,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1248 57),Z7198,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2610 u113 113) u122 122),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5756 u106 106) u107 107) u115 115),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1729,Z7647,Z1729,Z1729⟩,(R u64 Z3071 64),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨Z667,(R Z6758 u104 104),Z667,Z667⟩,Z1995,Z3539,Z5034⟩,⟨⟨(R u4 Z987 4),Z6922,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2354,Z3789,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5554 u107 107) u115 115),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1403,Z7297,Z1403,Z1403⟩,(R u53 Z2724 53),(R Z4744 u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z5805 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7824 u111 111),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3331,(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨⟨Z720,Z6789,Z720,Z720⟩,(R u57 Z2095 57),Z3617,(R (R Z5099 u91 91) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R Z6989 u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2377,Z3841,(R Z5310 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5424 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),Z7018,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2398 u78 78),Z3861⟩,⟨⟨(R u65 Z218 65),(R Z5563 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1470 u31 31),Z7303,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2735 53),(R Z4761 u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z5820 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1828 4),Z3352,(R Z4911 u106 106)⟩,⟨⟨(R u95 Z734 95),Z6818,(R u95 Z734 95),(R u95 Z734 95)⟩,Z2159,Z3637,Z5108⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5461 u91 91) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z7077,Z1118,Z1118⟩,(R u64 Z2462 64),(R Z4008 u78 78)⟩,⟨⟨Z304,(R (R Z5669 u106 106) u124 124),Z304,Z304⟩,⟨(R u32 Z1516 32),Z7388,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u117 Z2785 117),(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨Z609,Z6513,Z609,Z609⟩,(R u117 Z1900 117),Z3420,Z4968⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z6845 u111 111),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,Z2264,Z3696,(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5497 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u95 Z1166 95),(R Z7167 u111 111),(R u95 Z1166 95),(R u95 Z1166 95)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4088 u107 107)⟩,⟨⟨(R u68 Z366 68),(R Z5709 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7479,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u57 Z2925 57),(R Z4841 u78 78)⟩,⟨⟨Z656,(R Z6742 u104 104),Z656,Z656⟩,Z1957,Z3475,(R (R Z5012 u106 106) u107 107)⟩,⟨⟨Z922,Z6897,Z922,Z922⟩,Z2330,Z3737,Z5229⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5539 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z7241,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,(R Z2639 u59 59),(R Z4664 u124 124)⟩,⟨⟨(R Z464 u26 26),(R Z5766 u106 106),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1760 u106 106),(R Z7715 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨Z672,Z6767,Z672,Z672⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3575,(R (R Z5048 u115 115) u124 124)⟩,⟨⟨(R u68 Z1006 68),Z6936,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2359,Z3801,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5429 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1098,(R Z7031 u111 111),Z1098,Z1098⟩,Z2405,Z3873⟩,⟨⟨Z248,Z5570,Z248,Z248⟩,⟨(R u95 Z1476 95),Z7339,(R u95 Z1476 95),(R u95 Z1476 95)⟩,(R u117 Z2751 117),(R Z4772 u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z5835 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1837 4),Z3359,Z4919⟩,⟨⟨(R u95 Z745 95),Z6825,(R u95 Z745 95),(R u95 Z745 95)⟩,Z2198,Z3645,(R Z5128 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5466 u91 91) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1125,Z7114,Z1125,Z1125⟩,(R u64 Z2466 64),(R (R Z4029 u78 78) u115 115)⟩,⟨⟨Z330,(R (R Z5677 u107 107) u124 124),Z330,Z330⟩,⟨Z1535,Z7424,Z1535,Z1535⟩,(R u117 Z2789 117),(R (R Z4807 u78 78) u91 91)⟩,⟨⟨Z620,(R Z6677 u111 111),Z620,Z620⟩,(R u117 Z1909 117),Z3427,Z4972⟩,⟨⟨(R u65 Z849 65),Z6864,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3713,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5521,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,Z7184,Z1182,Z1182⟩,Z2560,Z4116⟩,⟨⟨Z387,(R Z5735 u124 124),Z387,Z387⟩,⟨Z1659,Z7568,Z1659,Z1659⟩,(R (R u57 Z2929 57) u59 59),(R (R Z4849 u78 78) u106 106)⟩,⟨⟨Z660,Z6748,Z660,Z660⟩,Z1969,Z3506,(R Z5019 u106 106)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z6906,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3756,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5544 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1349,Z7252,Z1349,Z1349⟩,(R Z2691 u56 56),(R Z4734 u78 78)⟩,⟨⟨Z514,(R (R Z5781 u106 106) u115 115),Z514,Z514⟩,⟨Z1782,(R Z7751 u111 111),Z1782,Z1782⟩,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4878 u78 78) u115 115)⟩,⟨⟨Z707,Z6775,Z707,Z707⟩,Z2052,Z3589,Z5065⟩,⟨⟨(R u68 Z1013 68),(R Z6943 u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2363,Z3823,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5446 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z7053,Z1105,Z1105⟩,Z2414,Z3878⟩,⟨⟨(R Z275 u78 78),(R Z5579 u115 115),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1502 32),(R Z7350 u111 111),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u53 Z2761 53),(R Z4776 u78 78)⟩,⟨⟨(R u68 Z586 68),(R Z5845 u115 115),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1854 68),Z3382,(R Z4954 u91 91)⟩,⟨⟨(R u32 Z768 32),Z6832,(R u32 Z768 32),(R u32 Z768 32)⟩,(R Z2213 u59 59),Z3675,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5478 u91 91) u107 107) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1151 u31 31),(R Z7125 u111 111),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u64 Z2471 64),(R Z4044 u78 78)⟩,⟨⟨(R u4 Z340 4),Z5685,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z7441 u111 111),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R Z646 u78 78),Z6727,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u117 Z1917 117),Z3456,(R Z4992 u106 106)⟩,⟨⟨(R Z888 u26 26),(R Z6870 u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,(R (R Z2293 u107 107) u124 124),Z3722,(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5525,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u120 Z1221 120),Z7194,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2602,(R Z4401 u115 115)⟩,⟨⟨(R u65 Z415 65),(R (R Z5753 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),Z7644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2954 57),(R (R Z4860 u78 78) u106 106)⟩,⟨⟨Z664,Z6754,Z664,Z664⟩,Z1982,Z3531,(R Z5027 u107 107)⟩,⟨⟨(R u4 Z978 4),Z6913,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2351,Z3782,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5551 u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z7287 u111 111),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5794 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1813 u107 107),(R Z7800 u111 111),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u64 (R u32 Z3280 32) 64),(R (R Z4886 u78 78) u124 124)⟩,⟨⟨Z714,Z6783,Z714,Z714⟩,(R Z2056 u56 56),Z3595,(R (R Z5093 u91 91) u107 107)⟩,⟨⟨Z1023,Z6972,Z1023,Z1023⟩,Z2367,Z3837,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5454 u91 91) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z7064,Z1113,Z1113⟩,(R u64 Z2457 64),(R Z3980 u78 78)⟩,⟨⟨Z290,(R (R Z5663 u106 106) u107 107),Z290,Z290⟩,⟨Z1509,Z7379,Z1509,Z1509⟩,(R u120 (R u117 Z2781 117) 120),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u68 Z592 68),Z5985,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1865 u104 104),Z3412,(R Z4959 u91 91)⟩,⟨⟨Z793,(R Z6836 u111 111),Z793,Z793⟩,Z2245,Z3689,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5485 u91 91) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u95 Z1157 95),(R Z7155 u111 111),(R u95 Z1157 95),(R u95 Z1157 95)⟩,Z2493,Z4068⟩,⟨⟨(R u4 Z352 4),(R (R Z5699 u115 115) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1618 32),(R Z7471 u111 111),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R Z650 u78 78),Z6733,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1939,Z3467,Z5000⟩,⟨⟨(R u90 Z901 90),Z6876,(R u90 Z901 90),(R u90 Z901 90)⟩,Z2318,Z3729,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5532 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u90 Z1326 90),(R Z7199 u111 111),(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨Z440,(R (R (R Z5758 u106 106) u107 107) u124 124),Z440,Z440⟩,⟨Z1734,Z7648,Z1734,Z1734⟩,Z3072,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨Z668,Z6759,Z668,Z668⟩,Z1998,Z3540,(R Z5039 u124 124)⟩,⟨⟨(R u4 Z990 4),Z6924,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2355,Z3791,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5556 u107 107) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1418 u26 26),Z7299,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u53 Z2725 53),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5808 u107 107) u115 115) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1818,(R Z7827 u111 111),Z1818,Z1818⟩,Z3337,(R (R Z4896 u78 78) u115 115)⟩,⟨⟨Z723,(R Z6790 u111 111),Z723,Z723⟩,Z2149,Z3620,(R Z5100 u91 91)⟩,⟨⟨(R u117 Z1053 117),(R Z6998 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2382,Z3854,(R Z5420 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5425 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),(R Z7019 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2399 u78 78) u106 106),Z3862⟩,⟨⟨(R u65 Z219 65),Z5564,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1471 u31 31),(R Z7304 u111 111),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2736 53),(R Z4766 u78 78)⟩,⟨⟨(R u4 Z561 4),Z5821,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1831 4),Z3353,Z4913⟩,⟨⟨Z736,Z6819,Z736,Z736⟩,Z2161,Z3641,(R Z5110 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5462 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1120,Z7078,Z1120,Z1120⟩,Z2463,(R (R Z4012 u78 78) u106 106)⟩,⟨⟨Z317,(R Z5670 u106 106),Z317,Z317⟩,⟨Z1520,(R Z7389 u111 111),Z1520,Z1520⟩,(R u117 Z2786 117),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨Z615,(R Z6521 u111 111),Z615,Z615⟩,(R u117 Z1903 117),Z3422,(R Z4969 u106 106)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z6857 u104 104),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2266,Z3707,Z5176⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5500 u91 91) u115 115) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u95 Z1169 95),Z7173,(R u95 Z1169 95),(R u95 Z1169 95)⟩,(R u57 (R u53 Z2518 53) 57),Z4092⟩,⟨⟨(R u68 Z371 68),(R (R Z5722 u107 107) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z7480 u111 111),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u57 Z2926 57),(R Z4842 u78 78)⟩,⟨⟨Z657,Z6743,Z657,Z657⟩,Z1959,Z3489,(R Z5013 u106 106)⟩,⟨⟨Z935,(R Z6898 u111 111),Z935,Z935⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3738,(R Z5230 u115 115)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5540,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z7243,(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,Z2666,Z4668⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5769 u106 106) u115 115),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1761,Z7723,Z1761,Z1761⟩,Z3158,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨Z676,Z6768,Z676,Z676⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3577,(R Z5049 u115 115)⟩,⟨⟨(R u68 Z1008 68),Z6938,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2360,Z3803,(R (R Z5282 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5443 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1100,Z7037,Z1100,Z1100⟩,Z2406,Z3874⟩,⟨⟨Z249,(R Z5572 u115 115),Z249,Z249⟩,⟨(R u95 Z1487 95),(R Z7340 u111 111),(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),(R Z4773 u78 78)⟩,⟨⟨(R u68 Z580 68),(R Z5840 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1838 4),Z3373,(R Z4934 u124 124)⟩,⟨⟨(R u95 Z748 95),(R Z6826 u111 111),(R u95 Z748 95),(R u95 Z748 95)⟩,Z2207,Z3647,Z5131⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5471 u91 91) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1126,(R Z7115 u111 111),Z1126,Z1126⟩,(R u64 Z2468 64),(R (R Z4031 u78 78) u115 115)⟩,⟨⟨Z332,(R Z5678 u107 107),Z332,Z332⟩,⟨(R u90 Z1544 90),Z7429,(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u53 Z2818 53),(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨Z621,Z6714,Z621,Z621⟩,(R u117 Z1911 117),Z3428,(R Z4974 u115 115)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6865,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z2290 u106 106) u107 107),Z3718,(R Z5211 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5522 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1184 32),(R Z7185 u111 111),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2576,Z4248⟩,⟨⟨(R u1 Z389 1),(R (R Z5744 u115 115) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z7590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2949 57),(R (R Z4856 u78 78) u124 124)⟩,⟨⟨Z661,Z6749,Z661,Z661⟩,Z1970,Z3527,(R Z5021 u107 107)⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z6907,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2348,Z3763,Z5250⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5546 u106 106) u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z7254 u111 111),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R Z2692 u56 56),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z515,(R Z5789 u107 107),Z515,Z515⟩,⟨Z1787,Z7759,Z1787,Z1787⟩,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4880 u78 78) u124 124)⟩,⟨⟨Z709,(R Z6776 u111 111),Z709,Z709⟩,(R Z2053 u56 56),Z3591,Z5066⟩,⟨⟨(R u68 Z1015 68),Z6964,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2364,Z3830,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5447 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z7057,Z1107,Z1107⟩,Z2416,Z3879⟩,⟨⟨(R Z276 u78 78),(R Z5584 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1503 32),Z7357,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u53 Z2762 53),(R Z4777 u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z5850 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1859 68),Z3384,(R Z4955 u91 91)⟩,⟨⟨(R u32 Z774 32),(R Z6833 u104 104),(R u32 Z774 32),(R u32 Z774 32)⟩,(R Z2215 u59 59),Z3682,(R Z5157 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5479 u91 91) u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1153 u31 31),Z7132,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2472,Z4052⟩,⟨⟨(R u4 Z341 4),(R Z5688 u115 115),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z7448,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4819 u78 78)⟩,⟨⟨(R Z647 u78 78),(R Z6728 u111 111),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1919,Z3458,Z4994⟩,⟨⟨(R u90 Z895 90),(R (R Z6871 u104 104) u111 111),(R u90 Z895 90),(R u90 Z895 90)⟩,(R (R Z2294 u106 106) u124 124),Z3725,(R (R Z5219 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5527 u115 115),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u120 Z1224 120),(R Z7196 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2607 u113 113) u122 122),(R Z4403 u115 115)⟩,⟨⟨(R u65 Z418 65),(R (R Z5754 u106 106) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z7645,Z1712,Z1712⟩,(R u64 Z3069 64),(R (R Z4861 u78 78) u106 106)⟩,⟨⟨Z665,Z6756,Z665,Z665⟩,Z1984,Z3536,Z5030⟩,⟨⟨(R u4 Z980 4),(R Z6914 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2352,Z3786,Z5266⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5552 u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1394,Z7295,Z1394,Z1394⟩,(R u53 Z2722 53),(R (R Z4742 u78 78) u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5799 u107 107) u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z7805 u104 104) u111 111),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u64 (R u32 Z3283 32) 64),(R Z4887 u78 78)⟩,⟨⟨Z716,(R Z6787 u104 104),Z716,Z716⟩,(R u57 Z2086 57),Z3596,(R Z5094 u91 91)⟩,⟨⟨(R u53 Z1027 53),(R Z6979 u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2368,Z3839,(R (R Z5304 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5455 u91 91) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z7065 u111 111),Z1115,Z1115⟩,Z2459,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z301,(R Z5664 u106 106),Z301,Z301⟩,⟨Z1510,(R Z7380 u111 111),Z1510,Z1510⟩,(R u120 (R u117 Z2782 117) 120),(R Z4782 u78 78)⟩,⟨⟨Z599,Z6009,Z599,Z599⟩,(R u53 Z1874 53),Z3413,(R (R Z4963 u91 91) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6842 u104 104),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2247,Z3690,Z5165⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5486 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,(R Z7159 u104 104),Z1158,Z1158⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z4076⟩,⟨⟨(R u4 Z353 4),(R Z5700 u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z7474 u104 104),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u57 Z2916 57),(R Z4824 u78 78)⟩,⟨⟨Z653,Z6736,Z653,Z653⟩,Z1948,Z3470,(R Z5002 u106 106)⟩,⟨⟨(R u90 Z908 90),(R Z6878 u111 111),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2319,Z3732,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5533 u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u90 Z1328 90),Z7228,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2623,(R (R Z4612 u107 107) u124 124)⟩,⟨⟨Z453,(R Z5761 u106 106),Z453,Z453⟩,⟨Z1735,(R Z7649 u111 111),Z1735,Z1735⟩,(R Z3076 u59 59),(R (R Z4868 u78 78) u107 107)⟩,⟨⟨Z669,Z6760,Z669,Z669⟩,Z2003,Z3542,Z5040⟩,⟨⟨(R u68 Z999 68),Z6928,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2356,Z3792,(R (R Z5274 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5557 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7300,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u53 Z2728 53),(R Z4749 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z5809 u107 107) u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1822 4),(R Z7833 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3339,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R Z728 u31 31),(R Z6812 u104 104),(R Z728 u31 31),(R Z728 u31 31)⟩,Z2151,Z3632,Z5104⟩,⟨⟨(R u117 Z1056 117),Z7009,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2388,Z3858,(R (R Z5421 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5426 u91 91) u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1076,(R Z7023 u104 104),Z1076,Z1076⟩,(R (R Z2400 u78 78) u106 106),Z3866⟩,⟨⟨Z228,(R Z5567 u115 115),Z228,Z228⟩,⟨(R Z1473 u31 31),Z7316,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u117 Z2740 117),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u4 Z566 4),(R (R Z5829 u115 115) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1833 4),Z3355,Z4914⟩,⟨⟨(R u95 Z737 95),(R Z6823 u104 104),(R u95 Z737 95),(R u95 Z737 95)⟩,Z2194,Z3642,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R Z7079 u111 111),Z1122,Z1122⟩,(R u64 Z2464 64),(R (R Z4016 u78 78) u107 107)⟩,⟨⟨Z328,(R Z5672 u107 107),Z328,Z328⟩,⟨(R u90 Z1531 90),(R Z7392 u111 111),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u117 Z2787 117),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨Z618,Z6549,Z618,Z618⟩,(R u117 Z1905 117),Z3424,(R Z4970 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6860 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2267,Z3710,(R (R Z5184 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5501 u91 91) u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u95 Z1172 95),Z7178,(R u95 Z1172 95),(R u95 Z1172 95)⟩,(R u57 (R u53 Z2524 53) 57),(R Z4104 u115 115)⟩,⟨⟨(R u68 Z372 68),(R Z5723 u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z7483 u111 111),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u57 Z2927 57),(R (R Z4844 u78 78) u115 115)⟩,⟨⟨Z658,Z6744,Z658,Z658⟩,Z1967,Z3493,(R Z5014 u106 106)⟩,⟨⟨Z940,Z6901,Z940,Z940⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3739,(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5542 u106 106) u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z7245 u111 111),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,Z2668,(R Z4704 u115 115)⟩,⟨⟨Z493,(R (R Z5771 u106 106) u124 124),Z493,Z493⟩,⟨(R Z1762 u106 106),(R Z7724 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3183,(R Z4876 u78 78)⟩,⟨⟨Z705,Z6769,Z705,Z705⟩,Z2032,Z3579,(R Z5054 u124 124)⟩,⟨⟨(R u68 Z1010 68),Z6941,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2361,Z3806,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5444 u91 91) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z7049,Z1103,Z1103⟩,Z2408,Z3875⟩,⟨⟨Z250,Z5575,Z250,Z250⟩,⟨(R (R Z1498 u89 89) u125 125),Z7343,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2758 53),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u68 Z581 68),Z5841,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1848 68),Z3375,Z4935⟩,⟨⟨(R Z753 u111 111),Z6829,(R Z753 u111 111),(R Z753 u111 111)⟩,(R Z2210 u59 59),Z3651,(R (R Z5148 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5473 u91 91) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1127,Z7118,Z1127,Z1127⟩,Z2469,(R (R Z4032 u78 78) u115 115)⟩,⟨⟨Z333,Z5680,Z333,Z333⟩,⟨(R (R Z1550 u78 78) u96 96),Z7434,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2819 53),(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z641,Z6720,Z641,Z641⟩,(R u117 Z1913 117),Z3430,(R Z4976 u124 124)⟩,⟨⟨Z864,(R Z6866 u111 111),Z864,Z864⟩,(R (R (R Z2291 u106 106) u107 107) u124 124),Z3719,(R (R Z5212 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5523 u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u120 Z1212 120),Z7191,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2581,(R Z4364 u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z5745 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R Z7615 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2951 57),(R Z4857 u78 78)⟩,⟨⟨Z662,Z6752,Z662,Z662⟩,(R Z1973 u104 104),Z3528,(R Z5022 u107 107)⟩,⟨⟨Z970,Z6909,Z970,Z970⟩,Z2349,Z3776,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5548 u106 106) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z7275 u111 111),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u120 Z2704 120),(R Z4737 u78 78)⟩,⟨⟨Z517,(R (R Z5791 u107 107) u115 115),Z517,Z517⟩,⟨Z1788,(R Z7760 u111 111),Z1788,Z1788⟩,(R (R Z3208 u125 125) u128 128),(R Z4881 u78 78)⟩,⟨⟨Z710,Z6781,Z710,Z710⟩,(R Z2054 u56 56),Z3593,(R Z5070 u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z6965 u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2365,Z3833,(R Z5295 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5451 u91 91) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z7058,Z1108,Z1108⟩,Z2419,Z3881⟩,⟨⟨(R Z280 u78 78),(R Z5653 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1504 32),Z7358,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2763 53),(R Z4778 u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z5855 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1860 68),Z3385,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z780,Z6834,Z780,Z780⟩,Z2242,Z3684,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5481 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1155 u31 31),Z7133,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u64 Z2473 64),Z4056⟩,⟨⟨(R u4 Z345 4),(R Z5690 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u95 (R Z1600 u91 91) 95) u96 96),Z7449,(R (R u95 (R Z1600 u91 91) 95) u96 96),(R (R u95 (R Z1600 u91 91) 95) u96 96)⟩,(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z4820 u78 78)⟩,⟨⟨(R Z648 u78 78),Z6731,(R Z648 u78 78),(R Z648 u78 78)⟩,Z1924,Z3462,Z4995⟩,⟨⟨Z897,Z6874,Z897,Z897⟩,Z2299,Z3726,(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5529 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1229 u96 96),Z7197,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2608 u113 113) u122 122),Z4548⟩,⟨⟨(R u65 Z424 65),(R (R Z5755 u106 106) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,(R Z7646 u104 104),Z1723,Z1723⟩,(R u64 Z3070 64),(R (R (R Z4863 u78 78) u106 106) u115 115)⟩,⟨⟨Z666,Z6757,Z666,Z666⟩,Z1986,Z3538,(R Z5033 u124 124)⟩,⟨⟨(R u4 Z986 4),Z6917,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2353,Z3787,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5553 u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1401 32),Z7296,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u53 Z2723 53),(R Z4743 u78 78)⟩,⟨⟨Z546,(R Z5800 u107 107),Z546,Z546⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7819 u104 104),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3319,(R Z4892 u78 78)⟩,⟨⟨Z718,Z6788,Z718,Z718⟩,(R u57 Z2089 57),Z3613,(R Z5095 u91 91)⟩,⟨⟨(R u53 Z1032 53),Z6982,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2376,Z3840,(R Z5305 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5456 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z7071,Z1116,Z1116⟩,(R u64 Z2460 64),(R Z3996 u78 78)⟩,⟨⟨Z302,(R Z5665 u106 106),Z302,Z302⟩,⟨(R u32 Z1514 32),(R Z7384 u104 104),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u120 (R u117 Z2783 117) 120),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z602,Z6233,Z602,Z602⟩,(R u53 Z1879 53),Z3415,(R Z4964 u91 91)⟩,⟨⟨(R Z806 u78 78),Z6843,(R Z806 u78 78),(R Z806 u78 78)⟩,Z2248,Z3691,(R Z5167 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5491 u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u95 Z1160 95),(R (R Z7160 u104 104) u111 111),(R u95 Z1160 95),(R u95 Z1160 95)⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z4080⟩,⟨⟨(R u68 Z361 68),(R Z5705 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z7475 u104 104),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u57 Z2917 57),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨Z654,Z6737,Z654,Z654⟩,Z1949,Z3471,(R Z5009 u124 124)⟩,⟨⟨Z913,Z6884,Z913,Z913⟩,Z2320,Z3733,Z5227⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5534,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u90 Z1331 90),(R Z7235 u111 111),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R Z2634 u59 59),(R Z4616 u107 107)⟩,⟨⟨(R Z461 u26 26),(R (R Z5763 u106 106) u115 115),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1738,Z7650,Z1738,Z1738⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4869 u78 78) u107 107)⟩,⟨⟨Z670,(R Z6761 u111 111),Z670,Z670⟩,Z2016,Z3543,(R Z5044 u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z6929 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2357,Z3794,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5559,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1447,(R Z7301 u104 104),Z1447,Z1447⟩,(R u53 Z2731 53),(R Z4751 u78 78)⟩,⟨⟨(R u4 Z555 4),(R (R Z5814 u107 107) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1825 4),(R (R Z7834 u104 104) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3341,(R Z4906 u91 91)⟩,⟨⟨(R Z730 u31 31),Z6813,(R Z730 u31 31),(R Z730 u31 31)⟩,Z2154,Z3633,(R Z5106 u107 107)⟩,⟨⟨(R u117 Z1058 117),(R Z7010 u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2396 u78 78) u106 106),Z3859,(R (R Z5422 u91 91) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17069 ok17069)
