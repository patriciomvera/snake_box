import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s44618 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389566549) (lf 8191246163922941165590) (lf 155653)) (node (lf 86441664369572064459407374) (lf 3506539) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 8486529193584326639668) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061472918) (lf 1022421579755667488) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1138699) (lf 114852565098911132447113276) (lf 8560226089090658467876) (lf 1138699)) (node (lf 8412490009117514285188) (lf 981883683739484212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1144034160575987788) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 1130525564877914172) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812127763) (lf 3277083) (lf 8191345275000580702288) (lf 1812127763)) (node (lf 130303739076749) (lf 15301910628) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 9371972930014716657754) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 8191147079233580695564) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10404368998033136959498) (lf 3375437) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11363716799950764785700) (lf 8855256905078282829868) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8043744303020015894674) (lf 1022424877082640398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211023) (lf 8191029990041315360788) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1204363) (lf 8523817079) (lf 8191147086930162090010) (lf 1204363)) (node (lf 122606218043535) (lf 3473785) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548461) (lf 8412670160794827784246) (lf 1548461) (lf 1548461)) (node (lf 136354006220952) (lf 1022421580024102948) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 42334217707533) (lf 9408965512754617893054) (lf 7674737344151785357360) (lf 42334217707533)) (node (lf 1384489) (lf 1080963975053443126) (lf 1384489) (lf 1384489)) (node (lf 125357547602052) (lf 1144052852273938508) (lf 125357547602052) (lf 125357547602052)) (node (lf 811075) (lf 1130524465903140932) (lf 811075) (lf 811075))) (node (node (lf 10182981059645083369476) (lf 3211559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040386703) (lf 1035953267681312868) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117024664621449384) (lf 6493929531958414721038) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 12684894363) (lf 3424597) (lf 12684894363) (lf 12684894363)) (node (lf 34638307680295) (lf 9371900847131911159852) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 1022420479438716948) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 7969840197942238478356) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 122887) (lf 17114783927) (lf 8191147090228696973344) (lf 122887)) (node (lf 10805829785) (lf 3539327) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 1144016568389828666) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 1022425978204897318) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 10671497359) (lf 3178761) (lf 8560172059089269456956) (lf 10671497359)) (node (lf 1908905) (lf 1089612) (lf 1908905) (lf 1908905)) (node (lf 963883583311200390) (lf 119860995244116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307497435301) (lf 1130524467245318232) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 7822194193255813709854) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1022398488668962828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941707) (lf 8117288046444081840142) (lf 1941707) (lf 1941707))) (node (node (lf 14832607381) (lf 3440987) (lf 14832607381) (lf 14832607381)) (node (lf 105015642841255) (lf 9372062976718496792620) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1022413882503069718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 7010456384819777716246) (lf 958547) (lf 958547)))) (node (node (node (lf 598033) (lf 16712016089) (lf 8560289137286418513952) (lf 598033)) (node (lf 1351717) (lf 94566926090284) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 8486529196882861523002) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 1044959919931719728) (lf 16980353237) (lf 16980353237))) (node (node (lf 5436088337) (lf 3293455) (lf 8117504245614475083838) (lf 5436088337)) (node (lf 26941055131661) (lf 14228185172) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107537483) (lf 125358687682646) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 7674512144379207122956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5972959257) (lf 3350935) (lf 5972959257) (lf 5972959257)) (node (lf 3959873587) (lf 119857371365406) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1130522263121756172) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 8117423154432903200782) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636831121423) (lf 3359079) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 1022420479841370138) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 8191147084731138834454) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 286731) (lf 7852433461) (lf 8117540252421261557782) (lf 286731)) (node (lf 88521357582479) (lf 3482023) (lf 88521357582479) (lf 88521357582479)) (node (lf 1423205656064065580) (lf 9371981916323250487348) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12691900403601495457864) (lf 1022431475360464928) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 1812062219) (lf 1139548161054572732) (lf 7305766428382346068006) (lf 1812062219)) (node (lf 1368103) (lf 1026919680147488820) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 16643981388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 1022431477373730878) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161191059) (lf 3211553) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 16107217008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 136354743648356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835916005) (lf 8117414146134136815628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14698143899) (lf 3359055) (lf 14698143899) (lf 14698143899)) (node (lf 12685058227) (lf 102266124582956) (lf 12685058227) (lf 12685058227)) (node (lf 48933972369429) (lf 1130522263255973902) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194343) (lf 8191075026037589147668) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597587) (lf 8523800679) (lf 7969849208440028119066) (lf 1597587)) (node (lf 8191075032088930599054) (lf 3391869) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 125356540198966) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398278171) (lf 1022425978070679588) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 9887797121270128132100) (lf 8389599345) (lf 8560226095687728234544) (lf 9887797121270128132100)) (node (lf 3288670245) (lf 1144014369836744758) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 9298122896727891165262) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1022435875957178438) (lf 1859779) (lf 1859779))) (node (node (lf 14295408787) (lf 3326247) (lf 14295408787) (lf 14295408787)) (node (lf 1071953479747289230) (lf 1144039658738401380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945543) (lf 9371981942711529554020) (lf 122609573945543) (lf 122609573945543)) (node (lf 892971) (lf 8117243010447808053262) (lf 892971) (lf 892971))) (node (node (lf 14832328853) (lf 3408215) (lf 14832328853) (lf 14832328853)) (node (lf 11437512784544503578662) (lf 9371927868729675431980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 1022425976996937748) (lf 117112149942421) (lf 117112149942421)) (node (lf 7583965233) (lf 8191210134026410508308) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1171591) (lf 9372063017957162926262) (lf 8117414157129253093408) (lf 1171591)) (node (lf 1319065) (lf 86870344695838) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 8412670162993851039802) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 1044959919260631078) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 113810124955787) (lf 3293449) (lf 8117504244514963456060) (lf 113810124955787)) (node (lf 3959775267) (lf 139646433067013) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 126458065109076) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 1022439175968505948) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 118209782210711) (lf 3522871) (lf 118209782210711) (lf 118209782210711)) (node (lf 1974449) (lf 102265185058846) (lf 1974449) (lf 1974449)) (node (lf 1712209) (lf 1130491476795719692) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 6936714440123032567822) (lf 1958091) (lf 1958091))) (node (node (lf 990895282853200020) (lf 3277149) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1499305) (lf 100067638165556) (lf 1499305) (lf 1499305)) (node (lf 48934106587159) (lf 1022424877619511318) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 6493974572352735019030) (lf 974931) (lf 974931)))) (node (node (node (lf 79791760605869320014184452) (lf 1040507) (lf 7010609514903689986084) (lf 79791760605869320014184452)) (node (lf 55528894341157) (lf 11543085063) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564849) (lf 9372080998813587701818) (lf 1564849) (lf 1564849)) (node (lf 69825364451415) (lf 1130511271226540092) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11879456911) (lf 3227925) (lf 8191327250706466537534) (lf 11879456911)) (node (lf 33538393350181) (lf 1080980467727859796) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 138552827412566) (lf 14698537163) (lf 14698537163)) (node (lf 8781695141208057757862) (lf 8191029985643268849676) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14563877015) (lf 3178821) (lf 14563877015) (lf 14563877015)) (node (lf 12148170899) (lf 136350046027806) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 1044959917515800588) (lf 5839151171) (lf 5839151171)) (node (lf 8389501005) (lf 8191246159524894654478) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636696870935) (lf 3506535) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 8412670159695316156468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 1022438072027676698) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 7305757412386998288406) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1138821) (lf 16712114357) (lf 6493974574551758274586) (lf 1138821)) (node (lf 122606352326799) (lf 3473779) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980091067) (lf 837769591349788726) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601361141784) (lf 1022439171941974048) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 13624254603) (lf 8523800639) (lf 7231970450385677025328) (lf 13624254603)) (node (lf 10847144912192706764806) (lf 1144013270325116980) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 55530505183301) (lf 1080989262411497548) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699514015) (lf 999903577525436478) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 12013756563) (lf 3326241) (lf 12013756563) (lf 12013756563)) (node (lf 12819243175) (lf 16643981319) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806791) (lf 136354877866086) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905372803301) (lf 8560226075896518934540) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14698111115) (lf 3490127) (lf 14698111115) (lf 14698111115)) (node (lf 99517816152213) (lf 954857684640301100) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076869) (lf 675621314609987604) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718439) (lf 8191093040436098662420) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 172037) (lf 7986798647) (lf 8191327230915257237530) (lf 172037)) (node (lf 8191210140077751713934) (lf 3506557) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 138550679928886) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608357357961290) (lf 1022438072698765348) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 11611021453) (lf 3195139) (lf 7674701321951836094524) (lf 11611021453)) (node (lf 11879653543) (lf 1026922978548154426) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 131955220676686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1130525565549002822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1237015) (lf 3522861) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 1144040758115811430) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 9150666050922397696102) (lf 131405666967695) (lf 131405666967695)) (node (lf 909355) (lf 6493947546356924235790) (lf 909355) (lf 909355))) (node (node (lf 10805747853) (lf 3178841) (lf 10805747853) (lf 10805747853)) (node (lf 12282388647) (lf 136350985551916) (lf 12282388647) (lf 12282388647)) (node (lf 119311307415701) (lf 1022438071625023508) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 8191291198819703324692) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 139271) (lf 8121032793) (lf 8191210140623480274976) (lf 139271)) (node (lf 87650737709102135901454371) (lf 981871589245796382) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 51133398294605) (lf 1022424879364341808) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1140973581) (lf 3244301) (lf 8191327249606954909756) (lf 1140973581)) (node (lf 12550774955) (lf 981897977524863054) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 139652204838996) (lf 5436416069) (lf 5436416069)) (node (lf 65427989127207) (lf 5903597691702104670220) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7896026205551489900678) (lf 3473723) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686381) (lf 8486430102297896402974) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540187664) (lf 846753702403866636) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056395) (lf 7674638246268285353998) (lf 2056395) (lf 2056395))) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 1482921) (lf 7822257255745224917044) (lf 1482921) (lf 1482921)) (node (lf 48934106488855) (lf 1022438071759241238) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 8117288050842128351254) (lf 679987) (lf 679987)))) (node (node (node (lf 1384583) (lf 2089211) (lf 7231979450987862016036) (lf 1384583)) (node (lf 95119098552483) (lf 1080958477629521964) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548449) (lf 963886874261880908) (lf 1548449) (lf 1548449)) (node (lf 69825364451359) (lf 1022431477239513148) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14026940557) (lf 3162391) (lf 8117459212916736180292) (lf 14026940557)) (node (lf 90673421238059478307651620) (lf 14362402902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981897982089117834) (lf 9372081014206750490710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500755045) (lf 7969714092754625363980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1319065) (lf 3293509) (lf 1319065) (lf 1319065)) (node (lf 12550824099) (lf 9298185920734395400222) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1022405085873045518) (lf 14698586323) (lf 14698586323)) (node (lf 16980517101) (lf 8191327224318187470862) (lf 16980517101) (lf 16980517101))) (node (node (lf 52231030431771) (lf 3228009) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124557991190806554) (lf 9298140896832749518900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 8191201127926667378710) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1138823) (lf 16443547861) (lf 8191075029336124031002) (lf 1138823)) (node (lf 122606218076311) (lf 3375481) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091067) (lf 1080963973643862070) (lf 16980091067) (lf 16980091067)) (node (lf 136903762026649) (lf 1022413883442593828) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 11476885643) (lf 1148555360443678942) (lf 7674701315354766327856) (lf 11476885643)) (node (lf 15503515811) (lf 981884783251111990) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 1144040757645852748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144036915530023070) (lf 1022431477776384068) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819194023) (lf 17046741118) (lf 12819194023) (lf 12819194023)) (node (lf 52232104501263) (lf 138554572243056) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117024664621465828) (lf 8191020979543525720078) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 120407194820747) (lf 3260753) (lf 120407194820747) (lf 120407194820747)) (node (lf 16443154597) (lf 113261241024556) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 1022407285298987028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089199) (lf 8117360107336654782484) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1220741) (lf 16712130775) (lf 8191093047033168429088) (lf 1220741)) (node (lf 158331889238040) (lf 3408255) (lf 158331889238040) (lf 158331889238040)) (node (lf 1432179320012849182) (lf 9372026953419035902006) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 104576584825607806998102042) (lf 1022413883576811558) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370651179753903570950) (lf 3326211) (lf 8560145037491505184828) (lf 81605370651179753903570950)) (node (lf 1384613) (lf 1135009369739460666) (lf 1384613) (lf 1384613)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 1044949469739376720) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 84023517546404981246148614) (lf 3309873) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1369155862660481040) (lf 1135043454599921784) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 122609439662223) (lf 9372063014101892137072) (lf 122609439662223) (lf 122609439662223)) (node (lf 109412288176133264657432618) (lf 6493974567954688507918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832377997) (lf 3293529) (lf 14832377997) (lf 14832377997)) (node (lf 16577454263) (lf 9298194935630231552044) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406084) (lf 1022401787874983958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 8560289130689348747284) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 335877) (lf 16712130777) (lf 8560226086891635212320) (lf 335877)) (node (lf 11476983971) (lf 1080950781048127518) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 1567303803656110156) (lf 1130522265537675312) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 2214731789) (lf 3162383) (lf 7674737351848366751806) (lf 2214731789)) (node (lf 1400971) (lf 1117005966346223694) (lf 1400971) (lf 1400971)) (node (lf 7047094345) (lf 9298276022413756923988) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 8117206980551277395980) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214797335) (lf 3277117) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 8412670147600688250910) (lf 1466419) (lf 1466419)) (node (lf 14027440272) (lf 1130511268005314572) (lf 14027440272) (lf 14027440272)) (node (lf 1941613) (lf 8560081961807954444302) (lf 1941613) (lf 1941613))) (node (node (lf 52229017165851) (lf 3424613) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711590041) (lf 927840484519936052) (lf 16711590041) (lf 16711590041)) (node (lf 103367511432038939215151174) (lf 1022407285701640218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 8191093041535610290198) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1253521) (lf 8389566573) (lf 8117450188125295378468) (lf 1253521)) (node (lf 125906229436579) (lf 837768495663366196) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 14362001484) (lf 4765294659) (lf 4765294659)) (node (lf 69825364353055) (lf 990895278759051324) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7674638256168252850316) (lf 3293463) (lf 8560226107782356140102) (lf 7674638256168252850316)) (node (lf 103915728511141) (lf 14630838362) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 136354072559706) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642341) (lf 8191093036038052151308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 8412526040109193527340) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 16980484269) (lf 5903633724897170210836) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030431759) (lf 3359083) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150619963546) (lf 131953475846196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571270) (lf 1130500274231050272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 8117423158830949711894) (lf 8121131109) (lf 8121131109)))))) (node (node (node (node (node (lf 548869) (lf 8389566517) (lf 8117504223624242528278) (lf 548869)) (node (lf 88521357615255) (lf 3539307) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 9298185932829023305780) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798001593970114710) (lf 1022424878290599968) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1006739467) (lf 139104664527069) (lf 7010609516003201613862) (lf 1006739467)) (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 15301640268) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1044938474623098940) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10134659219) (lf 3490079) (lf 8560280156475442823248) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 15301927012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 9372081016405773746266) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487591464) (lf 8560081960708442816524) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671579283) (lf 3440973) (lf 10671579283) (lf 10671579283)) (node (lf 11363716799950764785684) (lf 9297978762848117375020) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1022425976594284558) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 8559964871516177481748) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1335435) (lf 8121147495) (lf 8560081968405024210970) (lf 1335435)) (node (lf 122608365592727) (lf 3187075) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091053) (lf 117659958689846) (lf 16980091053) (lf 16980091053)) (node (lf 136354006204568) (lf 1130507971080994852) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 9887652990688889487364) (lf 8523849849) (lf 8560181059691454447664) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 1080963975187660854) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276495052932) (lf 116562057658446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811043) (lf 1022439174357893188) (lf 811043) (lf 811043))) (node (node (lf 10182981059645284720644) (lf 3227943) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16040583311) (lf 1080989263820882020) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300615) (lf 8855473108646722584676) (lf 114912858300615) (lf 114912858300615)) (node (lf 909421) (lf 6936651389728249266190) (lf 909421) (lf 909421))) (node (node (lf 14832378011) (lf 3473749) (lf 14832378011) (lf 14832378011)) (node (lf 34638307680279) (lf 117659287601196) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 1130506870495608852) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161873) (lf 8191201126827155750932) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 188423) (lf 16577781975) (lf 8560081971703559094304) (lf 188423)) (node (lf 10805829777) (lf 3309953) (lf 10805829777) (lf 10805829777)) (node (lf 17114325179) (lf 113262180548666) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 1022431475763118118) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 113810124972175) (lf 3211529) (lf 7674737350748855124028) (lf 113810124972175)) (node (lf 1400875) (lf 1105996) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 8412697198885266473044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041039229124) (lf 999917871176597592) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 100615985488019) (lf 3408183) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 94568603549726) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 1022399588180606988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941675) (lf 8191075022739054264334) (lf 1941675) (lf 1941675))) (node (node (lf 14832607373) (lf 3473755) (lf 14832607373) (lf 14832607373)) (node (lf 9076653868811560468630) (lf 9372080991117006307372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 846759199962005526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958515) (lf 8117261029244364079126) (lf 958515) (lf 958515)))) (node (node (node (lf 335897) (lf 1121531563521933528) (lf 7010555471708161441828) (lf 335897)) (node (lf 55528894275619) (lf 954857687928700972) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325151) (lf 9371972912422530613306) (lf 17114325151) (lf 17114325151)) (node (lf 138553297944788) (lf 855787289937690684) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 5436219409) (lf 3326223) (lf 8191291221909447508030) (lf 5436219409)) (node (lf 33538124898341) (lf 1026937272199315540) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107553867) (lf 126458199326806) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 8559955859918876213260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10268893333) (lf 3547567) (lf 10268893333) (lf 10268893333)) (node (lf 12282405043) (lf 125354929586206) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1022438071088152588) (lf 5839167571) (lf 5839167571)) (node (lf 8389501029) (lf 8191210130727875624974) (lf 8389501029) (lf 8389501029))) (node (node (lf 52229017165839) (lf 3408231) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638710399027) (lf 9371873829932193398836) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610110881991) (lf 1022424877887946778) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 8560081966206000955414) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 286739) (lf 16980582645) (lf 8191327228716233981974) (lf 286739)) (node (lf 105014166282391) (lf 3359091) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107381) (lf 9372026952319524274228) (lf 12685107381) (lf 12685107381)) (node (lf 12691760790363645214744) (lf 1022435873407041568) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9597722763) (lf 1139548160517701820) (lf 7674701309857208188966) (lf 9597722763)) (node (lf 10846928731713944436742) (lf 1080962875541815348) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1613893) (lf 16912449612) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 972881979761164350) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 16107233392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 138553766936676) (lf 1695823) (lf 1695823)) (node (lf 128108608659625) (lf 8191201122429109239820) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12550627475) (lf 3408207) (lf 12550627475) (lf 12550627475)) (node (lf 12148170917) (lf 8412553061706957799468) (lf 12148170917) (lf 12148170917)) (node (lf 51132995625029) (lf 1022438071222370318) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114734831) (lf 8560009907512451268628) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1597603) (lf 8523800663) (lf 8191210137324945391642) (lf 1597603)) (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091061) (lf 126456051843126) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 1022431475628900388) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 9887797121270329483268) (lf 211114689265784) (lf 8560280138883256778800) (lf 9887797121270329483268)) (node (lf 7046766629) (lf 954865384510095418) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 119860592590926) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 1022438074980466758) (lf 1859747) (lf 1859747))) (node (node (lf 14295441557) (lf 3375405) (lf 14295441557) (lf 14295441557)) (node (lf 1071961176731369614) (lf 1080990363466727526) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967751) (lf 9372026978707803340900) (lf 131405666967751) (lf 131405666967751)) (node (lf 909411) (lf 8191029986742780477454) (lf 909411) (lf 909411))) (node (node (lf 12684845197) (lf 3424599) (lf 12684845197) (lf 12684845197)) (node (lf 11437512784544503578646) (lf 125355869110316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237829) (lf 1022431474555158548) (lf 121510599237829) (lf 121510599237829)) (node (lf 111225344864161882050265136) (lf 8560145015501272629268) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1237127) (lf 2039929) (lf 8191201133424225517600) (lf 1237127)) (node (lf 1319057) (lf 927828393717252126) (lf 1319057) (lf 1319057)) (node (lf 1564831) (lf 8855392020763685584954) (lf 1564831) (lf 1564831)) (node (lf 9224362949183415074970) (lf 846773493613166640) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13892837519) (lf 3326217) (lf 8191291220809935880252) (lf 13892837519)) (node (lf 3959775243) (lf 139646433067015) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 131955623329876) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 1130525567025397852) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6715326495144419672198) (lf 3359035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686313) (lf 10603823134) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 1022407284762116108) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958059) (lf 8191093037137563779086) (lf 1958059) (lf 1958059))) (node (node (lf 990895282853200012) (lf 3162463) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1499289) (lf 8412535051706494795828) (lf 1499289) (lf 1499289)) (node (lf 52232775721031) (lf 1022425977131155478) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 6936696430122569564182) (lf 974899) (lf 974899)))) (node (node (node (lf 1106053) (lf 1007707) (lf 7231970443788607258660) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 11543830572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 13825065036) (lf 1564833) (lf 1564833)) (node (lf 52232909938719) (lf 891816086956720188) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14026940559) (lf 3277077) (lf 8560262132181328658494) (lf 14026940559)) (node (lf 26941055082509) (lf 1117009264746889300) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 139652339056726) (lf 13893197963) (lf 13893197963)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805780629) (lf 3195205) (lf 10805780629) (lf 10805780629)) (node (lf 12550856883) (lf 138549069316126) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 1022398488803180558) (lf 5839151123) (lf 5839151123)) (node (lf 8389500973) (lf 8560181040999756775438) (lf 8389500973) (lf 8389500973))) (node (node (lf 52228882915351) (lf 3539303) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550665754) (lf 9298113875234985246772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1022439171539320858) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7674692293861860409366) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 6936696432321592819738) (lf 1204357)) (node (lf 122608365609119) (lf 3506547) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685107381) (lf 7822257256844736544822) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043093) (lf 1130525562998865952) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 10403045515) (lf 8523735103) (lf 7674692308155511570480) (lf 10403045515)) (node (lf 10847144912192639614982) (lf 1144013270459334708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 1117018059967332428) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530088654) (lf 1022439173955239998) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 14161240211) (lf 3359011) (lf 14161240211) (lf 14161240211)) (node (lf 11879637135) (lf 16644104312) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 138553901154406) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388457) (lf 5534689832924518449166) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14698373275) (lf 3178833) (lf 14698373275) (lf 14698373275)) (node (lf 12685058213) (lf 11543347244) (lf 12685058213) (lf 12685058213)) (node (lf 51133264076821) (lf 1022399588717477908) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911055) (lf 7305703368091958116372) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 303109) (lf 7986667575) (lf 8191345245313766752282) (lf 303109)) (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 139650191573046) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 1022439172210409508) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 774698310208405636) (lf 3227907) (lf 7969849227131725791292) (lf 774698310208405636)) (node (lf 1384615) (lf 1026922978682372154) (lf 1384615) (lf 1384615)) (node (lf 98531217821732469624815622) (lf 136353267253326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 47832447049751) (lf 3211569) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 1135039056419192944) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439695047) (lf 9372026979807314968678) (lf 122609439695047) (lf 122609439695047)) (node (lf 811083) (lf 7010456380421731205134) (lf 811083) (lf 811083))) (node (node (lf 12684894357) (lf 3211609) (lf 12684894357) (lf 12684894357)) (node (lf 12282388631) (lf 138550008840236) (lf 12282388631) (lf 12282388631)) (node (lf 134704738771093) (lf 1022439171136667668) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 8560226080294565445652) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 204807) (lf 13872496543863466164312) (lf 8560145022098342395936) (lf 204807)) (node (lf 11208532131) (lf 10604290078) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 9371927876426256826426) (lf 105015911309471) (lf 105015911309471)) (node (lf 68725718605909) (lf 1022425978875985968) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 2214731791) (lf 3260685) (lf 8191345264005464424508) (lf 2214731791)) (node (lf 11611234443) (lf 13825515598) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 9298185950421209350228) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 6051171644292049518604) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7896026205551422750854) (lf 3506491) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 7896161313535881281566) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 1022420478901846028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056363) (lf 7969786151448175050766) (lf 2056363) (lf 2056363))) (node (node (lf 18144022454295) (lf 3514795) (lf 18144022454295) (lf 18144022454295)) (node (lf 1482905) (lf 102266661453876) (lf 1482905) (lf 1482905)) (node (lf 52232641470487) (lf 1022439171270885398) (lf 52232641470487) (lf 52232641470487)) (node (lf 111830139851395718072385586) (lf 8191075027137100775446) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1187973) (lf 2056411) (lf 8117423166527531106340) (lf 1187973)) (node (lf 125905424130211) (lf 1135001673023848492) (lf 125905424130211) (lf 125905424130211)) (node (lf 1450145) (lf 14227767372) (lf 1450145) (lf 1450145)) (node (lf 69825364418639) (lf 972880880249536572) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11879587985) (lf 3211543) (lf 8117504248913009967172) (lf 11879587985)) (node (lf 90673421238057828838834188) (lf 1135024762902249558) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458688581) (lf 125358956118106) (lf 51132458688581) (lf 51132458688581)) (node (lf 57731273498697) (lf 8117288045344570212364) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14563942553) (lf 3342661) (lf 14563942553) (lf 14563942553)) (node (lf 12550824083) (lf 9371972897029367824414) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1130491476929937422) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 8191345238716696985614) (lf 16175177901) (lf 16175177901))) (node (node (lf 34636696838159) (lf 3260777) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911211163) (lf 9371927873127721943092) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 1130493677161185312) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8560136009401529499670) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1204359) (lf 16443547829) (lf 8560009910810986151962) (lf 1204359)) (node (lf 122606218076303) (lf 3408249) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 1144014369366573110) (lf 12685058221) (lf 12685058221)) (node (lf 136354006221012) (lf 846766896543399972) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 13624369291) (lf 1148555360443678910) (lf 8117423173124600873008) (lf 13624369291)) (node (lf 127005875298467) (lf 12214902838) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 1117024657037197388) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915261587614) (lf 1022435875822960708) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 46732801155093) (lf 3260709) (lf 46732801155093) (lf 46732801155093)) (node (lf 11476983951) (lf 17046683655) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 139654083887216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461608) (lf 8559955861018387841038) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 8043618172539877081226) (lf 3293521) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16443154581) (lf 9298086849239174463532) (lf 16443154581) (lf 16443154581)) (node (lf 102762974708232082422267924) (lf 1022408384810631188) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958095) (lf 8560081965106489327636) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1351813) (lf 16712130743) (lf 6936768493214165762080) (lf 1351813)) (node (lf 158331889238032) (lf 3441023) (lf 158331889238032) (lf 158331889238032)) (node (lf 1432213954964668446) (lf 12482871354) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 122610379350171) (lf 846767996055027750) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 7969876248729490063420) (lf 9961593089371192508422)) (node (lf 15637749925) (lf 113258757996620) (lf 15637749925) (lf 15637749925)) (node (lf 127007486173379) (lf 8043744303011894837332) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644037) (lf 1044959922079203408) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 84023517546408279848181766) (lf 3375413) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1369155862660448272) (lf 1144050653854679160) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131406606491791) (lf 9372081028500401651824) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958125) (lf 6936696425724523053070) (lf 1958125) (lf 1958125))) (node (node (lf 14832607393) (lf 3342681) (lf 14832607393) (lf 14832607393)) (node (lf 12282290327) (lf 9371981911925203976236) (lf 12282290327) (lf 12282290327)) (node (lf 8117540287063797563540) (lf 1022405086409916438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 5903651740395191353366) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 598021) (lf 136905641238745) (lf 8191327234213792120864) (lf 598021)) (node (lf 12013854883) (lf 1134993976442454046) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 136351925076026) (lf 140200551866527) (lf 140200551866527)) (node (lf 139103053766869) (lf 1022438073504071728) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 3288473613) (lf 3211535) (lf 7969885257028256448574) (lf 3288473613)) (node (lf 12550758563) (lf 1135020364855738446) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 9372081013107238862932) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 8190993956846249820172) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5972893719) (lf 3309885) (lf 5972893719) (lf 5972893719)) (node (lf 3691421747) (lf 9298113863140357341214) (lf 3691421747) (lf 3691421747)) (node (lf 131955422773392) (lf 1022425976460066828) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584194661) (lf 7010609502809062080526) (lf 7584194661) (lf 7584194661))) (node (node (lf 18144022421519) (lf 3457381) (lf 18144022421519) (lf 18144022421519)) (node (lf 2039977) (lf 12080218164) (lf 2039977) (lf 2039977)) (node (lf 103367511432038939215151126) (lf 1022408385213284378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 6936768487716607623190) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1384593) (lf 8389566557) (lf 8560172045895129923620) (lf 1384593)) (node (lf 125905692598437) (lf 98964972601396) (lf 125905692598437) (lf 125905692598437)) (node (lf 5570617411) (lf 1080981565829988428) (lf 5570617411) (lf 5570617411)) (node (lf 12913148743045081579550) (lf 1022438074309378108) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1204243) (lf 3326231) (lf 8191327255104513048646) (lf 1204243)) (node (lf 97318390243469) (lf 1080983766396960858) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 138553095848026) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 7010555458514021908492) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50031738707987) (lf 3260743) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 9371756731943835041836) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 846754801915494414) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6493929535256949604372) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572614550798358) (lf 3391851) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224218816401005428890) (lf 136351522422836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8191327264458147414166) (lf 846764697520144416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131093) (lf 8191210135125922136086) (lf 8121131093) (lf 8121131093)))))) (node (node (node (node (node (lf 90119) (lf 7852564565) (lf 8191291199919214952470) (lf 90119)) (node (lf 88521357615247) (lf 3285391) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 9371972909123995729972) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1130511269347491872) (lf 1777753) (lf 1777753))) (node (node (lf 1812045835) (lf 1139548161054703836) (lf 8117414160427787976742) (lf 1812045835)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 15435874380) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 1044959920737026108) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10403094675) (lf 3522847) (lf 8560289163674697580624) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 15435874309) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 126459138850916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 7010609501709550452748) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10671579275) (lf 3457357) (lf 10671579275) (lf 10671579275)) (node (lf 11363716796102272647188) (lf 9371765739143089799212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133264076883) (lf 1022431474152505358) (lf 51133264076883) (lf 51133264076883)) (node (lf 7449927759) (lf 6493974571253223391252) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1597579) (lf 8121147479) (lf 8117414153830718210074) (lf 1597579)) (node (lf 122608365592719) (lf 3219847) (lf 122608365592719) (lf 122608365592719)) (node (lf 2072765) (lf 9298122883533751631926) (lf 2072765) (lf 2072765)) (node (lf 1794139) (lf 1022424878559035428) (lf 1794139) (lf 1794139))) (node (node (lf 9887797105876965343236) (lf 8523849841) (lf 8117504237917893689392) (lf 9887797105876965343236)) (node (lf 3288670247) (lf 1135007170581987382) (lf 3288670247) (lf 3288670247)) (node (lf 125358554259588) (lf 117661569302606) (lf 125358554259588) (lf 125358554259588)) (node (lf 1876195) (lf 1044959921273897028) (lf 1876195) (lf 1876195))) (node (node (lf 10268876947) (lf 3260711) (lf 10268876947) (lf 10268876947)) (node (lf 855780697633505422) (lf 1135032459349426276) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945547) (lf 9150621013826612281444) (lf 122609573945547) (lf 122609573945547)) (node (lf 893027) (lf 7010438366023221690382) (lf 893027) (lf 893027))) (node (node (lf 10403094669) (lf 3490133) (lf 10403094669) (lf 10403094669)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 1022424877485293588) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584161841) (lf 8560136008302017871892) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 319495) (lf 16577781943) (lf 7010609512704666730528) (lf 319495)) (node (lf 1319071) (lf 126452897726469) (lf 1319071) (lf 1319071)) (node (lf 1564855) (lf 8412643141396086767674) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029675210) (lf 1022438072832983078) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13892722831) (lf 3227913) (lf 8117459208518689669180) (lf 13892722831)) (node (lf 3020251171) (lf 131950321729612) (lf 3020251171) (lf 3020251171)) (node (lf 1035945575395639430) (lf 8855419056655101018196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229092) (lf 1130525566756962392) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450153) (lf 98966650126366) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125265038) (lf 1022401787203895308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958115) (lf 8560009904213916385294) (lf 1958115) (lf 1958115))) (node (node (lf 846764701211852940) (lf 3490139) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1499317) (lf 819754093328646196) (lf 1499317) (lf 1499317)) (node (lf 1761367) (lf 1022420479572934678) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 8191048005539336503318) (lf 1007735) (lf 1007735)))) (node (node (node (lf 598041) (lf 2056315) (lf 7231916400593078714404) (lf 598041)) (node (lf 55528357437477) (lf 11543085061) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564861) (lf 9372026955618059157562) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 882808887701962812) (lf 1826911) (lf 1826911))) (node (node (lf 9731956877) (lf 3178773) (lf 8560226103384309628990) (lf 9731956877)) (node (lf 24741897609229) (lf 1026937272333533268) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521035) (lf 131955757547606) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 6051207673089068548108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805780631) (lf 3359043) (lf 10805780631) (lf 10805780631)) (node (lf 12550840499) (lf 126454441230366) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 1022439170599796748) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 8560145012202737745934) (lf 7315693645) (lf 7315693645))) (node (node (lf 52231030448159) (lf 3424615) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638710399003) (lf 8043735278220454035508) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653084887) (lf 1022425977399590938) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 7010609507207108591638) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548883) (lf 16712114405) (lf 8191345243114743496726) (lf 548883)) (node (lf 122606352326807) (lf 3391859) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685107373) (lf 9372062981116543303732) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495457816) (lf 1022438072430329888) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 10403029131) (lf 9335178535360133824700) (lf 8560145025396877279270) (lf 10403029131)) (node (lf 10847144904496058220550) (lf 1135006071070359604) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042021443) (lf 17046683724) (lf 55531042021443) (lf 55531042021443)) (node (lf 122609976598687) (lf 1022435875420307518) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 12013723795) (lf 3277089) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 16643981317) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 139653278580836) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905372803303) (lf 8117423153333391573004) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14698111123) (lf 3440975) (lf 14698111123) (lf 14698111123)) (node (lf 12148170901) (lf 9297996777246626889772) (lf 12148170901) (lf 12148170901)) (node (lf 51132995624981) (lf 1022439170734014478) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194319) (lf 6936714443421567451156) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 7158066364012550996100) (lf 8523800631) (lf 8560145018799807512602) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 3441021) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091053) (lf 131953610063926) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 1022435873675477028) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 9731940491) (lf 211114689233008) (lf 8560289146082511536176) (lf 9731940491)) (node (lf 7046832169) (lf 12483338298) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 9298140911126400680014) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1130524466037358662) (lf 1876069) (lf 1876069))) (node (node (lf 14295670933) (lf 3440941) (lf 14295670933) (lf 14295670933)) (node (lf 1071961176731336846) (lf 1135033558861054054) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 9372063007504822370404) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007727) (lf 8559964868217642598414) (lf 1007727) (lf 1007727))) (node (node (lf 14832328845) (lf 3473751) (lf 14832328845) (lf 14832328845)) (node (lf 93696104730988573316399126) (lf 126455380754476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237781) (lf 1022435872601735188) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074449) (lf 8191246162823429537812) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1368199) (lf 8121147497) (lf 8560136014899087638560) (lf 1368199)) (node (lf 1335331) (lf 954849991347306526) (lf 1335331) (lf 1335331)) (node (lf 2089151) (lf 117660227125306) (lf 2089151) (lf 2089151)) (node (lf 9224371956382669815962) (lf 1022420481317765168) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 7600770206283894702214) (lf 3178765) (lf 8560226102284798001212) (lf 7600770206283894702214)) (node (lf 1417387) (lf 139647037456460) (lf 1417387) (lf 1417387)) (node (lf 5973286983) (lf 136353669906516) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3391803) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 1144001175227039774) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523155985) (lf 1022408384273760268) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859787) (lf 7010510423617259749390) (lf 1859787) (lf 1859787))) (node (node (lf 990895282450497676) (lf 3244383) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 2039991) (lf 9297978767246163886132) (lf 2039991) (lf 2039991)) (node (lf 65427317923927) (lf 1022431474689376278) (lf 65427317923927) (lf 65427317923927)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091)))) (node (node (node (lf 1187975) (lf 1007675) (lf 8117414159328276348964) (lf 1187975)) (node (lf 88255274378863047984037892) (lf 1026915281966759980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819243169) (lf 1080977167783411788) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451407) (lf 1022425979681292348) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10805715085) (lf 3293461) (lf 8191345265104976052286) (lf 10805715085)) (node (lf 33538393350157) (lf 1144030862511161428) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 8486529212276024311894) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 6936696424625011425292) (lf 1908841) (lf 1908841))) (node (node (lf 1253525) (lf 3227973) (lf 1253525) (lf 1253525)) (node (lf 12282388643) (lf 139648580960286) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 1022399588314824718) (lf 6107586579) (lf 6107586579)) (node (lf 7315497005) (lf 8191291195521168441358) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636696870927) (lf 3178857) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124558541550600218) (lf 117659824472116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 1130525562596212762) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 7969840199041750106134) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1335429) (lf 16980549845) (lf 7010483408616565243930) (lf 1335429)) (node (lf 87421577519247) (lf 3539315) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 102266795671606) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311441764505) (lf 1044959918857977888) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476787339) (lf 8523604031) (lf 8117414165925346115632) (lf 11476787339)) (node (lf 12282306727) (lf 100064484229174) (lf 12282306727) (lf 12282306727)) (node (lf 97926090784102505085681668) (lf 1080990361923141708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 1044959920871243838) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243151) (lf 16912523388) (lf 12819243151) (lf 12819243151)) (node (lf 61029271347279) (lf 139653412798566) (lf 61029271347279) (lf 61029271347279)) (node (lf 136904835899561) (lf 5903624714399380570126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058197) (lf 1080958476085723180) (lf 12685058197) (lf 12685058197)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958119) (lf 7674638249566820237332) (lf 1958119) (lf 1958119)))) (node (node (node (lf 565253) (lf 17114800375) (lf 8560289133987883630618) (lf 565253)) (node (lf 1297054836638023696) (lf 3359103) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 8486529194683838267446) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608357357895706) (lf 1130525563267301412) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1171471) (lf 3260675) (lf 8117423179721670639676) (lf 1171471)) (node (lf 15637749927) (lf 1080966174210916410) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 138552290541646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 1022435876628267088) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 84022336846697872777953286) (lf 3244337) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 1135039056553410672) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439694991) (lf 9372063008604333998182) (lf 122609439694991) (lf 122609439694991)) (node (lf 811051) (lf 8117261024846317568014) (lf 811051) (lf 811051))) (node (node (lf 14832378005) (lf 3227993) (lf 14832378005) (lf 14832378005)) (node (lf 12819292327) (lf 139649520484396) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 1130525562193559572) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 8560262109091584475156) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 139269) (lf 136905775456473) (lf 8191246169420499304480) (lf 139269)) (node (lf 11476967587) (lf 10604306462) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 125356808634426) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718605901) (lf 1022431476434206768) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 3288473615) (lf 3293453) (lf 7969876249829001691198) (lf 3288473615)) (node (lf 1400995) (lf 13825531982) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 9298239993616737894484) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 6493893502061884063756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 16174686377) (lf 8043735266125826129950) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1022421578413490188) (lf 132505178595473) (lf 132505178595473)) (node (lf 1663147) (lf 8117360104038119899150) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454287) (lf 3375461) (lf 18144022454287) (lf 18144022454287)) (node (lf 2039989) (lf 8412553066105004310580) (lf 2039989) (lf 2039989)) (node (lf 65427317907527) (lf 1044959918186889238) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023669) (lf 8560009908611962896406) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1253509) (lf 2056379) (lf 8191210142822503530532) (lf 1253509)) (node (lf 99517413499043) (lf 1135001673158066220) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222547104) (lf 1080980466318344268) (lf 104466222547104) (lf 104466222547104)) (node (lf 52232641437727) (lf 1022435875286089788) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14027071633) (lf 3227927) (lf 8560226106682844512324) (lf 14027071633)) (node (lf 97318390292621) (lf 14630821978) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 126458467762266) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 8560009903114404757516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1777817) (lf 3162439) (lf 1777817) (lf 1777817)) (node (lf 6863008549520194945170) (lf 810742496027377708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1022407284896333838) (lf 14295916691) (lf 14295916691)) (node (lf 16980484325) (lf 8560280120191559106574) (lf 16980484325) (lf 16980484325))) (node (node (lf 52228882882575) (lf 3309929) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029098) (lf 125356405981236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804653068439) (lf 1022408385615937568) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 7305766419586253045782) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335431) (lf 16443416757) (lf 7010555466210603302938) (lf 1335431)) (node (lf 122608365592731) (lf 3424633) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548469) (lf 113261912113206) (lf 1548469) (lf 1548469)) (node (lf 119311374647448) (lf 1022420480512458788) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 7453250302387237781643) (lf 1148555360443547838) (lf 7674728336952530599984) (lf 7453250302387237781643)) (node (lf 15503646887) (lf 12214919222) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182403) (lf 1144046255204073548) (lf 125908377182403) (lf 125908377182403)) (node (lf 827491) (lf 1130522266879852612) (lf 827491) (lf 827491))) (node (node (lf 10182836929063844724740) (lf 3309861) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819193999) (lf 17046757502) (lf 12819193999) (lf 12819193999)) (node (lf 100949364581849158054887438) (lf 138555109113976) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1117020816129425576) (lf 5682272792713718054926) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805797013) (lf 3342673) (lf 10805797013) (lf 10805797013)) (node (lf 9002857884217955877012) (lf 7896161321232462676012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 1022413882368851988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 7010609506107596963860) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1613957) (lf 17114783975) (lf 7674638256163890004000) (lf 1613957)) (node (lf 1297054836638023696) (lf 3473791) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819325111) (lf 1080966172667117626) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 1022420480646676518) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 9961593097067841052678) (lf 3514795) (lf 8117450201319434911804) (lf 9961593097067841052678)) (node (lf 1450153) (lf 116557158711372) (lf 1450153) (lf 1450153)) (node (lf 127008023044291) (lf 117661971955796) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 990910671921840216) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 84023517546408279781031942) (lf 3424565) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914660876304) (lf 1144052852273938439) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297862) (lf 138001326563388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941731) (lf 7010483402019495477262) (lf 1941731) (lf 1941731))) (node (node (lf 12684796045) (lf 3359067) (lf 12684796045) (lf 12684796045)) (node (lf 16577388711) (lf 9150666019036560490540) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406036) (lf 1022407285433204758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 6493947550754970746902) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 204817) (lf 16712114409) (lf 8560262115688654241824) (lf 204817)) (node (lf 12013887651) (lf 810742499852582956) (lf 12013887651) (lf 12013887651)) (node (lf 12819292319) (lf 138550948364346) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1022439173015715888) (lf 14832853205) (lf 14832853205))) (node (node (lf 5435957261) (lf 3244303) (lf 8191246185913173721150) (lf 5435957261)) (node (lf 12550758539) (lf 981901275925528660) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 5903624713299868942348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214797333) (lf 3162431) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 117658348077086) (lf 3959857203) (lf 3959857203)) (node (lf 131955422773392) (lf 1022431474018287628) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389533805) (lf 8117414147233648443406) (lf 8389533805) (lf 8389533805))) (node (node (lf 34636831121431) (lf 3506533) (lf 34636831121431) (lf 34636831121431)) (node (lf 2039961) (lf 1144013269854945332) (lf 2039961) (lf 2039961)) (node (lf 103367511432038389123694614) (lf 1022413882771505178) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 7010555464011580047382) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384601) (lf 8389566525) (lf 8191246171619522560036) (lf 1384601)) (node (lf 125906229502117) (lf 954862085975212084) (lf 125906229502117) (lf 125906229502117)) (node (lf 97322144410151951708749891) (lf 1144031961552699468) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 12913288357382309134366) (lf 999902478013808700) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1543675923) (lf 3162395) (lf 8191345269503022563398) (lf 1543675923)) (node (lf 103915728511117) (lf 1135026961791287386) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 139652607492186) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500738633) (lf 7674638245168773726220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 50031738707979) (lf 3293511) (lf 50031738707979) (lf 50031738707979)) (node (lf 29140480991253) (lf 7822239236948668891180) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1022420479036063758) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 6936651393026784149524) (lf 7584211047) (lf 7584211047))) (node (node (lf 86441664369572614550798350) (lf 3441003) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227823600260169882) (lf 138550545711156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571222) (lf 1022420480244023328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 8560145016600784257046) (lf 8121131061) (lf 8121131061)))))) (node (node (node (node (node (lf 155659) (lf 7852564533) (lf 8560226081394077073430) (lf 155659)) (node (lf 122606352326811) (lf 3457393) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810925) (lf 9298194940028278063156) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426882133) (lf 1022425977802244128) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 2885787659) (lf 1139548161054703804) (lf 8191201136722760400934) (lf 2885787659)) (node (lf 8412526040113757855876) (lf 1026919680013271092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 16107044940) (lf 14161600707) (lf 14161600707)) (node (lf 122610245034143) (lf 1022424880303865918) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013707411) (lf 3178785) (lf 8191345279398627213400) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 15436144742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 131956697071716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 7231970430594467725324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12550660251) (lf 3490125) (lf 12550660251) (lf 12550660251)) (node (lf 93091568025196665124454420) (lf 7822257251347178405932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 1022435872199081998) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735119) (lf 7969714097152671875092) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1335443) (lf 8121147447) (lf 8191201130125690634266) (lf 1335443)) (node (lf 7010483411371519295630) (lf 3375485) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685058221) (lf 119858981978166) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189211) (lf 1130511269615927332) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 81000834017446539126980612) (lf 8523817073) (lf 8191291214212866113584) (lf 81000834017446539126980612)) (node (lf 7046766631) (lf 1135007170716205110) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 8412679181188222074958) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1022431477910601798) (lf 1892579) (lf 1892579))) (node (node (lf 12147925139) (lf 3309863) (lf 12147925139) (lf 12147925139)) (node (lf 1071961176731369638) (lf 1144039658604183652) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 9298194966416557129828) (lf 114912858300559) (lf 114912858300559)) (node (lf 893003) (lf 7969669057857863204878) (lf 893003) (lf 893003))) (node (node (lf 12684845205) (lf 3359063) (lf 12684845205) (lf 12684845205)) (node (lf 65425170161703) (lf 9298140892434703007788) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 1130511268542185492) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129454063665) (lf 8117423157731438084116) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 581639) (lf 16577650871) (lf 7969840204539308245024) (lf 581639)) (node (lf 10805829785) (lf 774706006386376734) (lf 10805829785) (lf 10805829785)) (node (lf 12819292319) (lf 116560715481146) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 1022439172344627238) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10671480971) (lf 3260681) (lf 8191246184813662093372) (lf 10671480971)) (node (lf 3959791659) (lf 138547391594572) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575865442438) (lf 125358553464916) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8707908163813707907236) (lf 1044959922616074328) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 118209782145171) (lf 3506487) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450129) (lf 100066161770526) (lf 1450129) (lf 1450129)) (node (lf 8781650092016033906830) (lf 1022405085738827788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056431) (lf 6493992582353198022670) (lf 2056431) (lf 2056431))) (node (node (lf 990879889287708812) (lf 3539291) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16711606453) (lf 7822239241346715402292) (lf 16711606453) (lf 16711606453)) (node (lf 52232775721043) (lf 1130506870629826582) (lf 52232775721043) (lf 52232775721043)) (node (lf 974947) (lf 8559982887014198624278) (lf 974947) (lf 974947)))) (node (node (node (lf 598057) (lf 1024123) (lf 8191147092427720228900) (lf 598057)) (node (lf 55528894308389) (lf 11543814188) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341489) (lf 9372062984415078187066) (lf 12819341489) (lf 12819341489)) (node (lf 52232909938767) (lf 1022424880169648188) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10805715087) (lf 3195157) (lf 8117540274411494113342) (lf 10805715087)) (node (lf 33538124898317) (lf 1035944471454072916) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198019) (lf 136353804124246) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394278) (lf 6936651388628737638412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1253527) (lf 3490115) (lf 1253527) (lf 1253527)) (node (lf 12148170915) (lf 131951999451166) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1130525561656688652) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 8117450176030667472910) (lf 7315693613) (lf 7315693613))) (node (node (lf 17044242358287) (lf 3457383) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064487963) (lf 116560312827956) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610110881943) (lf 1022431474957811738) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 7231970436092025864214) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712114389) (lf 8560289131788860375062) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 3424627) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548475) (lf 9372080995515052818484) (lf 1548475) (lf 1548475)) (node (lf 12691900403601495359512) (lf 1130524463487221792) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 11476770955) (lf 2089087) (lf 7010609521500759752752) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 1135006071204577332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1035953265466703948) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699579551) (lf 990896378270679102) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14161207443) (lf 3293473) (lf 14161207443) (lf 14161207443)) (node (lf 11879669903) (lf 16644087928) (lf 11879669903) (lf 11879669903)) (node (lf 52232238784583) (lf 131956831289446) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789404841) (lf 8191210129628363997196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12550627467) (lf 3457359) (lf 12550627467) (lf 12550627467)) (node (lf 103915996995749) (lf 9371783753541599313964) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 1044959917650018318) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974511) (lf 7010501419716539875348) (lf 1974511) (lf 1974511)))) (node (node (node (lf 106501) (lf 7986798679) (lf 8560226083593100328986) (lf 106501)) (node (lf 8191210140627843072142) (lf 3473789) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1130522264732368932) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 11610988683) (lf 3162371) (lf 7231979464182001549372) (lf 11610988683)) (node (lf 11342766245) (lf 12483354682) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 125358150811726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 1022439174492110918) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7822230218758660702340) (lf 3457325) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176328683662) (lf 1135033558995271782) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609573945487) (lf 9372081021903331885156) (lf 122609573945487) (lf 122609573945487)) (node (lf 909387) (lf 5903651735997144842254) (lf 909387) (lf 909387))) (node (node (lf 14832607387) (lf 3490135) (lf 14832607387) (lf 14832607387)) (node (lf 12819292339) (lf 131952938975276) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771141) (lf 1130522263658627092) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 8560181044298291658772) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1630343) (lf 66528440295513) (lf 8117423164328507850784) (lf 1630343)) (node (lf 2617548835) (lf 963857190736281630) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 119859250413626) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1022421580829409328) (lf 1810525) (lf 1810525))) (node (node (lf 1187857) (lf 3195149) (lf 8117540273311982485564) (lf 1187857)) (node (lf 11611234467) (lf 963883579015348302) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 138552693194836) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127239) (lf 1044959923018727518) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7896026202252887867526) (lf 3440955) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686289) (lf 113260301500446) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 1022413881831981068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859755) (lf 6936768483318561112078) (lf 1859755) (lf 1859755))) (node (node (lf 990895282853150860) (lf 3318163) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16711606441) (lf 837768491838160948) (lf 16711606441) (lf 16711606441)) (node (lf 52232775720983) (lf 1022435872735952918) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059)))) (node (node (node (lf 1253511) (lf 2072827) (lf 8191201135623248773156) (lf 1253511)) (node (lf 88255274414891845003001860) (lf 1080958477495304236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548465) (lf 1144027563506122828) (lf 1548465) (lf 1548465)) (node (lf 52232909873183) (lf 936852083230507068) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11879456909) (lf 3326229) (lf 8560280146579838173246) (lf 11879456909)) (node (lf 33538124849165) (lf 14362386518) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 9150666042126304673878) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 7674566187574735667212) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14563877013) (lf 3260741) (lf 14563877013) (lf 14563877013)) (node (lf 12282388627) (lf 8486529181489698734110) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1022401787338113038) (lf 14430150867) (lf 14430150867)) (node (lf 16175177957) (lf 8560226076996030562318) (lf 16175177957) (lf 16175177957))) (node (node (lf 52228882915343) (lf 3211625) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178115550791936065562) (lf 119858847760436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631447) (lf 1044959918455324698) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 8117414151631694954518) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1597573) (lf 16980549813) (lf 8117288053041151606810) (lf 1597573)) (node (lf 105014032031895) (lf 3252619) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 12214435894) (lf 12685107373) (lf 12685107373)) (node (lf 136903762043033) (lf 1022408385884373028) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 13624270987) (lf 115457101795695841518534718) (lf 8191201142220318539824) (lf 13624270987)) (node (lf 12282290339) (lf 954863185486839862) (lf 12282290339) (lf 12282290339)) (node (lf 97926681079912863791333380) (lf 1117019159478976588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144036915530088606) (lf 1022425980218163268) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 16040468623) (lf 16912539772) (lf 16040468623) (lf 16040468623)) (node (lf 52232238784527) (lf 136355548954736) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905372803241) (lf 6493920524759159963662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 102815008776331) (lf 3244369) (lf 102815008776331) (lf 102815008776331)) (node (lf 12148056213) (lf 1144008871808434220) (lf 12148056213) (lf 12148056213)) (node (lf 51132995510293) (lf 1022405086275698708) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718415) (lf 7969786154746709934100) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1155205) (lf 16712130791) (lf 6936714450018637217824) (lf 1155205)) (node (lf 1297054836638023696) (lf 3383707) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216672799) (lf 9371981917422762115126) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584816600607743361050) (lf 1044959919126413348) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9961376916589078724614) (lf 3293443) (lf 8191210156016643063868) (lf 9961376916589078724614)) (node (lf 11879653541) (lf 1116994971229945914) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768159698950) (lf 139651802185806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 1022438075651555408) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 84023517438318590189256710) (lf 3260721) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369121227708629008) (lf 1135043454465704056) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131406606491847) (lf 9372081023002843512934) (lf 131406606491847) (lf 131406606491847)) (node (lf 614443) (lf 8191048001141289992206) (lf 614443) (lf 614443))) (node (node (lf 12684894349) (lf 3277145) (lf 12684894349) (lf 12684894349)) (node (lf 12819292311) (lf 9371972904725949218860) (lf 12819292311) (lf 12819292311)) (node (lf 134704470204565) (lf 1044959918052671508) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 8191345242015231868948) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 204805) (lf 16712130793) (lf 8191291205416773091360) (lf 204805)) (node (lf 12013838499) (lf 1035914784774340638) (lf 12013838499) (lf 12013838499)) (node (lf 12819325087) (lf 126456320278586) (lf 12819325087) (lf 12819325087)) (node (lf 68725718556749) (lf 1022435874480783408) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 5435957263) (lf 3326221) (lf 8117450202418946539582) (lf 5435957263)) (node (lf 1532075) (lf 1080977169327194190) (lf 1532075) (lf 1532075)) (node (lf 5973352521) (lf 9372026969911710318676) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 6936615359831718608908) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1677910037) (lf 3244349) (lf 1677910037) (lf 1677910037)) (node (lf 16174686353) (lf 116558836432926) (lf 16174686353) (lf 16174686353)) (node (lf 16107839694) (lf 1022424876948422668) (lf 16107839694) (lf 16107839694)) (node (lf 9224444023323630321834) (lf 8191147080333092323342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 34636831121435) (lf 3391845) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711590057) (lf 9371783757939645825076) (lf 16711590057) (lf 16711590057)) (node (lf 52232641372183) (lf 1022405086678351898) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 6936714444521079078934) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384581) (lf 2072701) (lf 8560145024297365651492) (lf 1384581)) (node (lf 125905692565667) (lf 819754097153851444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1144030862041055308) (lf 1597507) (lf 1597507)) (node (lf 69825364418591) (lf 1130522266342981692) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14027202705) (lf 3277079) (lf 8191345268403510935620) (lf 14027202705)) (node (lf 95119232770189) (lf 14630469639) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 131956025983066) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454243881) (lf 7010501415318493364236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1022408384407977998) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 8560289127390813863950) (lf 15906676909) (lf 15906676909))) (node (node (lf 52231030431767) (lf 3342697) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150620029082) (lf 126455917625396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116066455) (lf 1022413883174158368) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 7969849206241004863510) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1597575) (lf 2023543) (lf 7674638252865355120666) (lf 1597575)) (node (lf 105014031999119) (lf 3449251) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 116560447045686) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962530456) (lf 1130506871569350692) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 1155085) (lf 1148555359906676926) (lf 8560172052492199690288) (lf 1155085)) (node (lf 8486322021408760414342) (lf 1035927978779656246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 116561454579844) (lf 1144050653250650188) (lf 116561454579844) (lf 116561454579844)) (node (lf 843875) (lf 1022438074846249028) (lf 843875) (lf 843875))) (node (node (lf 10182981044251920580612) (lf 3162407) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819161231) (lf 1035953267547095140) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465358) (lf 139654620758136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621465768) (lf 5903633721598635327502) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10805797005) (lf 3375445) (lf 10805797005) (lf 10805797005)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 121510599237843) (lf 846758100450377748) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856913489) (lf 7231970434992514236436) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1105927) (lf 17114783959) (lf 8117360113933724549152) (lf 1105927)) (node (lf 158331889188880) (lf 3506559) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564859) (lf 1135009369000869946) (lf 1564859) (lf 1564859)) (node (lf 121510733373595) (lf 1022424878693253158) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 87420906365067) (lf 3383707) (lf 8191237177614407335996) (lf 87420906365067)) (node (lf 15637815465) (lf 119855693643852) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 8412679184486756958292) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 1022438076188426328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 100615985504407) (lf 3473717) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450157) (lf 1144052852877934716) (lf 1450157) (lf 1450157)) (node (lf 8191291231262545068174) (lf 1022395190134030348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056429) (lf 7969714093854136991758) (lf 2056429) (lf 2056429))) (node (node (lf 14832279693) (lf 3391835) (lf 14832279693) (lf 14832279693)) (node (lf 16577388695) (lf 9372026947921477763116) (lf 16577388695) (lf 16577388695)) (node (lf 9002984002601856041108) (lf 1022408384944848918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958563) (lf 6936669408524805292054) (lf 958563) (lf 958563)))) (node (node (node (lf 335889) (lf 16712114393) (lf 8191345248612301635616) (lf 335889)) (node (lf 8338730055520019054755) (lf 837764097616855084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325175) (lf 139650460008506) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1130525564072607792) (lf 16980353243) (lf 16980353243))) (node (node (lf 3288604689) (lf 3260687) (lf 8560181067388035842110) (lf 3288604689)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9298140915524447191126) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288167) (lf 6493920523659648335884) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5972893717) (lf 3244351) (lf 5972893717) (lf 5972893717)) (node (lf 3557187619) (lf 8412679154799943008286) (lf 3557187619) (lf 3557187619)) (node (lf 16107839632) (lf 1022435872064864268) (lf 16107839632) (lf 16107839632)) (node (lf 7584194637) (lf 8191201123528620867598) (lf 7584194637) (lf 7584194637))) (node (node (lf 52229017165847) (lf 3539301) (lf 52229017165847) (lf 52229017165847)) (node (lf 1116992775226982552) (lf 113261777895476) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 122610110882003) (lf 846761398985261082) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 7674638250666331865110) (lf 2056439) (lf 2056439)))) (node (node (node (lf 756688309946728580) (lf 8389369917) (lf 8191291207615796346916) (lf 756688309946728580)) (node (lf 6641602578041397330052) (lf 954862086109429812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 14630469708) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 1022439173821022268) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1812111379) (lf 3244315) (lf 8191327260602071187536) (lf 1812111379)) (node (lf 130304007577741) (lf 1144034161046044762) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 8486529214475047567450) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 8117360102938608271372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10404224882845061103626) (lf 3342663) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538661720085) (lf 100067101294636) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 1022421578547707918) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 7969669061156398088212) (lf 8523751535) (lf 8523751535))) (node (node (lf 86441664369572614550765582) (lf 3457387) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 1130506871300915232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8117450180428713984022) (lf 8389566565) (lf 8389566565)))))))
set_option maxRecDepth 524288 in
private def p44618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e41785d9235a1b524cac9951b4728944674b8b82e603cc03f4b798e8e2ace1a487b4956310142018a5c95131f9c3a387d707ba2a2438887b50f661b0c36282bd01ee00f403f801d057a0f541a8827e95131d1c54482bd0e2e1ed2544c34907ba457c3a9874710ea1ee43da870d10c2342c6d18a8901e20c241ea8ab117162f52558c40316f12a261ea8a8922aa2ac42018a8695132acc2018a889b471d4c3a383cd248600546d18e6980920ca26d1ce770fd21f5c8aa9179007a368c73485bf0b2a2b8a921c87101ea490c23a4c0381ea01fa5bcca8918062a1c202807f06aa2de4924c0b106112e2e2038b8aa48f1d1c1a487b8a487490c6865245808623cc09b4ca78cd219b46535243885e21cc43a8c5516022c0c679807f0aaa32bc641866d09c61da432a87c302f2112c5b1524196022c0c03f5239867a24e411f89cf121d457e91c870d0e8e11bc3dc83dd08ca1d4c3a3915f247f03ac195515f879a457c3a38753064d48f68948942918f01a446389b6a47726d450b8996a4731d1c91b4b2991ba246650b8918964f2c9c594807ea46f11bc3da523581d601fa919c17500fd32a63368ca886ab0d5c1aa807ea4630b1c20283eca45f0d0c916c78f0655445e4378661222d170e2bb8487098116ee2dd87db0b85483e43986490c8e1d24907522b890e11fc2dc513f830e44fa8eac8710f324752914c86b06c205e48988633244f25544b189c6a44b21c441e87911135481e4199206a34721cc8d1522390de20543308884a3f347e444d49ab943e26aa884c571221127ee3c0854b0e7227ec28d522193a6264290fc175057a487607b807ea437258c4aa5219867e0c9a4f3ca0913cd469e4368433234d485e436836108620fa290ac69d13aa260435b82ef0a11484e25f86e4a423451c513520f8fc62282901c87524054836207819323dd262651b8988a35f1a7c8d7520b81d20332904c74d0fda192a903c1330759481625686d4a4070fd43ee8886a2271dc4443511190ea44441fd911306e20dcc8e6513b90ea222444587dd227523f651188fca40324348ffc8c700d1444643a875505b60b7488851fd881e477a4fdc9fb1456262a8fdc5670bb547e63f283f4a3ef1e3c3dc49ff93fe1ce28fac78b113147ce3b991f189d247728e5c78f064d28a643a87f106e20dcc8e5864c917722ec51451ef90ea0b5c21f83f8a3db0b5c3ab51eb8196150a8efc18723bd47a63ee87f10b7926f651b89bca3cf12fc88651e5902a198444451e38f16227a8f0c10b02a5477e43a836b08a60fda300c5730aea00b22fdc6010fc617ea8eec78d0ead476e27584e700591b6634f86d8a3b31a9c3c984bf10861baa8ebc83f1131475622c889a93f3117c44d48bf917e27e439c51d391021ce45138a3713f147461a48474938b271488a9152917b22f44e251cf945626fa8e6c4ef239713b401651c98a9614128a2d145137d471e37786d6a38b46cc51d51c38d521aac01651c18aee1a0c32651bf945e26165048984a37b159432886308d8f1a9c3a084e70d8a1b1c40c849ea3771a9440987750d8946e6352877722e146de20783f4a36b0dac20791aaa367287c4f25123a2461ce28d8c42322ad46be25686d8a35b279c50489aca3571d2c3a3843d07e946a639c89c3141227fa8d3c36107d146962bb88470d06052430151a3902a196c44251a18c6214144de8a37130142b63d487a32159467e4ba89eca33b26f451b8a26a3371e5414f5199820604ba8cbc79522c1231e50288c6a32b11fc2615193807a0244059519180760abc1298282a31f057407f811d04724636473918b944a24228c4c5770c8d461e06c8234820f042408387f2a30b0d941fa51838296211c0a6510d908a44328c0c7e50fe217e28bfc5df0bca1fca8bec7a90aa145ee08985a10c8216028bcc03902da01fa8b4c6e122d145de35286a9094145d68b8875710e6066a8b9c533090a13028b8c87505a21d5a8b7c17522d945a60269168a2db0134159807ea2d728944995169853e00ac2625167809e01fa82cc7a50f5241628b2c6a710e220f43f95163836206dc1ce4917944a245a00ac04d00294586157804d04a60a7a8afc04d0566005614f801500fd25d65118974a2bb21c441a91588f87219c8ad863507d626f43e188bf144e22028adc8671296254c45f88bd144e271431986350f821c9c44051598f32113444d515790de1dd44098886a2ab0f6c1ee807ea2a721a44168437112d454640088691056158c392c7251102289c45f894b14160fa439a87d28e4b1c94394914f8fa60fa48a6ca0f143e253a8a5c4412281452603c861c83331e6c2a34195832a06640165147946e252a8a2c8bb1471443e887864ca28742bc78284fb2161450643a913f85a210341fc513d8ef2108c18451278d3a201c3b39126a2771d0c1fa513990de1de440a8423110d44de35286c2a26b211c3f95133825a0722898c17907e107ee09981faa25f21cc2bb867f09d21912896c8730aee19fc274864ca25728e4894ca2b1299449e13486b6a24b124c85e5123945627ea890c36107dd447e1b58371053d447643585650ca618c288dc47f101a203c251511990d605e41f64a35946e28d288bc8151119445645e8a3ea227192c3f883faa223192c887c57d0afe00b2886c6a70f2a0a74375510b90822282884c65b0c89) (q (ReplayFast.packedGroup 6 0x20c413486b522d6276451b8a1f1296282c51691210fa622040bb86290ac2193c3258afe9c1f1ffc3b5878f10ce10bc707511f8ed6219c3ff8e0f955a2a0c559c2c704d20d74559916a9563383c5334a7986921e3c16b843f064e447c8db4a5f806e00ec1ff925d156229e42038a5ea4bb0d44186525392760e02927c7ff0ec61a7443389d51276289c35b83870b2e2202923c6a71d41474e41a8abc928b253c50f8945075545ae34e89d512561ad417886ed06621ed28a6c83523a93b2e49f892f941224ba760c4e322393ab63c687b49d431c3441b8a889cef1c343c487b49cd3159c3348632931f28244c74e5986ea1fca717c5710b81389e1c089db93b6282449f4e0f806e00ec1a182cd060d369e3a587b89ab345343e94b7985463922576d24f00d12b9e187831507f92af63c5889a956728dc4a583e895131e2437349e58ae219742e0498d8f1e2aca361c6a50d8521964f28a1f13191b0e40687110d85161e2c3803700762de45448753248e1ec4183870d1582219458a4a5d8c2617e2432c765007200f4376869d10e621c443287e910ea1f5c3ff8a5d157a21842df4add9412276a55ecaab14c62af45768ae715ba1014163878309c219548e94a5d8ffe1d8c01c8037007600f434e88650fd61f5c24986570d6635646d38e2713b2287c516888107fe0bbc1bf839d14b902ee02080ba817b010405e4e058f061b526ffcdff0aa1231650b88c500d137fe4ce823712c224426fcc9d9143e28b26f9c16700fd161e2c39246941b26c4478ca2311e1233e5158a0d0fa5161e5bc8587119d36be06585589b1308dc656ccad11e9233e3d888ce9ac3037c11f4d49806a1654928811f136b26cc473ca2511cd25362019150919f1d4c3a38e1f22a9161e5448b79129a21843d885490ffe1c3438b86ed0d5a21cc438886510ea1e74425806d019e03c407a80eb0aaa233c25286631cd23b047508e0f136a161c2498c85191a30ec41483d5079a2f6c60b835d080610cc39249b582c221cc43892511982328c66889b50cda285c765890b0d32074411e48cf90961f5c3ff87630d5a1a743f4875310ea160c6b0864f10fe16f42dc8117091612848ca86b3005627644ed8a1f1412260c49f88cf1bf235246ff8395050637cc1838dae919f045c43f88751096233c61d83d51b122f6a467c8730caa32ac46784df0a052f8667e86551919233e4678e5902c235cc5f048cf822e1d4c43a88cf02c239dc1ca8283060e38bc6d7c2eb16ee2e246c4c35d0705233e017823f1212242c5128a17119e26d45f08d891cee020c1ca80a305060bac7174be190e621c430686110b8a13345f04d618b061fa43eb8d611d8216e47078161232a3ab426686111ae726d450b924c9ac3160c43988711ae635846a48161047e242c50b89b524a218343088d590b8a13348ca8be18d262f826b9c6ad0fd21d4c3eb802f1b5e37e46b980831c0a122c2df81c1025a0c246ff828705da37cc05182a91d63233c8b5833c9c0b37e401787ff0ec61ab434e88650ea6381435984a113b200ac50f8a2d11020ffc176830901460a044678df3144a0aa474ec933067936be2c187ff0ec61ab434e887310e2219492986b313b2287c51688811b5e3a7411f890b142e26d430686110b8a133434984c717c32f847584e9d9b5e0ffc017887310ea362472c8e9d01060bb425085b50146009401481c5119e066c51281d124b7242411e4daf82c2057474e85b51b5d494e2c187e90ea621d43eb848b0b7e0704096830924a6058472c8e7705da2ddc92cc4031711495e5bd925588062e3a929c02f047e24244858a25142e233c4da92511b12396404180a305da39da928c4d30c21493e6d188c2a49b242c11f4ecb9d9639a67118e68a31719545614e6990e638d6660865718fd388e32a865318e5387e024804d065132a607e813697c321c45f08bf197e232dc3338cea97e319a43368ca497c321cc4388bcd99fa2ee6655867319b92e9e03488c5142e24d419d4b9b99f6322c3288cce971b05a40a54b839a4233ec3348ce8954f462c467494d8e8e0d243dc894d154e10bc3a98747065603ac8aa4aa7885e21c43f587df10ea012c0268b3f15720f0c2198aa6929b2de4430874706921ee438687170dda2a24356875307aa0f741e6894d170639a48aa4b838e8e1ee43a980f106120c1c2328a8fa3220c9a4a6c6ad050e253443a8ab914ea2f34547494d8d5a0a1c34e887110ca1fa43ef807f01e215545c184c7173625340988ba7171a303c8d68c06974f2ee48d68bc2973721cc4388be1171a2e9c5e1866d17352e365e68b8c97c321cc4388c0f17e219b45f04b838fd21f7c71a8131129a19942fc8ca8929b21c4432887517062e345e68c0f180e20a44a64bcd880209a470f84651c452e3643a8c5c929b2e34163887110ca30c41d58943129228ac4b1894d14820fa42008c0f0f06225a5c6c35d06c22f325c1cb8d17722e0c5e1882d06c21e0c44b83ab1476397e50f89449c6b21cc43887e90fbe49342ff86931c6a397c6b382eb176549363f487df0cca17f46544e69a2da39a2925c807141f287c50787d2a487285c4da4cf1920e236651188d899bf08dc65cc9b5195b285c4854ca990e621c46548d031972199c6784ca9995a32a466f4cad8cd219cc65651ad90521e0c2ff85fd0cca129c44b91c50da9) (ReplayFast.packedGroup 6 0x1d8c4405121857e1c7a88cc835222b1e5c44c453f8e9214fa887c47f098939a645788b893e713844f94e05900e494a654c86923592b9e3b3921493f7137c4fd4a4390d64682392c8670e4928de163911886830d049094a2b8d3e457a512c4312451288e439910e943f20bc9024a1d90e247e250bc4d722f92856436913094271a7c88a49f990e227e2508c87515cd282e0218ca894131a7c7024a078ee64972502c8691cd1280e436923093e721ac8de45df8bbe45ea1f6c86d07d91ace34e86b2823b00c408e46d58d3e1b52136c03304d909be019826e84d700cc1354497806a125a24ac0350929126601a8498814f00bc05340a9805e02a2051c02f0145029601780a4815700bc0554139808604e209bc043026d04f6021813c8277010c09d4135808604d205bc041016d02e602080b8851b0114146428f808a0a3a145c04505150a4e0228292824700c4091449b806a126a148c045052104860188120823f00c408f49f190da4482258c047096112ce02384b2895f011c25744b7808e12da25ac04709691b5e34f86d693af28ac4eb4965946e2592464ca371191094651b825093c328dc4f049a7946e269a45aca05116925be502896e924b2814492491b940a246a469ca0511a5274e50289f2926f281449b48df940a237a4ccca05133125ee502897a9167285c4594979942e27c24b6ca1712d9248e50b892291eb285c47a48e9942e23a24b1ca1712f125264b189489283258c4a0493192c624c2482c963120911f64e9847c935f274c4d749a593a626924c3c9d3130d240e4e9890293ff28244ff49f79412281a4ecca1f143924f650f893c9343287c4d049d1943e27624b0c96113a125ce4b0897293eb25844fb49bb92c226ea4cec961133925fe4b0897e939f273c4fa495b939e256a49cc9cf1271249e4e78926923b273c48e4a01939e290a458ca25116125ae512896a915f288c45749cb9446272a4aeca2312b9247e511891e8fa728543e949fd94261f4a4b3ca110fa5259650587d28e73280c39c491394021ce2465c9fd0e7111f64b3847c9193259423e425192260942034c8cb00d1230e46480689183230c03448b9918201a2007c8b9001d22d645a800e916f22dc00748b39166003a458c8b1001d49b62498765100a141c04f830b04c21ada4aac95512c6290444b51c78efa1a7c8e349bf8ce210d40bc83eb0fa221a41f687370f961cc444b8a39145626fc31c43e990da0fa21f8c86d07e10fae43683ea87df21b41f7488190ce220244bc869112d18d643586348c7321ac31c463190d618c2319c86b0c6518de43586368d6b1a7435a46b78d3a1ada242c04f090945ae024916a96631dcc5984b8d80962e328e9c87123a52af64388abca41701249054a898d4e2a222c3c86f0b0d170e02785c2a27f21d489f522f859a48ba8f1c87123c5444e4379112a3eb21c48fa51d790e2475a8c1c04b2305466e026919aa3570dac8d551e590de47928ccc039233146560279194a3c3012c8f051c190e647028c4c8732311461643a9184a2e7013c8b95169856a45a28acc87122b10a7e026829e898b013c26244c3809e130a260c04f0981131e02784c6913b21c444e489b90e2226a44fc871113d22664388898914321c4450510b90e2442a140c03b0501192643986488c8f21cc32343fd90ea0ff2326c8730c99191643986448c9721cc325510990e64422444c86f1111097e355825e89131aa424446eb8d4e1baa0a6c04b0299053e025814e82a7012c0a9415180960542066c049019902ce01b80b2825f00e4097414b8096052a362c6a50d891b2635286c88dd31a9c37446e78d4e1b9a372c6a70dc909fe01d827e850f00ec143428380760a0a142c03b0509128601e84a0893f00f424f44a3807a128a252c03d09490fd643a83f487ef21d41fb43f990ea0fe21fdc87507f51b2e35286ca911b21bc446488b90de222a443c86f110d22164378884a4bf012492f4c5190ce3142681c8671a0529e601d8a788d871dbc361520990e648228bbc03d22ed446e01e911aa23310140bc915b223122be457800e812f025c3ab526b898a1aa424387f2a4d31fcc08a9262a4cf1d3c16e82db0fe649962bc857b0059498e3a792629a93057c6a452638e9a02748e15261839e072404680b2a22b1e0c36b499190d21e1c28f8897222a264292fc0eb0a4e45aa909c2cd01d603c41949161060d12162918485098546de3ec87e110c545ae04b80cc9d431a9c14e8ea098a321ac4368c50a23f20343888862a1bb1d9c13482f09f5b33ec3388b6a9a0721ac4348d029c1f20e43c686a70e1a484a558cab1009e17ea598c35300d52bfe65a867319d12ace1688417033e0c22558c8390bf617f424384c2955315bc2df4a9f996a19b467d4a9989d6032404e4a91901e16943f94a7980e200741414a779f623c642898fac94bf3d8c871851321b9252e80b8fd103ce3d02035c78d0aaa1ee200ac58700ee01ac58a898d0e1a29e400a83d514bd00561ea8587162a00f43618ab1079a2c04039807700ea2634386801500d60d243c78a790dda4574707832705861d545568a91129629dc219911e92971ffc34e876b10ce09a41ae8ab30d6a45ac21989d9146e2a7c50f894b141620a451683ef0fa622040bb86290ac2193c3258a9895231ffc34e876b10ce2aa45488b3106b6))) (q (ReplayFast.packedGroup 6 0x221a299d2b30c9e14cc665856513e64d9c319453383a2189434c92b310de193c4e388bd243628fc2128d1b18964e1c3ec880b11062fe466b8c2d18b205e421a835d07e20b0c398879b112e1d5c41488210a6644346985387910e1de44e3921b17f231644df8401175d312e9c38c4b144a0f1461653878aca0f1461689c518b14e161b5843d07e94e0e3c98843097e1b92959d381185a1984959538188224dfe1b5843d252d4ace435864f1a364c9c9594d3984d2201c35a4cd7a2ae27044359379110e1fd44058d39256621ac66b8d2b1816159434e937d86b6283a9b6c73707e1499e51b92668f971f2c44b526783a218949338d19262f0f3499752f9881a4be2636c817110d28de9b6839f0c4a193c0e88a37262a4c5c62c817918d94c5e1cf81d10c4a28dc4e3921b262e10c41b0817907d628541ff82c722b21f544438779175d4c5e1cf81d10c4a28dc62c93158886104498a9317110d4dee4118a0ea6f3205c20f8886a6ef1ca44405375859a0c229b9c2cd06554dc61668756a6df05e41f7536d985a4dae4209158a6d3100c5fc536782f230f29b2c26907012e563b48b94a6c71594319536189261ada63dc27d073931b663d86350d1631b29afc2d723aa4c4c3f281af07f928961b084311449499e9338d18a6a3476c3ab531b92921f4a933ccf716ce4d449339337185a193c21b8c5906c205e498d840307aa2fe2933d35f26a228dc99b840f07aa219c6168b091616321c5fc835b1006499c672856726724852933c80f10ea15bc41c86130bfa0f740a5810b06e6499c1fd535fa6a230b499388670c9e4ace5fc92b319954d7642187f2a5e31e4c978535b903644da9acc7330c614cce401876b26654d469a88d1aa6af1da4643535587fa06bc1fa5353906a22729a8ca3724ed4d3e045802ca69b1e6444c534b906e1baa9a4c783266228ec8a95327887e4c9a9a3c33f08e94d162458506a687210c3754d39905a209c69c53418f0e454a99fc133267b181c2ed533b8ed24a3a99ac74b081528de51b8b66a5b7058c0a54a37946e3462512c9c7117a486c51f8a150e62454a4e2c179144a18cc39889c4a5671594416835b10124ce49598630946f28dc67b52bb84fa1b1251bca370d2e1a646818d1b266e30b421b864f2676332c64383d50ed213845fc92bb10ea4cd295dc839101e184c43186ed0ade4b6c68792a50d3e32a435285f325754cee41688010aca0f545fc835b26724474959c72f0e664acc8a95339905a270445e8a0f147e1cac8a94b958ed62e5299bc8a31a2d4cd662c817908061f0a999c40711014cc634f8831141d4cbe68b932d9146346a995c81d025a16fa994c2dd07f131ee31a863309c2159c63d4c6d89c61384636532785ae102a7fbc1331fed4c961638405242d4c8e1669207867e0c22900c15323c204341fb4a37946e2d9a677d201046928de51b8cf699370d849034bbd80fa188a51bc44d0cc64c949918d19185a0d8421892250c9e28dc3cc9159103e20fc5de87f710d6321c6878ce50d3e159c9569214977b326c6778bbd242a0b3419f89c1064e397c1449206a64b48944388835101e226c3a587450f2e1a542b7861307aa1fcc95d84c3232a00a401585bf06ea07040d483f8a64731642079312a6431a7c41892aca63f1d5418451fb826620cc8fd531d86c20faa98dd15b07d54c660b4815092830e044a087d2a62f1cec3a18a1ca62b1f543ee889b0e960fd2989c79905ae2872988c81d025a16f2987c5bd0b764c3640c84a0a61715bc2de530980f2157a951c4172545402e80581db1ee14c1e0b2814aa60b09f43bb86caa60701e4311530188864bda97fc2c706ba0fba97ec79b0ead4bee0b98620a5f30b441fa52f785a2102a97ac2dd0c014bce13a8304a5af20dc96b52f1897e14f2977d2d90bb1102e2059184a5db44243a091a2a5d71fcc974c483093d4b9e41e879111314b9621f9296a5c7202450752e1881e47ba96fc6ed10c54b760118374a5b720dc35384bf0ade184c95d52d9894e1b9296bc70925a54b562b885b8a5a71e5437252d190161c243ba91570d8a108c20f83db259f095c13f51118326103c88852cd88fe1302965c4930b321404964c98513454b1e2ec92c5935e27f2961c7f90ace181c8d652c18f2220f437586e5257f0ad439052bd8ade16e295dc7f30bfe043495352b790164ada95cc7751026221295bc4250cbe222295ac869086a0d7444b92b3919e28e2958c3ff11014abe1bc86b4a55b22f44fe52878eea4a1a8d6c49323594aae3028852a553042c953c16702954a96160871aa5470b441fd52a188260fea94fc8c3124e0a2a94ec32b065a0b5414f529b8ace181c88e92998bb226ac4e0529785ae0fd294ad28f0c69255621a8955137d38161348e04a5271bc48afc76522bd46b632891ad13e54a4651c91cf13e54a3e8ce8880a51b1dac440528b881e0fd2944c8b111b54a1e4099136a50b024c0665283884a222a940c835113149fe1a3834500fd49f63ba9222a4f715c432252798f32475a93bc44d24eb1e6444f5273884a2222938c6b324df166492ec9a513b9494e2129156a4631e5c8eb52298bc6188290ac5670caa484e2708630a40b0adc14351f98aca46f6271863086970d3c1a5807ea35b16644d089c0a343042c0a5517d89c218d28bdc5770c89457e24986b2a263) (q (ReplayFast.packedGroup 6 0x55263d892a4aa8f36a42e88d92aa8b03640429538aa8703fc6a4554193fe25441f7553f9d6e1e9c72d4a0d826e2834305553d91b202daa9dc0d9010a074ca9cc0a32a6f2a9c11b553591e204d2a99c4f90b2231caa7ec6a50d5653f2a98d52f1a0a1be4687552f8de21bd4683552da28e24eaa95c6b11c0554a60ac8136aa4f25bc47b5525808e010c6e555238fc21fb435386a90bfe17f429484c2aa43165c5f4551f8e6e18daa8ec6a50d560aec14152718eca124c938551b9c06165470555198a5e4f22a8bc3530f7154564e788c2aa271a9c35485e3098954461a682c10f69543e2b39330a9ef00e4a7b550d947244a41f5550b8d4a1a9c038871aaa1303c42af55079d761ea4730550582ea01fc15e82b9060d540e0788558aa0319cc5a754ff8cf23292a7ec2b905052ee64478bf1177153ee1a187b4a9f30a2419454f7820a02348e154f58d4a1a9c03e871aa9e71f6444254f1938e486c1f554ef8d122da2a76c64b19f153ae3d880f70ab953a6409888ca9cf06440c6802ca9cb1e5c348910aa577206c95d54e38cd23132463c8c70c15538639d87430655537e4bd89b6a9bb096c1ba54db8eee44daa6cc1690bd6053aa6bc47f094553564b789b68bef13a42a145f18be217dc3f954d385660a7a371c6e10dc6218a8ccc16323315346129827ea99f0dc416d83f4a99b1b2c15d9136a8e71fe4a3954b5906a52d2a65c0f501ee11d2a64cf0b20de0bac84b4231809601241184a298fe228a2a63c75505b60b7451154c589265232a61c2b9050d53060138282a97f087434c4c6d882a31b251bc56f146d4cee90a865526751ef620891128f771ef439d87baa97b1a7c50f54bb9016444aa5cc165029946768ce8636a96f1e8c28d54b58886226aa59c681114152c60b38150a95f110c9a94a298c9a13bc51454ad8aee17e2a55c4bf108617e2926c8c5249934c641d8d30a9531ddc18454a788224e12698c8751a614f4e16782d327a552960998fe4a947036c19b80a31b4624caa50c369020e0e72a4fc8430dc952761b583f4a9371c1c3c487b2a9331e2c8eb549790a21662a4ac9ff12cd524e3bf9152a9232b744e1548fa916141aa46c6b30a02522e4c389dca9130aec143548786b62592a42c1310755520e2568a2aa90321c4420947f86c61fcaa3ec2c707d14bd63f8945725ea0feaa3dc4ed094107ee21b81faa8f31afc2df547784fa1ddc18254758ade1882a39c6f90d6551c6186830904ea0b4c016546f8ae21974988546d8dde1aca95dc777257551ae5cf8ba50ca62ecaa34c5570abe03ac2a35467821a043ca32c85b10aa1fcaa31c14f28c3043c08687f2a8bf12bca2ec97f11c5516e3ca8326a8b305a42f5814ca8af0dc416d83faa8ab132423c811f284a1252a29c6d3051951463bb86c4a89f059c15983bb07bd5136369828d096a25fc494544b923e0a2aa24c02f01ba22e2a23c6b9094117a636e85e909894fae9f588c0a81f0b040ba8861281d51160b880e72779510e2af94418f5e1eb43ab543f872e04baa1ec8610e3a1b2c430942328771dbc38e543990361b2a2a2c97f11f514fe29f8544a86f1e444505435892a25cc46b543380fa1882a18c0f70abd50be03c8620a85b509408f542b8ae219740c48646a8531f543f185bca84f1e64231889ea84b25cc477542390c21c7aa10c1bf0615507e26788c4a83b21143ca829d0dcd506e3a087550609506640b888ca82f0b044308720a82b057c07e85d10271504e310861d101e20dc3f954118b4216bc3f9540f86ce0db41ef53b981ca4ee2a06c1ef275a047c47488dca81704443f9540981fa047aa03c2570505501635e8282923b1afc390426b80ca0184033826b123a23b446a9403823a500600380a2a7f30194030800900164fe29ffc8610c454ff61df83b30fe54fee48e88d4a7f3028c9fbd38f023d4fd607f811ea7e714a42f984c0a7e3157c38384a0a7df282c9f6c8f327d7239c08f53e98c4e4f3a9f3c4c30e0e156a9f2c00701494f8e13793e1851e247c48a53df923a23b29eec61b0e22157a9edc47f221e1c2425153cd81064f329eccda311b54f5e05987770eae0bdc36253d5823a4e8409b53d386d200b29e8c08301754f3605c93cd11b54f3e0808181026e23d447f46bb8d7616bc25153cd9b4602929e5c0850146060447e88cca793022c07280cca78f13a4343864ca78b0adc14153c3903a04b41ce93c185720a029dfc1db02b24eb408088dd11ea04da9dec03d00fd4eee35f84a4a773022c05953b79992194c67a53b58aee17f2612c827104a30929d9c83327630d8439253af820204d29d6c0890171266e4e7899a8e0b230c4e7870492c3258447d53ab849e09aa9d4c2fb05014e9e6db837f1c6d14ce299863b25c111461b58450a74b05940a853a38f260a6c37553a191ce23ca9cfc1e71e794e7649e8382a737205c20a8365110e1d0c1fd539986b64cc2299c53319ed4d7e22c935ea72f0dac21e83f6a72b158c99f528d90024a329c9c3f707f21f943a5889aa7231d949b0538f91a623aa228c45105ae0ff29c6c4e10a0d4e2e5fc8d0704d22eba989c45926254e2614e83c2a70f042c0a6536786b60eaa9aac2d726a94b7e09983aaa567210422a889aa4cf1de44434d3186d61fca66bc60525bd28de40e87f28a6728dc93386610a65312e3bc88838846) (ReplayFast.packedGroup 6 0x135c7f684d91fe657ec2c18dc708fe17a46e29411094216c47be8fbf281e019407f811f11ca236435c86bb009e00f4030967d005a023c04586db1e46443c26185e30a163fc40f793acacfb17a46e38dc529420dbcb04c2c12c1159ee18e8756acf32184186567386ce00b2b36c51703c64f329ebc47f27ae59cc7f553d788fe56dc9eb966cace31b0425053d788fe4f5c773803d2bf612842c185b10d823df4b389674acef07bc05c5675abf616c42d5855901ea073ab38c04f00ca01846e38dc50a1614ac29685230eae3c8c12a80832ce2239446c80baa7af11fc6e38dc5093e59d47f580f1094256dc40c86c10ab214ac291808f27ad59d623f967389b256dc7f95671a7ea047c7df80fb013200b2b37c9091b46241c46c80610106028c16f82eb016e3f5cb3795cf1f9559be0e881e303aa3fc47df966f1fce13fc26484d31fde3fa47f6863b0bc61a52b37c06500c2016c033966f1fd2507c7f995b70d7e0aec0158280acdf11fcae495b72cdb3fb426d8ff2aa7b08dca9e8906ab0711fcac1566b8a5e59a60758558accf1da427086550a0159960b28c02875b0d841d6923d07d1598e41f8abcacc31cdc398898f13ce146c3d186d4acbf1e64231889aacbb063c0c591c2acb7137c280565981a6237405e5657857211c4181432d884a4792192c32d0e960c923e2c7c70f8a1ce2b2acc33221a3452b29c8891016205c5fd5651969e1a3c652564f96921a4462154e98eea53a2b26c8a71a3124160998c3083f707ec4828a4122a510f61b5843d25f1591e0b29647029a15fc322564b8d521a94251546d8eb651b2b24c0e72509591e0b285ef2b36192ab22c5770d02191287fc903147d43ee1a4922c9ee33dc487f851321f5590e25686f114555906344889ca7db03f49f6563f89a211e428783b8a813055ca044317862e12928c1d1830bde1fcab1ec167076e052ab1dd1ff136e183ab1cc49f2bf6120429e56378ede1b1265fc6b1197d58d646288dd016d5136066850b289958cea8a8700a8171304ade84c48227044ca05563189fa58be04180d101490bde17b8756abe7143caf9562daa6e0292adac0892b6957460ac95d0ac5717a43f9562990b2217c083562783da56d2a8cc2212a31589629684c0ac4714e410893c8ac4325fc034561f90a2183ab0ec79d0aad586e07580ccac330b34182430d82e6188a181c3030e860c32b0bc08300c2368c47380a5091e047ab0ac1732bf9584e09c96118a8a12caa93c59508f25054a938498ac1f05ccad2560d906e218aa3cd60905065014a3c560b8d7e1c72a6ad4d50c1558260ba886107bd581e259959f09315816370829eac0705d4310560184fe536c14155ff82ea218430f55fd8036004c601518d823a463411a55fb88fe127aafcc0dd09f60292afbc4fd2beb021405255f3899612baaf8c62716c157be5b68b6b11462da26c4c15903a6362409b55ed858201faaf5c65d2adf15c432553ed82ae4fb4ab755e980ba02da9c3c203270d579e06880b8abcb1c443b787b4abc7142c2a755e1921208faaefc0fd2b0d0ee62eb84ae875f0ee41d787f2abbb0aec8b355db8ae2191aa0fc047283d5766009801b00fd575e12b8374abab004400c807e87330e641c587f2ab530864ad454039b46500aae9c4ff0149574602181d319dd573e07a8558ab9b120425055cb919e278c36c55c98a52178c26055c7907220dc262491980ce0bac9fc826d1232246c46888eb0146001c08f55c587160a0aae1c2c10e3957066418cf30caa342a1cdc12f071a0e6c3f955bf83be54a2adec7930dcd56ee07895b7004a120405982f7288502460ae93f4811f023c0488756ab53179cad455b982d2179c30e55b78d7e1282a68c51703c602e2157c2af29a156d628980b8ab67079c05b55b180f602cc012849eab5f079c9d653eb80624faaad6c4790da612c2053c08309f6029aa8bc7732a2d56ae40a8888ab5305a49c355a78ade180aad2c03701da01faad1c5270a621d5aad0c4c908f212bc24a959f92d625da918c797114138d634592309c47120c2514b9b9c4638d45cd4e239c462e6aacec6870c890c5e33181af22ad0c3e18783170ead566e10c9386a7f7174409b53ab81e2024405940a981524fec9d54cb9846e32e430555998d7a4642acbc927051d56560ac810103a6362409a49b5823e26d430545ef8bde043c0a6559382162e32ac8c2a3049e09baac7c2c105721b12ac6c5392509562e2b78613101e16faac4c15701fa07ac9f7400392f647fc00184aeab0f08dc8c6811eab0b14e496655838b6a127aac0c089016d55fe40b88130505220e3bc87d9110555f62e88dd493af275c4f1557b8126470a9dfc0d3277d55d63a79574aaf30f1ca7e55778096042c8e18185029536160698d84aaeb0c2c9e28308aae7365c0af8e0aaae3055cab7c0fd0269325e3778c96aadb04548e15559aaaa3a942688eba96f355645bc8e36aad70dfc9d5556982c205746d6556791d6047aab2c03b006e0c2aab1c0d92ac3021405153c58d4a1aac9e2555f82de16b4311555d81c603546c2555b86fe2fa2aacc2ab054e385aaabc03500663892aaac4d909aa3a62aa9c50b2a05553eaa788c0aaa303640708d5ca807239ca01554f91ce048aaa6c39729f9392602280411aed38e671c8e61054a392271cc2ad054e38e2aa5c1750c45)))) (q (q (ReplayFast.packedGroup 6 0x3fac2648fe9062e3efc0ce8f7d0a5a3c8c2948ff12232142c03085970cb227240cf8ee7224313fc9e649c98ce219ac668958b19d5196604c8fe709a23fac2648fe9062e3efc0ce8f7d0b2e14b4791819f1dce13fc32c962f11a6272274eccfd114633ea278c44b04550c5e04c8fe709aa3fcc2648fe909a63fb418b8f7d02de13c401c87ad8582459a278c0991fce13447f580f501e20c5c7be817709a63fb426a8ff309e23fbc430955e89e3193c0e54317862e03fc04c8fe709a23fac032806101ea03c40758fcb1dce3c8c0ea961724b50c5e0328061062e3f2c27885e991ce5782278c0991fce134c7f681750bd10c5e04c8fe709a63fb40b984f11e460c5c47585e889e302647f384d31fda05cc2648fe909a23fac03080890bd2239446c84f10ab117a607f80991fce134c7f684d51fe6019408f858327fd0c5e49b80991fce13247f484d51fe613447f5806100ce14b4a75855d1fb604463ce833a813304447f484cd0996133c7f68feb1fe617a404c8f2300920b048a4409982223fa42658feb0bd203d403080991f7e13347f683170b623df4032858301fe047c2ac850b11ca236404480ba8bd3026418b81111fd213347f685ab0bd10c5e0888fe9099e3fcc2668fed062e59e47e5431782223fa42658feb099e3fcc18b80991f7e01946e38dc50f5a3a74773918703a207640ea81d71fe23c8c7f280eb24be14bc2ae878f2cf53a760888fe909963fac07884a5093e007c0888fe909963fac2af81111fd2133c7f984cd1fda00f438992328f5b04447f484cf1fe6132c7f5806100ce243449b87ad1dce542424f879d0f6200947ed8b2905be0cf23d6c7ad1212368c04c8fbf02223fa42678ff309963facab1855f27761ec47eb82eb1fb51eb648388d901323efc0888fe909963fac03080eb1e4609ae0ea958082d71cec3a58304813304447f484cf1fe6132c7f584cd1fda0264ae684810d5a1afc24f8fd70b0616c47be91210f623f6ca0d923927563b9a04cc1111fd2133c7f982c102d6160c0888fe9099a3fb42d88f7d1d3a3f5c2678ff309963fac6e38dc504d61ab435c91210f621eb47ed8757013248e477382cd165148e60328061123144860888fe909963fac03280612a1250c48908ee684d705ac0888fe9099a3fb42d88f7d1d3a133c7f9886102223fa42658feb099e3fcc032806100ce371c6e2871d0e421e743d887890f5e3f6c3ab809904d62ca40cf82df24723f2a9eec937121909ae0888fe909963fac2678ff30e421ec47ed871d1fae13347f685b11efa160c77382eb27f209ac1bb8175221a0f7a74ec1111fd2133c7f984cb1fd6019403080671b8e3714add86bf05763b9c9ee871d123a1e743d887890f5e3f6c3ab825505020a0c16f837728063a729eec4cd1fda133c4308ff2a7af1ec4a18514982e603d49de43178d7212920b5c1111fd2133c7f984cb1fd613347f684a5062e3fbca74816b17350c5e97483170c7605d4311861d049b20e4301416b82d601e48a48623225e1c442ab416b8ab244bc9ee411188fe04442c1849e822309347df93d7022205ac7f984db1fda4f9c773808500ca0184afd96750b6213c47be88dd11d24fd29f3c0f12c6d17a62d881c882d705ac23f8111288e1b6c6e38dc50bd20b543ab4b2981e202ca0b5c47f0222511c36d824d1f7e013c01e806500c2371c6e2816b1dce03c404795fb094200b49f380fb0252142c294852d1efa3fc4a068f2289e3142c294852d1fe259dc791416b849a3efc042811127ae3f5c027803d00ca0184278850b0a5214b47f88f2303de02e446e88db11b223a46d1890727ea3df4051823705d63f2c7ed816b0c7f0afc90e44f188fe128408884f1232917a608885232b9a1214278c7070aad0936088847f009e00f46e38dc50bd23b9c31f8f7d020a503c7f684db1fe61b6ca2395fb0b520934016809b813602643ab424d88fe128435695fb103204447f684db1fe6511c36d93d71fae371c6e28023049a1fcc12e87570a464b3427886430bf909361268b28a81f11fc2d8849e8c7f17a4773863f1fe6136c7f6940f02224f5cb1bc47f2bf612842af95f7903258daa9cc1d103c63c8c2969284a81f11fc08895c91fe24f5c7eb806500c203dc07a80eb1fb63f2c79182eb03c6020ca9c463f8bd2045c31f811108fe013c01e8dc71b8a1b6ca0794470eae0264a08c2d500594f4607a855e9653018403386dd2b8e130c35d850b0a5a3f6c79182eb04da2ca49e8463f822211fc291809b2bf64b34b3a84f10ade18fc98746db8db614ac261540f8bd23b9c08893d71fae11fc03280611b8e3714afd84a10d5a206408986dd2b8e1aec890c9191fb51aee3d891208bd304449eb847f009e00f403280611b8e371404680f1016657ec25081a5033e1ddc40c8f7d1f961b149f3852b0a5214b42918ff11e461d5c0f182cf2b0e03ec016411188fe013c01e8dc71b8a3fac26b84d91fda3fcc2f495fb28221aec08895f71dce0234a07802cabef371c7f584d71fda11fc26c8ff30bd23714afd94110d7604442d58fef0b623df425086b90d5a160c9eb8fd7009e00f4032806109fa503c48c802d1fb6026c0498099057e2e2c79187571f9659b436d8ff10bc6443a35dcfeb09ae3fb4afd85ab1fde16c47be858300ca01847df80ff023e23ac46986bb2bee3b9a35dd3d71fd6) (q (ReplayFast.packedGroup 6 0x5b2e0e780ef24c15b267ae904903b63fbab63c27900595b16240849ead8726742a756c1901a1c2496b96bfabf61b22b19c4d92c655af60b7812ead77013c25e802cad7346a431b56b78dde34dab5ac327064a1e6c94256b3853a516a9c4c845271134a637a8d28ad63159431b56af8096012411756ad864e482c19756ab855e1b7c3625181a3022e3430156a990d6159446755cb90661a7c25695cb13fa0e94b53c9af0bb95a96065822ca99b1b2ca66827ead47279c36c445386d6114c1fe51eb8f3647aab50c3510ee61ee2979c2cf25e55a7e061853ead3b040c0a6569b86c205e42b38d5926395a5e3c783430ee61ed418286ed04c25a5ab4cc2d5052e097a2e1d10d0b8645cc32556978ec61ffc35a51cd8fe20da48e6864cad2b5a4ca7386470c9215fc277802cad2715f42768644ad2313b427794e7005a049c0e4568f8fe21912b46c2d106095a2e3b88abd0faa221aaa0c86d2a814ace160872088ab4acc3a58454ad1320d444d56878f1e0b341a18773064e4644182549d85a25272b42c2cd0ee61d5ab41c4c122194a56270865525295a0644588890e761f5444d5677880259dab3fc77905a2480aa3ec35d080251f2b3ec8072cf7253cb3cc93d070159de1ae9675858e0fa4b39c94f2cdf24f49b2c80726c9572e34f95caa8f30b04a3c54138d4e504a654c69f195159b62b7930eacb30784b2c55df82b2577a054c2a301510e6e0b6839a8007011c001558782ba561a94dc82525354cfe419933ea67321a499c534990d24d22935c04f24d527ee3af89fa94871384521512181a244826c4c1011b11589e06b9626aa4f1334a9355b3811256ca0fdc67703f5538ea718c4ea87b0b04a1e539590664e524e2c671138925563388954a35b20148d6518f8062463ab0bc3612c2d3fce2668ff2accb012cb325657857a595aadac0d72b69534606b94d0ab5b1354ad653fb82b64fea053c0d7014d55ae151956aaa770564a9d55118ee65442b1bc15d023d51161609444a8a70a9ca2954238582508a299c6650a6528963388a24a66f229499b48c98d422322128c6a304a111f6350847c943f1e1450f4a1781c6285a9adc16926b5582e15d960a867b0aec19e540585765012ae2c2b92b89247615d891cac0b0ad4b02559d89d25672a39c75b28e555d639e9574ab1b086cac6543f82da50faa5ec7852979526e3b7949aa74721149d153a9856e4ea25cac75d17294d0633c9340942720a45094a0b82ae282a504c8291411177e24185dea9cb1184a725437907a50da982c81b2609161e39f8586ac571e6c065832eac2f0b1c21983e888ab1154a4e55e186d259ca4dac15f136956ee1a19374aa7310b444542418486090403f54dfabf61b928d8d4df198e46c45cf876b0ec2333c665881327f128762218a1ca36346c4667876918e554de41f9158a9d70f145f351b1a9be46c466354df8eca31caa07d22707dd50368a28896a7f3109488953e78e2226329e6c8450dd548ce15e9232a777128401280b2a6b717b40a7460d919e250c1d446098c120194306525b89ae038c45c52398a52131a2d4c5a90b6e1fca8c3c79b27914526a6f860a9fe7172c28784ae9fd309fc9ad82809fcf093c1364dc7901a1b12190c2d90642025a46ac6e109851aee075852f0cb3086c94244918f36150219ec6bf05050c5e3b987b681771d2c3aa854681330c5c7df80991fce13247f484d11fd601848a48ee709220cf47be81a91fde13fc32c85590a1614b479180832c5e4f6405d465981323f9c2648fe909a63fb432c8491067a3df40b786210bc63fc48a48ee7062e3efc0d48fef09fe13447f5806500c203d40758fcb1e46078ca9b962e892345247738659062e3efc04c8fe709a63fb42648fe909aa3fcc2688feb00ca018403386230c3601e40b985e31f963fc4a9c9187120e243446c893709223f6c35d81110ab91aee04c8fe709923fa42688feb00c2142c2968f23010602e219ec65901323f9c2648fe909a63fb426a8ff309a23fac0328061067a00ec15d86bb1212235431091670bc603d40758ff11f963c8c48cc1e30469235604c8fe709a63fb4032806102e63f2c46a82348d77160c8a48ee700ca01846d188e70d76047c16f940091ab02647f384d31fda05cc7e58079062e3efc2648fe909a23faca9c8ff10a52156235dc0991fce13547f9833d0576160c8a48ee709a63fb42648fe900ca01846e38dc51b46239c08f8123000e0ddcae9948904fe3fbc35e802b04ae167cb15433d8b0602647f384d31fda3f5c0ba865901323f9c2698fed09923fa426a8ff309a23fac310833d1fb61246a7584bf0d750cf68a48ee701323f9c2698fed09aa3fcc032806100ce0bac48c86ad092202ac46a941712721e7419e514981323f9c2648fe909aa3fcc2688feb006e03c43d680991fce134c0ba8fec8cb3196404c8fe709a23fac8a496691e45452618b8fbf229206b477380991fce13547f984d11fd61964a7581a31f963f6c0328061047e2424485966f1b4658ba8a4c0991fce13447f5865900ca01847f795031dce13fc2ac80f501d63f2c791962f13932a9c11f465981323f9c18b8fbf09923fa42688feb00ca018428585290a5a3fc479186591f96078c11e890711b202e400380831dce06b47f781a51efa165cac34659862e3efc32c81a31fdd196604c8fe709a2) (ReplayFast.packedGroup 6 0x219c1cf82c70ed651f41f7817703e207b48968cb7191a137cb8f8d152caa507425386ed0a4234e43c08d0d2e2a346ab8fc69f2e3d5e062079780b003103c9bf57ff8cd22d72228c19308a15ff6aa585fcaff71be468257f99962339468784e30cce4a6e256929aafef0b3419f96b2afeb31443fd8cfb18ba2ff45b58cb51a2615941ae96e126f62702bf9c75b13fd5fc60608324afdf451c9b757ed8392073c046819aafd75e0c03f57e981360712bf3c0e701995f96420844915795f8e6458cb50a963462be8d7d117b55f860c992a2afbf211c2bb81490d0617f2beed19106515c6e1b6971aafb71ddc166878f06865f663dc950306115f5e0c497caad2f0b34b4b4429902e1de42148886afab4f2418457d38eaa13b4277956500595f465fc854b17bd5266340949892c31a24a13467b92c219eabe7c83f0fe55f3627486870c915f2e3419188af93484450157c79a422dac33c8cb4ad8f5e0cb6347cfa2521f3c89157c58c8a06bc32657c18cbe22243ed87dd2f815f0eb2287492f2d5f060c9865f07f61d5432557bf807600e41ce430d861a08aabdec7710cbe222abddc685246152ce41f94b2ae0305dc896569d82c65a72a6fc78929bd49b64c28add0d3a1d94b80926caf731bb4383915f18a95ede4538baea58719a496154df8e0e537c89b57b581960c92a47c76509261dc4437878f06864dc416684dd28360c24130809f291e4d82bd9c67719b95ec634e87652daa4d82bd7cb4b09262d8abd6c8a717f147e633691f8af2b473c9ac51df8832477aa80c86d22525e52a08d2092822192aa7fd4ff0cee5402a7fd4ff16b945168a291bcaf535ea4bd686790ce232aabd6ccfd0cde32dabd5cbef17fe19b45ef57a996da2d843368b4ead0b1e3cb4257a78bfa17ec2bc84c2af4b0b64b5d51ed90e21e648f657a3907e1a0444e57a18d0a4452230c84108c25902bcfc68f11395e765e9937d18295e6e3038ba2af331f6444357978d02475abcac7cf119d5e4e38387b6aca3199466e8ec12ca150462be857f28221d5abc8cc232eb63072bc7d651169e1a2c5ae565183a21a44b284ff78c0e3fdabc6c4a7095a4434689445986ca104c22c570d8aca5b5c24981772e1a4e32bc5c49318a95e2604f8302af0f05e4b6b4a19a90e286222cc459252d521e4139486a6e31de44419370a48b22c40ab9244aef720fc3cc977a88c7118c3489436af0b45fc30d577b8d1e5deab84c5652e115e0e01e803b0d955bce3328630ad8f5b1cb795781830e0fdabbfc7fb092649bca39577d8f325dee23188a0a35b15948d6577998761944627518d83b24632bbbc2cd26e65ab49e48253060d5dd60b6812eaee728bc2499771930a1402bb7d3b903895c56383941ca6f71a7c9bd543984fa50e4b8a8c7aaedb268440088670d3a457c2498a0f109e16624cbc8e9132d5daeafd91368a0b15242824c818cae194c64057698e9a1fcaba5c36110025d2a8e6c36723995d9eaf087f2aecb200443385632e0d170eb4185c32d251f3e39a87cf07d15d8e2748648ae97158cba55761915e2332bafc26126c15d762e68a0eaeb7199c76057598ca64d8ab58c6532d615d5e0e9962ca5430d9495057558fb6192aba9c4932cb52eee41992de88af115c1fc4bb7976e1bbc5dd575189765d3e41b86e4ae5f124cb97574d89be27faba5c8330e492496492890cae931bb4a0e5747809a013c37553b1904e4ec2ba2c66f23f15d0e2708504ae8305dc31b573f932a153ab9ec77d0dea208c36b573b81725ce66788236ac5b021406c962ca31b03fc0ae918cae6f00c401a859cae6b19f44e58992adc305e4b7056a7905e1a7c2718667095a5a9c48957078d3e5c1ab4cc36d2d315cce014802b1cb1504616c9410ae63152cb2d525da4ba1adab97c59d271a5cb608b809f03895cae24988050d3a1384328875f15ba26144ff915f0f3e1402b94c45d27115c9e3b386b2ae4b522c9c657238d3e1e144ff57218aee1fcab8fc785117d4e36328938cab1f109c40d827d18f6563c18180b122f15c760a4822aae370dbc01657198c6e1cdc1f657038ff65c0ab8bc79b09d21d5aa39c49328e55c3e328970eae2b122c08b859cae27124ca479472ae231fec249947324ba1672b87c75b0aca1fec27084932da251cc0bb89dd130e2694283970d8b3a027c08b81cca81f503cb6b570b929e18dc3998a0eae135bf4b6b5707905e283ab82c9d111955c0e34f88232d515c0616189feadff041409756fd90da27044e38a0f24361cd41f856d78ca25b5ab7dc0af039546a632884e123515be68308f4503ea3f52b7bc2d50532097ab7ac03b006e0c0a22fc79908be442ab79c49f28714cf6412933cade3127c98256ef8052066ab76c113033531ee40d8c7aadd71944b69537d904e4df2b74c0ef016546a68d496d6adcf410480881eb1f915b963b689feadc73f3c0fa8f3eac7b3cec7e581f520953e26085963c9e833d047e881f520bd3c8e7c48ff103c63c8a7c4c1df03b63d7a78acf791f1207d478a56e18aca19bc2718638adbf078c79054c785ae0fe2514d4c714520feab6ec7e30c995b4e40284932da65b5e2b296d6adb70d6c95656d995ba261493656d789c218dab68c6512da15b564b289d4ada7524435b44818902128ab68c8050eb61be42b2849309c21acca488636ad9f1c24b66c8370dcd))) (q (q (ReplayFast.packedGroup 6 0x2fe41ae888911161f6c3a087790c962ebc9c58177058e1004c0ed67d07dd50662159418b033494c1b657f5941e2704318576d861a5db4befc8a719ed5e36065879b23d65e063aa832aaedb0db418684452afd59d63b2936122be0984376816b0f69595e2009674aaff10948ab8cf30ee24de45f7903122265db4b3b8ba506a24e240dc9657140e44f4167957eaedb10d45b0972d848a4742a4bc493292e457a963c869258d5c4e3b89378a58f1a7c3c19494a3bf0d7441088690d3a26261348940861b0db43fd884b0b0610949b58989088e477c1228c5f22b6346c963865f03120c34a7481c919d6343464681170ac6181ca39849313ba26942cd5711904a181c3fd869d0df2233cb87ca1b10a54b1e9b58cfd0ff60db44c48447048a477c62f915b1a361094963864f191a520ca59d1571a19520e3af84e10aca5b44b88971302ee5cb2963d36b0ff60db44c48447048a477c62f915b1a361094a748d0d2e1e32328adc4250ee24e248ab9379176a34345ff8c8d0ece09a4200835d1c4e4d824c4c445131140c63b8888a93134dac1b6842513124dfc62f4f5b884a205c4098bff1a1a1d9c134913b191a193cb694989a6d62db41b684250ff621b47618d1b2062197ca748d0d0d3a26246758563104a0f145ff835d12ca27544f0d473191926269b5836d16da3b0c8188d1b0cbe44bc65b8781084a53a4686875b0d3a21b458c8b1d2fbe199464684df28e6152c4ea89e1131222fc4458f5b0a3e0b0c39d80b5065d453e8a389d4a0634dac5b68cfd02f215949b587fb22b6271c90d89c110da0f145ff835d26f63454bfb8bb5058e10049b74f5b85120a74b9e8d149d8710943b8937922ae222c5ff8d0d0c9e197c67e8c8d02f21d94b69826104d22ed41a8938903720c0a746c65f12bf205c215888888ab52cc3a49644887721b474596fd141e18e44a7936c86db11141b6843b08aa114462e445586da10ec22a8d21114e346441087fb1096160c4af830d19d2158c122938917660b1c0c48869302e0f146458cb517fa1db426f878706ba525434e869f1a165c54689495f86da21cc21d84551a42229c68c882110d21fec425858316d610d41e28bfd06ba257c30d8ce90ac6181c33b8e8d21d23a2c34d8a0f09d2253ca3e96851765257e21d83c517fa1154690836d114e3464410895e9d7b078c7ad495f869260646908b6b086a32d4be397810f0e225c5d98a39225251f21b6c44508760db4c008c5c86db10ec67d856508aa34844538d1910422c5c58a87fb1096160c1e28bfd06ba257c1b6861b19d2181c1a483cb07923af406594e100d601fa75eccfb1a4233a43348869196a1a4cbc68ec3258d0db63fd843b08aa34844108cfb0aca229c68c83c517fa257c0a4824527122ecc20082c706ba21a458b8b1506da0f2c68983c926f6253c1f78177044e030403f495f86ba33ec5b58fad086a05e4b7e86390e5e1ccc95a44558876210422497e5113622749128d190ef61e5c3328d130dea32d422a97a319d2158c303948288ab10ec4af8c5d081e11524afc43b1082112444d8797244a344cbf28d190dea22741e283e119f615944358d1310461a7c65a87fb17fa5fd41ae868f119e33a44f194bc8877111421d45218e0e1ed221dcebd1152228c21d852108a2317a290c841206110ee4518ebd11524dac425932f0a4207441cf8583048a0c3467583c508762ffa247ce8b229d10ee1ae9389176a101441286070ac6219c3fd8c8d0cae4a343928a2f145a10ec56e89a1127a2764b83895f2eda16641c0885312f2123c15586fe8a431484675856310ce1fec1e28bff08060d748da8c8d0ed222045178a2d15ba5c1cbb68d152e2a3432be4c4052f924a32290c3490a426066897912d035e068c23a4521878a2ffc2018b6d236a5e045da928d145e289c56e898f0a415e062109654a36b195c6464ebd888a228c4548ebd236a5e0462f981918b146d645188a91096160c8da8841108e33f45b68ceb0d2e317c30d86070cd610f420783c521a22ed42038bfea36b40c467e8c5f0ca60dac21e840f176a0fdc0bb83c517fe4ccc51389bd22b75b5c6465031957a226c8da8c589d7b228c45488670ff6212c2c1915b0c3640c4122981d265e33f467593890aca194c3038825176a0f14202928d17fe28b41ae8a0f0cc63af2c0ec841157a4894a7297f919ed40c6425858322b6186c45188a92f4a4cbc67e8b6d19d61a5c32981790c0e19ac8189107034606bc8e857a590825d6644d889d0f2e1a528adc8a31152212c423915b048a05241e2979f265e33f45ff865308060d749c48bb5058e4ccc51389bd228e0fbc0bb822b0cca1a347608cb6a71310841a8847486db4e241a4910d06da0dbcbd296b2a2b7211c45188a910ce1fecc0e936b19fa194c0bc83c517fe100c1ae981f2f525d648ad88bd07de28c49bb581f8aca4dac3fd91e71a2a32349bd89c12dad60765b68abd16cd606e44087272d6160664208abcb02f1a1cb52581586920c92bc0c36b2f01604e065822e995b32b409d58118eee4642c07d12f034644b2c06c74b0611602e2a4851eb0131dbc89b58078ee60c1ac02c6650c99600e0c884ef0c995f7e2bb91890c8a5a540c887550e925ab614b96ac861b1a0cbef818902920c32beac33f06124f249b9565586a21dcc91782cd2fa914868a3835d0806) (ReplayFast.packedGroup 6 0x209c43696fd112e43a45b587870d0e32d250fcce90cca2bfc33b84e916d61934122822b0afe059c0a745d98b0a123c69088a71a3217647478bb28bb316142478d21114e34641868c31104e160c2ec8d1310865e143c48a1f083a2ff4b3b98411a1514863b78520943f322c6908cb50f0e287cc1e869d1cc6342c200876f29be206c5fe4a1f9a4232d43c38a1e8bb3123c2c28d21061a30c434f87830bb2322c7fb83ff035e585c8968951307a32d27fbc48f0b0a34844538d191fee603c8e84ff78b0a0c34618848f1a42322c3c1869f114e34644138cb5307a287e51e88972e5a5f1a2ecc7830d3e44bcbeb8cb516d64d0451e983d1915161624783e7143e61342c287890bb210841a893892dea0924125951100fe228c58e45d98bb2228cc238bb48b0b176442585830c360c34c218585271209149d288a319d63fdc5b645858bb2228c2c28bb4943f123c1f38a1f2caa613642588a9265d59564518b19163a59543c49847176a4e24124824b2a2201fac23c789080a161434e8e631a1a61063b78707246d59564518d150d3e16145da8e8f88424e24122980f2ca91616413886d0ff6212c2c182c7080a0fa44a7921b127a283c519928d0b0a1634747841d07062ffa747d0b31f3a05bc3114a1f891e17661868c50891f0f9c436830d0ff64894bd19843091e30c46898ce9184a158c46789a913c6611c68c86f5143e32d43429276891f212c2c197a30c364894c21886d0ff6176441388a91d1e343c67285630c0e25944ea899f091e2ebc21090b3080621fc5fc85990916321c98292931a0d123e43682c7080a123a747c86d0bb2209c42585832f46186c912878b23c61994342868930823a3c210835127125bd4124824b2a2201fc57896fd14a9610642585830c36610c43682c7080a0fa44a8894f3076338c65287852dca31e22ecd7a3244a610c18687fb1856308c41185630c0e233c4d488a9185a478c33286850bb212b460e583b8ff660eabc2c5770cfe44b4a3bc189306d40a616694769d1f212c2c1861b10da2e8cb7e8b4287cf0c341b08c3107ce5e8c628c8a318650f9e186836106ba2f2420e884b0b06186c6118607216622a4202887f07ce30b45bf902921cd10eebc28c5108763a3c62e8c4f26f652164518c5ea6f7159462e87fb244a315cb81937b13522704a42975b91523162a42c5652cc6478c6268665267e5d6cb274e8f8876209cbc28c510ff6160cc208cfb30963484c1988a716d63464122938917662e6cc268665290a198c7475485858e1594b548a0f1286253c1f88177290a08aac26ccfb306615945b5824527122eccc268bfd28fa253c90d8a0f1482613e3958896b09b2dac122841d23a1612e2b288270ff6489468997031352286cc238d190dea456441f8ce93093181c4295847a44a344c413884b0b06598c8f18ce90c36199430396fd0bb22dac25686911969610641387fb1152228cc208d1b19fa2c6458e85650ca61c94201840517fe2ed49c4824904960f4403f5841904e1fec91297910aca194c39283ff080a61045d78d0f26f6253c4e0951f02f22d9c1229346b0831fec41392252cc6478c332983130866102c22c2452711610e42585830c361a7c745860719c561068f186651096160cb31861b0ca615943fd89fd117a3b04c21978eaf23489441387fb1096160c67b8cf52cc6478c34f861b19ba19942b186072dfa27f45b089af0d2217642568caa88775e14628830d0ff6212c2c18c31184e30542b288a9114630b461992252cc62af48f18c2b0c36308c40f866526f6181c4e0843b2f2205e43488b46af0b0c34c20884b0b065e141b08c5d0ca622a44518c5918be598c30d8c4d3087181c33190e6af0b0c34c2083591096160c6188c150ca60d745e4841d1152228c6168c33157a478c43896630faa1f84bc28c230c0e439c859840507ce2dfc814d02903464e22a8fd51f07e161066278361184d60fe20c818707f160f643682c72dcb137cb72583b8ac6181c7458a0eaa0315943c388971472473ca8091f907fe193c44558398cbe44ba949c7fb252560de42184bf295660d6ac98602b06719c4c1854278cca509ac18c43106c221b42b28179230a18e4c17c7370e66356450a489f8f2e1a4444f56fd86c2181c2b188270ff610c499f8e8b25894616218836102f25bf2636c8a718b1105620a91850e8631b2c16c767122560ae32792b8b053229c686581f883e455aa96c9db070d525e33281770c9947de1ae82c704d20fbca968386980710d4a3e436d869247da186c30d114e525c1b6842526fe10945578aad18b21dc46015819a9d240c468357c199ee33cc4099112aedb1064be05497861a229cc0f976d0aca0db4212830d104221a43fd83c5303260ac34e949717f260941ae8baf12ca1de44ea975ea92f1fec1b6830d1042607cbb69829078a6064c15869d0c9e159421288690ee260b41ae896513aa267ca4b8ac11586300ac16c36d0ee20f142128a83150a300e22283490f1e26343dc847507960b04601582b884a341c5fa8c83305610bc21a972d16c560ae1ae970902f22d8c122844723a160a6c0f976d0aca0db4212830d0ff653a48188d07078a2fe4c128baf304f1de4445575f867e0b3464383050eca5d7ac12c40123bd608eb3b8bf8b0430b1c4ff581f861a229c1b6865f084a53a48188d07078a)) (q (ReplayFast.packedGroup 6 0x1c3c50c8558848f1e24421974704761dc49bc83e7061a212c2c18349131a14843878a19074618347478c2b104208ec3b8937907ce1fec5158e9115a62f7c657807f304a091c5cc842308e93a4621983610cda5402515c3e72afe08ea306c58310960c3411d83a30f120d24290884307ce10cc1b08821244a21b43fd8a2b097e1bac144957f30662d8c34e85650c1928ae21986992f523a445158c2b8aca55fa515c43306c221b43e98a0f243628ec44b87310f0e0fc45a7817919550e8e3b89379131a1c3c50c83a31d1e30ac57f43a38ee21e241a487b90746156250cc07907bd26b6212903087cf0f9c9128c5714323164a9b8c4d21ae49dc30385630efa1bd434f830d182a209c3fd8665145612b4621964f0d0a4cfc62789ad1352279cb5483a12e79435e11d83e7244a315c50c8c590dea54dc62686071096160c30d90eb24a61c6250cc23b07ce1094b4543e798be28641868c1507ce10dc5a4823b18da1dc41a4878f0f6a1ee46d7d0d71b5e123a50cc30d182a317c1f38437169221a411d87fb2536313c2b28a1918863a3c96c8c4c9433317c636929b189e138c62f866d0f0e15941868c150f2a21a4413823b0ff61dc41a48a190f6a1ee49bc85210dda15245e98c5506b61a74a43896713fa27544c788bd0a3e18c405a8591245e5c9c5c4529b861a305462f886904761fec94d8c4d0ac64b663038c6d14331e54413877106921ed49bc85210dda2f4c62a869d1432214a94dc30d182a317c1f38437169208ec42585831d1e2bfc6368c2b8ee230aa1f3cc5f07ce31b2747c68d01963a3a28ec67727290f9e62f8869061a3054413823b0ff61dc49bc8bd306b60f9c627856525b2147462b869f0f065c0c306929b14720a246218897069219c419280cb16914b6662f83e7189e0c3460a823b0ee24de45e9835b10d2209c42585830c363134a71983b1382595294dc869182a209c3368897147628e4bce91cf0d3a46f4c158c548a3b210c3c483e7189e159411d877126f22f4c43483490a42315434e8a8918750f9e11d8771061a30543fd83e718ae0d243c7898d0f72123c0758daf0ee24de45e9835b1692147462685630cee4d2286bc07b01824a7228ec77106921e3c4c687b90dda60e45a48c43268228f44f38a1305120c9c19282d92c350f9e1868c1504761dc49bc8bd306b621a441387fb1096160c3c483e70c3631342b186071d16233c3068a1b0512214c37687b50dce11bc3ea911287cf0c3411d884b0b06210c1f3851d15fe30ecafd8ce321b63154249865f21ad436e3b8881329bd2a261868c1506b6209c3fd94870c1a275414497b91511338e32797d698571e241a4898d0f721b84bf885588a3b30545a483a32682310a1f3c843061a305411d877126f22f4c1ad88270ff628f451d8add1cbe0ea41448a890dda1c1c62a915f18750e8e2bb867f306e44b211dc30d07ce0e8c86d823b0a3a30c4b96830d184e1fec8f192252cc619946158c2319c61a4460e84e32535338e6118665184e194c2b28b4702f218cc4e09765182e0f8c99d451d87ce0e8c11d90db10da0d8428e984b19f514761f383a30a3a10c411d90db19c64894bbd88a924ee33dc34897f899c722a45b3451d88620d84413823b21b621b43fd879d23c65e4491296630cca1594c2586530a3a338c348932106924b62990ca2d144e283c4de9358a5b309149c4847507fe4a344408bad17321c8cae54ce38cca2d9499889c1242a2d2a28ecb5d19c64c84b28423b861a176486d87fb104e10c42198b6d1a4233f428e984c847308e402e823a8a3b194c1a4851d25b222043b48c8ca5b30ffc12284748a3b0d243c786530aca0d844368a2f145a289c4c79331141e26f468a869d0e661cac68686312d621dbc383866502ee1edc2a48245045a02d40658cb717e2147442192d8a1b70c3486d937b2dfa30c461185630c0e590cb96c8a91859590e8f192250cca1a146158c1d0f0a12b4b218a2b18521bb43b7898cadfb4dec86d84312dfa25845b556fd8ff621b41b084312dfa22a44b08b66adfb478c91286650d0a1a245b28b5d169e158cb51c7852b954dee18685d921b610cc6908ceb309a158c219843116da0d84413886d0ff65a8c68a9707145a4deab51c86d26f628b4507869d1a1a52163b7870713194dee1a48245271211d45da83ff191a195c94650db861a436c618843108662dacbbd8d20a1b75e8cc26830d18a2212c218843316da0d243c790daa67b0d042ac50db8d0609140c4822b08ea470420e8755289e0c9a1d1c3e7061a317460a88671fee436c6278565290a478c9bd96630cca0e8c626933d1352473cb2ac9f318755216bad8c5ca1b7219cbd18c4d21b65d6a9bbd46102a5436e2b1830d182a209c3fd91e3244a1994342868918ae310c5a48785095a572c99f83a12d4626b27fbd48518b93a3e3cd84bf017614fc195834928612bfe42186830aee180c2fc8a1f8282188a2eccc511861161689488bb26ee0fa221dc8a318b90f9e21d884b0b060f9c62e85850c3631342b186071152228c62c8c5f0f16478c91286650d0a315c6218785095a590c51590db18aa1bb491c876f0f6516161f38c5d08765e8ca42448f864a0ad494e43e788760c34425858310da0f9c24785851862348441385d90c3633a4c1d8a3b15fe19dc5b58189143d2bfe303830d1862) (ReplayFast.packedGroup 6 0x27541228607137a2d2462697451c6a310a4d3d15718aa1a7411d842f0ff61dc488993790faa2f4c544948718ae275494945218a12109461d915718aa08ec32f8a2b1112222c6288c590faa1cec227947311325e5c5a489d50cca31344d393948a1308ec28492d9089a1482a88c36110d605e48c2970b2a3d1486312882704761fec2c18e91267e2e6c33185212a214ec648382388a430d842b2886b104e08ec21787fb11464ec464683ff08061014b848bff176a05dc0bc877306a22db429082451a1a07241c6958eaa233484c19844b16d5142611d844d0a11540634284e92dba5e82a6fc3510a413a763b987b48a134b6411d8e9d08961422290c7730d3a5b54b3a451da6ba0fa2284d33f1d220d844368827047610bc3fd85091a422dac290851d19d226a44d585630cee28ecc2788ce8a43322c58a878f069208ec18694df0d4a1dbc29087b91a261a7ca808cb50ab252cc1a08bb2aa0321cc274867f225a5c5c18e82d5033212e4a7354df99161e3c1a4830d1096342ca6f8bb308421dcc16696a1131a0c1418482bb2a065e1438e54df8d3a0d8411d842f061a0b1ca598cb5225a5e140bb8d1307e2453c94954b38f0e4d04c1e8a3c8a131e3c1a488730ff6228c5b68c8d0cae1da49bd8bb508421dcc16696a10612152404f95030a125c5c3528d0c8a131dcc249967513ba261c284537b880a4c949aed21111014d663c48520a67f2c744518b16a5b308ec62e88a3089a317a969c66b30614b0e210865f304d43ae3a4832898db0a241d4451d96d614746744c5198da317a1fbc65718f108ee186823b07ee314461893151866229c8758c2ca537197c8884c5184763144874c40f262531461868c5107ef08ec20783f69eb701bc09743f784764c4c1fb4415857a45e21fbc23b21d21044b3f8415047643a420883f70fba444c68d8c8d1eb60fe48adc743110d3d6e20a823b21d210440bb819319fa5b44a5943f7882a2ed411d90e908220fd41fb874302ee064c67e8f5b110d1056434823b21d2104441387fb082a456c2b288a72cfe455c8758bf91a0e4e2c643835b2f6143ae20890eaa3bf19c4814515b847643a420888a72276197c67b90eb8ee20b5c901441584761054874ce9104760c34425932705ae0d243c78327081e435623a824905660f7a814d3390c653b0e25c84889d236134b268d209d171dfc3c38cb095ff229c5b344bd8096012411343e7a73a28b2123c6230bfd08ee1f3830d047612f46198aff184e1594a9b8c230c0e091c61684252d02455c60b864f2efe30a257fc3e7061a08ec25e8c331437109457f49e1884a221a44ec33f20510f9e11d925307cd115689b95fb25a50f9e1f38361104e12f412387fb08aa22744f08d0d19c248943038d052a5e5c0cb8749e1913a11542b283e706c2209c25e824710da1fec34e96a912ca286c4ea89e1244a209c3fd8e910df251ccc248c7893c315941b087fb10da209c34e896513aa278244ec455104e12f41f387fb1d16343441f979f113a2d8c33298309d1711542b283e706c21fec43688270d3a25944ea84bd048e54dc4f0c9e11a3511561f38361104e12f4123886d04761fec761845519fa33cc34e8c7f28e627544b2953721a9115611d842507ce0d8425e886d0cbe5a04686845508622db4beb8ceb0ac65c4222ac4bd0476109432f96811a1a0f9c1b0882710da1fec22a8e8b19d632342b196d528e5115611d865f084a12f41f384551a1a222444588170ef22ffcb3b8bb49d87109468d8cf715ff197cb4044bd848e0c3425e88a70476109411d9157048e1fec1f3882115fe33dc2b2836110da08ec683869d12ca27547618baf0ef25d7a761c56506c21fec43688210d3a25944ea8a0f1306253c3b39617190e124c9c882ef27192bfe123830d1d8612f64538c2c832b2bfc1b391cd097a065286dc57726b9435e2a485089d8708ec9298247114e341c1f384330476197c212888b11121de440b98232f6d3a466838c872526343a123c23b24a6212c11d82470ee2570c4c64a2b8cbe26b2374c77126f2108c1a8847502e20f7c1d1c2b902d65442123c23b07ce1fec91282471d86456c1228b6c848f08ec3b8937907ce21b418687fb1042091c5e4835d0746309c2b2842522ae305c614869d304a25945bf89d50c1b0d44b3a43a387ce0c3411d82470ff6160c1d18c230ac6197c3b89379179240c495c83ff084630a48ef8b7e8747212c1d142478476494c123860d21aa08ec91286e907ce10cc1b088210f121dc49bc886d0ff63a2c5158a0f129e435ca3e8e910aaa436c2118c4b06a25bd423a87d502e25444ba3807ea1b72eac5d192c317253a4686a823b0ee25a843d986ed1d21435e5f68bf525862f6a86ac5650ac63372748c3e708663a2c1b088211d2228aa745c84b0b06186c34e8e8b0c0e3382748c86d0ff65aa45078a1b129e214ca3e979a8dd3212c2c1861b07ce10cc410823b0ee21fec3498bb921d2181c66e8e911949183612387890d4e08ec3b8937910de160c30684e90eae0b0c86a88130e0e436c62596ab2ed61ba286ac84b0b06186c1f3843306c2208443687fb094a435c4a8894f15ba60ec63c8ce10926457c42890d4a1af0f9c11d91a707fe5ef2306c23b0ee24de4425830d06921832747c86d0d3a25943e989d52436457c615d47d172518363c487b50f72))))) (q (q (q (ReplayFast.packedGroup 6 0x195cba5575f88424d1abadc2a105195d363c59159089a0d244c6836d107a59ac247573d889e1a248f143578ede1c1c1ab531b86c221b42b1813326350d5e3c493830f6a1ecc1ab8558a3a3112c8e855398ef254e2b96c7a51c955c4627182c729295c3e4e089c7141e486c39a83eea6374c6c1d5537b8ed64deab85c78b2d415c262279224a5934b24283570388620fc2b7ec7752f055b760c491c109da1d243aa8741083a1a0c2bb9803048a0d44ab28e1f25e6112c86d802cada3032c0cc56c7884209dca0d5511886254428bac7730f1a13a42bb867f225a600c0bb8189031a0fc48e182c322e94f5607e93d4a953210ca5456ab88fe12829b6d129239e4db2a7dc7730f1e53eab52c78313fd5a46122844b0d1a5a92b3fc7872dc959ee3c49792a68b027c9a253518f1a4d42b36c65d2bb528360ad8a0ca6db4db431c565190e613a4b8b864b031a470ab26c24503120722a8fc7692e9952ce25085c0a6871fe41b0826928fa1004b3d4a158d1a52aa32dc86d058e1d844ff447b8ac260120fec6390e6e28520fdc65b11464d0c1228b6b03f633ec0bc8a251f5a09241258233111e4cfc748847b0866209c1b0839f1916138431c87cd0ace33a4a598bb306a21dccb288a3d147228fc56e912912062854b2681fd05861e3405a830506520984a8f9160aca31dcc1a88b15112e1dec3c187b52c9e344aa59cb1508660d8443682c70eda52cc1f88cb512a227fc3c18d132706593e387807e83f7196c4519343048a2dac1258509199e223c748847b08660d842b8865d2c9e5944b36823308660d84274980f0c9633a40bb83f10e6207eab36c77306a259340bb864b2cab1d543a497d8ac9b1dcc1a883612c99594632e857117660b1ca3e83f117fa05dc40e812d0c9607348c985c0ac9f1424667865d104e59b29a1c8a30cb61424667888f267e3a4423d88272caa0f845b58b15191659fc67d8fad09c228940bc86390c6a1f342b3864f19d24d0c5d983510ee60e8c166836d061203c48bc807f2fda05d4b27534388660d8443682c70eda5944a598951129e32d44ff8e5f0f1a1e0c1d48d1305124d0ab3fcb6b162a10cc1b088730cba59b4b288bb306a21dcc1d182cd06da2634184830501e2156403f971707a65472b36c94f2436397c52083ab268204cc65a912f19d1595632d888f1d220d2423d844b08e95946163947d07e259445fe5291a522225ab28c17722654516a47866d2289593e014966cac9b0fc416183092a060db2a8fc78926b21ed437686b51a15222e24585c08d6b1fe43b286b48dd3199444b465b914e11ec32d881722260cb4445465b8cb611ec8ab886f114e212c1cf832d0a12593466584010ee2444c5cf87d90dd20d44166836d0f1e5a14225830524be5f7232dc8a708f60cb432d88172226222e2848cca8cb7229c445865b0a12593a32dc88b0cb60cb423d9157114e212c1b0839f2062193c28491b118e659345cf8cc719821384374951f137e112c5ab551f86a22544b3e898504c2281c0b5809f0a0a5a82445c32d08f6229c1b0961722ae1424b269673198d196e23d9157114e10cc1b0865f1456196c44587db0fea1d043bc864b02ee0fac4a7893d2a3e4e2c1c0564f975e44e4665564d97f22f9cb21c8152225196e284865aaa3f229c2848bf92a3e40c232dd1131112196c665561b8196112c19f879b26e5572e32e97d6aaff0b343c78343064d11ee20e847a8ba7486c5208953117a159c33488970e5e18e223dc8a3114e109468c88a3084a11ec2108bb288f7228cae584250a120ffc219882706c221b4b0b8951129e486c4f3893d1cbe27645208bfd0ffa59cc1c183810756342c07e81572812098440c876f0d8a2394376870712ea23c44298d132afe1e0c9988a09112e174c23d84cd095d572e21285092b1f228c667557fa90e4d0409b53cf8b8a4f3aa97c6f52979547e32d8be6a9bf60f44a854a9897e180aa4fc77113194d0e25f9342a91f1e1c3368896a90f1e1c3398896a9070b3419454738e821d243da539590861e543734a1980f62862955c6ed25554b6608296bca5871d043aa95650e920cfca0d8e1f04ea5a42949c185018e08b286dc183028a08aa3fdc7530655176616894a8861b058c0a7423b847610942ec423b861a142411d87fb089a30ca3fdc30d0a12176460b91571852436c613856510d608ec3fd8821114e30b43b89379179210fc60a835d304a537c5bf50db861a14242ec90db1866455c614823b262a305421792c30cbe2dfc44488172cee2f2286dc5d9061a14244538a2b1859176611d844d0a120c342ec4f5b90365b1a0cac68310e606546284e8f89d21912628c6a721b52bfe3ca949e95130d841f845098a1210fc11d49a784d22eca290c01b1eb5142611d844d134e15942908509084a209c11d842f0ff63144544864f2a22112c57f8b6c98a3269c2b2852106c214242128827047610bc3fd90310c9e544422590310c9e1dc49bc9157085e2d2c5a28b63131a523c3768e8e934f08ec22685210a12269c2128a890cbe5f7c67e4a89847610bc444888b102e1de45448c512cee5edc5da4c51af5a2ffa544d157305260624d3c425047610bc3fd879d14561dc481897c118fe4de43278bef291e59dc5d245218a1210948ab8c5518761484627977910d615944d38c59114e51cca41977f18be) (q (ReplayFast.packedGroup 6 0x5a8c3fa86d91a3a21e43ff880310f634245fd91bd113a270cc108bb08db31e14256882f0ace138c34f886d18962ec4163917511965a9c8d983a50db145d66258bb10eda32224c5c785095a1a7c46591232366262ca5b94bca21710c485dd36b185d424621792749eb7200c201835d085e32243b490911102193c32b8ccd2bb615c432587410eaa1d2485d8d1f0d12226c5b488411eb542ee217933706920db4b35832aa12310bc5178a272122347c21a843316d230bc122981719661e1c26f876910da4cdc9c48bb1058e60f4b8f869d1a225c546845091945e263c516842f2f46339c84890bb16d21a24a1b86471a221974bb28ccca17710bcbd18ce70f3210c461797e52216345c33286851966137c3c0854b0a36129c256910d1a21424621797a319ce21b42b087e30afa5c1cbdd96411a225a0c5b48f5b886230ba0cac2e3032920762778f5a902f48441f748119f42165c85d42e385c608ec40b8811103a1f5450f8cca902f424440b50d78ace05e431c4817902e2074667509191520b8a5c2c509080a2e126ffc7732b75204640e881105c6335611d8cd099770814b244b55988e07ec60f4b5399762d543348b52997719c433b8cba85e30bcc06d82f0942b05840708dfe90230b8c11d8817103a2044667481b914e3352408c8a305c5141e3468a14862f0b1c4f842e585d64242171d8511022347c40d984f0ec6610c408881d0fea3334644865709261074172835105c6611c44086ed145e2b744c2939104c2281c0b5809f21ae0c5a171d84305ca1dcc20e984f102220746668c890cae2c3458888670f3a206c3fa82e319f213842838b690ce227cca8a89c30e6249b2283c81d1022610c17287731036613c4338ccd1912195c20e83e32c3632ca1f1c4e10f0e47e493689c285c7610c1728773083a613c408881d199a322432b82e310ce206c34e87f50fba1f6cbf08c5b0a0e2da49e396dd1966339c3c384df1056158ca43926d07c6259a283c81105ca1f74bf08c5b3086322440e8ccd05c6206cc2788670d3a1fd49d189d50a0e266e1e28c2e8a0f451c21a8b0f162620b49a08361196625948ba856319cd0b96c278811103a3334644865710361d8c3fa8bb105ca2204202932718b50b964088bb1103a333440d8c890926613c32b82e30ec6219cc21879d0d3a1f6c5178add130a4e448af92a104ca0b942838cb30e5e138467c93c716d2266c2028c5b08a25034617866522a5266e40887db103a206c34e984f10ce1d8c5178ccd1912195c2498bb115ba4e441728cb330861e748af89852542099428384e119f24f1c5b4872f144e451c17183c5185e469c8a98c5b0cca5032283c98513fe1404283878309b20374381899b0aa10b964c284df05ca59fa9d1c77306a2106cb3a52a18e6e0b92573c43507d90b8e408881d199a28e445d881b309e1d8c3fa82e31102183632b8c8885c7204420e881d1036613c3b188170fea21fc1718cf9199a28e48e78a3b134228f44c286632e1a3222171d84f10fe204420e881d199a28f456e8a353086206c3fa8c8909264e448af86ed05c62ec43b9860c85c7219c34e840505c62b9c62d967f0a92064c65992a10f1a1d0c3d952f1a95212fc97893a3028e476ac2ece351965616e3358ce6b0b308640e252d390664b4ac2bc82d112d61562b284930ca216723e5c8690f0e137c4ff8951147a1f2c1f4551589c219442b28765092621a434e983313e646b44e189c115ba26144ff89a122be141c28087830b3a0aac26c80dd02be5452b92c4932e4a4e42c29c86906c235648d35843b086204499b984eaf435e8467c5843b08661463ea9158b09f205c4088d1cb09719ac90a58498dde457ac23c65722be37e4440572f8aca5cbac21c8111a3d6106249915f0f46599ab20c44f2c81206e408881b1a1208ec40e881b198d2af60bc8b58943f113455e4a15942a287ca5454a5a3c2529225cc4b90c0560ee2278abca81b1f743ed841303260fec3aa864c940b19a4a068a04b07309a4c1942e585ca141ac1bc78b106a447aa8ad5150e0560ce4f99491272160c627486850c895a1e2109686b05716e40da85beaf4b1124bd2511f8ede1c44af2911f2ddb487c3d952498ee6492204dc09b2dd94e3e9c79408b053024c0cd58278cbe4a0ac12c571278f06249e35823889e474ac0cc80b27f1601640c86c4aff315bc30985fca3af1a3c8eb57f7810602dabf8c151029620e4a3057df90162212becc85f0bc21fcabe3d15f09265c92be0c8b5120205fa22bc2d7030e115abded333080e09a4b3cd67914594bf616b92fcaf73159c33391bcaf6f15c4ace48c78916045c2e04001941a000446357b18cce4ceabc8c6652d454f4e21591e490a717244294c7b884e04b4982979118f612749e957ad81fa4faab21c4e113fd0e8e2159642869b0d341d15361900a4d82b8bc8732e2d589e0449626ab670354ad9567b8ede59ea44ec41b1139521e4159486af3f21cc628579d888a5fda9c8c80527215e6e41f979ea6e321bc9b8515f900a457a69cc7671a7151160249444ab8b095cae2544d854e5132bc9c24523a15e463bb8427025a4c1413e830b18f6127405795e0ac330cfcb0c4e278ece34e41348e26af0b05749f557838de234aaa45c49306da26342a486ed2cb6522c8af574dae9a49dabbfc83d22b15de699888caaed7) (ReplayFast.packedGroup 6 0x4cdc68f86d9085210145d8889d128e0b348ac936b089a480c40f8c6d185d10a61f18d1d08464cdc68f850717620b342269203051210a444e84231a2e27a44a9807918b61b648ac922507d21f5440f8d1122c21cc436b91c70dda5144684450792a6227403c8c5b058e0fa42148c2f2c2e1a1a214c42307c634749b593371a3d0f8e3878d1f113a108c68b89dd00f2316c43689fd05861cd439b82c7176210a43bc9139085a54e45fd8887199a455c327865f10121f6c6448d0919f25b641f1915f0aca270c4b38cb30dde5e1c4158d1116d2141c67349fd8846345c3878d1f0efe277403c8c5b10da1094196915719123334684875f0d3a4e4448984e119f2197ca9c965304d22ec2387c4231a2e2774212832d22ae32246668d0922be1bbc387489d80f2316c1ae8bfb06c2266a343c6d91a3d108e518807918b60d243438cf9084634243b7836d24a634744fe8bb1113a2fec1ae8403100641dc3948881210719546445077859a254c03c8c5b26de2da4b0d907693fb254c3438cf9084634249298d1d06924d64688807918b60b1c20289fd17f6107484181792f262da2841c07918b627c44cd49fd80f2316c20282c70d3e254c518886d06ba4ccc401947d07de1b643148d1f105227f2211c3490f1e277484187410eaa0db44c691831a3a5c4c8ce8bb10846312c89e83052b32540c2938328a30727748c1908d1761460e3438cf9146201e462d840523063222841c68719f228c44ee807918b632248418bb1233a34742029182a33b527cb8986ed1a722fea8c1c7650ffe44fe32a8880a10732243b2868719f21e3c51889dd26e23474b4b87ff0caa4ac27cec69d10da0b1cc16468799121a1c65990d500f2316c8418bb1058e0d24436876d09be3e744898d090d3e4d6468850d58f0e1e14573cd1f0e1f5dfc688468780f2316c8418bb1058e254c51884e919121db4343876f0ee2342468e87ff080a22043278657199a15c4c18864b2b3a347c0bb8ae716d11a1e1a490831762254c5898b0f131a01ac86a82d505b21a1c5fd83d300fe1c4c387913e8d0f13a403c8c5b058e2c4c587835d28fa10041f781772a02288c68f8687086a2da289fc9dd210632244c690d505b20b543768bb10eda28c403c8c5b16262c3c684871d1a72457c03e8bfb199a0b8cb8986011a3a10143ff88812e4e193c245912f0c4216e286ad71721731a9c35295c2a10727743b982cd21065c5c35288831a123474846c4212d2d420e3c796a1059a1dcc1a49077aa0610841844fab86a21dcc89685772caa19327cec69d0eca137c4894b11888e6112586c42f113d18ae31580790db2316a315cbfb00f2316c3158b0d1a3a5a04b459157244a345c68487191a221bbcb3b90b9211a2ec48c88779189641dc3ea837f11363eac3a59420961b18ac03c8c5b17f60d74436840310062c345d882c728fa253c9b5915924ea30bc40f883f227e0eb46738cf9026653ba586c62b00f2316c5fd840321060cfc9b590d48c570a243158bb10dd30b34901462b97f618ac03c8c5b28fa253c200835d10da59dc68491571a3a200c9b58c2f22b220fc89f8ce719f249d434494a516d118ae85d8bfb00f2316c20082c705120e7c8ac883f107a339c68887990c56345cb45834923c63474193832508ea1dac40182d91432084437480cc8c5720f468887e300f2316ca3e921b1466253c4a884011cc60d74436877d0cb61374b3b8d0922ae34744019333227e193ca76407980f24b822b6c2c107bd116615d828087f31a7c998862b13fd01e603c819319f10e2e918883f30b501e66448b0d1a3e4c5468e844323aa0fe45d8887516262c3c32a81870316063c2078b692386116458896e9033e06b405993b92136413c85a80791ec20ba40f181db080e41cc8768ff917f60e2c171918288b32c3468f8443262a347432a840f23aa15b422c90b48adb0fe45d880a1161a347c2218625262a347432a840f09c205dc8ea81a30352198c2c18459208a3e740ae823f1212239c091811f266615b48ce445987f211645d84b118886103c98a8d1d23aa0fe45d88f0508b3101c22c8bfa961b2c34338818716d12c36207843f07f22ec45868d1d0ed605dc94b836517f6101c401929519112c360bb83f91762106458694e91a122c448f28ccd30663222588d4e91a1209a4b294b0d883221ac8ea83f917622c44586864f281a19849458c89138633344c0876d22ae3424402849330664a84b959514a51726f451a86350c661cbc3e48896a35f1e148d751d5aa1e2da48ea8d1f086e600461751d5a5161f948ea528b885e0b5c945550f830e4b82989c49d299948663c58a1ca4071e6490c513f907e20f4673950f1a210fe620b83f89567110489f43f9887e0b441fc8d1d0ef2480a1fcc2d107f24c4c68f93370ee60d445598474a46319943379231196552de2b291dea86f0234016540d8c9e18d49d1c4e1191148464399720a2eb06243255091886a19e444b4879878a2fea40bc665086a225c3c18349088a3444886829d0a720c92374c82f0d3e0d843fa85610ace33e427488171a3e10cc8d387830a3a486c3278a410dd2191240bc4e90d0a60c4326864f02ee205c44047f586c2219c3e998532436347c1f486d990da10bc9129091221634443328b690d3e1a24bcd869119f2339c65984e30ace1e149b58c2f06c2))) (q (q (ReplayFast.packedGroup 6 0x36424cdc195176201e462d840516d20b1c3b5896108c61584673841b1a121a744cd87f580f2316c20282c70fe920760ca8bb100f2316c2028b69058e1dac4b0881c8feb20cc3fa4961871633e403c8c5b16262c3c2bb912f2312192c65986650d02322427684ef1a3e578421a979f0f961a7c688481d80f2316c5d88405032a2da41c58cf908c615c46668c890cae10740e481cb2d3a4ee4b64468785364f32337c57d0afe15c43a0881c88c70e2c67c920900f2316c1638b6916262c3c323864b191213a427684ef19661a6caf0948122ca30bc68892170d3e1e14a6f441b871633e4904887316262c3c401880117f63334a378571025a576c32585c109da13bcaf0917f285e464c97d81c6832b0e2c67c819517f61a1c20d819517f6108c68b8461848a10748e8441b8716258467c4195871633e40c4807918b6106c68e8403032a339c2308ccd0cba576c7ad97cd0d1232cc68f8505137e2ec2230c38b19f2062420d8d1d00f2316c201819519ce1184be684630cde32cc3f184211762590468f8f5b137f51f4448d12b290d11861c58cf900f2316c201819519ce0d740c4864f1eb64544ba58d1f08c230ba337c38b19f2062420d8d1d0b0609141bb81c908c615fcbba4463871633e403c8c5b08060654673835d0312191c6448f5b0d12195c8a88d1e8837197cc1384250e825d54444438b87c626944c388bd071634743378ccd0836345cb898bfb101222445b489bf084a09148ab8c891a125b5c3b28462937f106c68b838b1a3a193c4d648918cde33341f188bd00f2224462d441b8cde33341f188bd00f2316c20d8b6911235e1c644441b8cde33341c58d1d07c626944c388bd112230bc1e28bfb1012106c5d88761084a09148ab8c891a121944b6b846382ee5cba20dc46319ce0524423866f199a106c68f838b1a3a0f8c45e95391896193c3ed91f919661a34bfe489180f2316c1228891058e2ec44a3c44b2ebd224620d8d1f105a01e462d83610efe19bc666856507163474436842522ae322468484e10ebe1a7440294948cdf0e2c1968d1c8cb71594971462f8d4e210c25f879329521fcc375814928c25372231c41b1a3e19a41c58d1d07c622f464489f3065a333220dc38b1a3a01e462d886d08361d643bc87750ee22ec46848d1719120b1c34e84e10cde32cc4488ce70c5e159c5b494e5161a118c617865b11960d844198951141e51f44028bfb27a63332448d85d0cdf0e2c68e841b191213843ba8d090d3a01e462d877917620b1c3b88d170e760f8c45e8781307a25444488ce723ae2da40bc866f0c721f4488583f09123106c1c58d1d0eea342434e8c8900f2316c436877917620b1c3b88d170cce27ec25384ad2582344239ac69d2fe5106e9d1841b17620e2c68e83e3117a01e462d87351966251c1c58d1d07c622f4bdc864f2a711cd671a862f113e2da2317cce70ace0f8c45e807918b605e4c2d86388837106c1c58d1d00f2316c163937917f60d7420093a30c5e22446598735129e4dbc1f48b0d16d1224603c8c5b071634741f188bd1122251e673977b16d205e4b70866f199a503440a888491230e2c68e83e3117a5ee432792828e6b01e462d886d0f2e38d46738567141e207c419889b089230ba317c38b1a3a0f8c45e869d0d3e1f346848d1125724b9c32796f288370e2c20d8d1c88c71e043be8cb308c6344220dd37924462fec4048ccc8717420c1c58b690c5e106c21088910e6a347a448c44f0c550e2e03c8c5b0c5e106c5fd840306ba0f8c45e81791122289c8a3936f137e0fac39b8d1f085e0e2c31a489180f2316c317841b17f6100c40188810ed23222317cbb10c5e18c4644462fa10618ba3e0c7c5291d18be68f807918b60f8c45e862f27461dac20282c70c6e18d43e087d1112a1472317c4231a2e347c3b5807918b61014163886d02f22da412291d1083a2fec1ae8803266614745178891112a224c99087cd0c5e27fa20dc3e3117a01e462d841b16d205e464484e10caa18c431a86711a3d106e6448245083618c421191d11a2d18c603c8c5b0c6210144fe8bb08c63195427083e3117a01e462d863116d205e44a346318caa18c4636856719c518c632a84e107c622f43e094270c61338e1f188bd00f2316cbdc8cb3161a53949d98c2e93fb27f45b4865507c622f444f8cb32f7231b6bbd8ce6913f113c44f49fd89c20f8c45e807918b65e1c0bc8ccd2272347432a8947b09618d467386650cde20fc88a8cb2913b1a9c352871c8a0b4cdc1a88773100601e462d840306ba0f8c4c3842119121da444e851d05861cdc184809f0a0a0db244ecb0f16261cd467c93371912193c32b8ccd0ae210843b982cd1bfe0db405780b12ca2156239ad3370ee60f8c4c384211bfe0db4644809f0a921da432a97428e1f122c9828d090926322236cc48b09264c14684436786ce1a1e7468d1c86cf32cc1b18c2f16d2347c9a08a3922520da41b387ef10e601e462d8b1308524cdc5d8877308365f4cb42419599c61a0c2bb807918b62c4c58795cb0312322466693c723821da44008cb30e9a22045178a27228e1a1c5fd82e3032a473468892110d3e1e1441f983d1a3e2ec4b6e93368d0f0624341807918b63d6ca3e8bb12ef6347c99b84211f55141e3c194851a2110a620296168847229468f43e380f2316c21183e31a3a) (ReplayFast.packedGroup 6 0xd744b24d179b3a16547284d118e7a1f640db81b91119342635286a719f301ec38d47cb8d4e1f2a66cc6a719b1339ea739208976f1a943538bb699c7069c09481bd24c5336666c86f90dde34d266cc6a50d4e34a469642f98d4a1aac17c82b7856e0a02666d53f1d9932ce1348bbe99370d7440382c704d24374644cecb070131b671886b11d3d316e003963698a3042cabd4c2f8f2612fc9e64c0d99aa01e24b0c78f12c11d2e3a1874b0f692fee4548c0c977703645d8c15d0469206e40d8cd896d33a4468f44539d2201e216ec23b2b1d065e16e819708a52c4e11d807887cf0f9c4404b0d8c26218a573d71b2269280e38b807e93fb44047b9851321f91e463c8883d2e8d26be26296d093371c34ba749618ee60d0c91787b9016a602a4a6c03b2bb922eea6c85eb0052130243cc04b009e180a40ec7e52301205e94480b88feb15dc43987f318a21f2e35484c28f8b020cb9d470f82064b6a36cc57728ed1a060bb96908cdf28ec49e835d08024d92315c4332e95176e2188c9a8ba7567c25945c383aa3d8a283c5710cba60c2282c6690ace174c9b683f114721cc444b44638ee2468a211d12b1405106e1ae88030a390f8e09983ac871720bc8d7436785c621cc3a684ef2ecd065643997690c9901e61c58cf900f2316c0ca8b690cde0d9c68e865f2a724ae45d88d090ece0f8c644841b06ba201ca3e826912a2253c56e893d26c21adc1c38ccd0916045c40a8e2e88370e2c67c83671a3a197c5fd842b2ca50f8e1ff84012ca50d9e1c58cf906ce339c1f184e9225a38d423143e386ce339c282838b19f2106c32e8ccd0c9e06545b48cb30a0e347c2118d1707c61a7434f8d0906ae34421f1cc890ed22004337807918b60f8c684948b0ee62ec416384050f950f8e3c783490f0e322426f807918b621b41f192210ede0d5c1b6898d1a22152437688290a3e424405a8a3d13ce27fc50982c329f1141e1c58cf906ce339c340927886cf0e2c67c841b19121974666864f032a2da4337807918b6141c65983670bb6100c2e18bfa8bb701e462d974b2175170e3b483e3130e01e462d840517621b64b2d97310a925c2c68b43679966137c2b1876910020e2c67c807918b621b41f189a51a3e108ca4387871a2e28f451c88bb11020ffc201840517f62ec41b3877324da50e46844507871633e420d865d199a158c327819516d219bc03c8c5b0a0e347c2e18bfb06ba25322e1c4231a2e1e3468f8505071633e420d865d199a2004327819516d201e462d8b13161e0f1461783d306c24dec9a48bb11a220d443b98b312c9e1ed2231c4231a2e0e2c67c841b0cba3334327819516d219bc439807918b62c4c5878177031a06442314507871633e420d865d199a20040ca8b690cde01e462d86852f424b9c40f88411a2230bc34f931a8a0b0e2c67c841b0cba3334400819516d219bc03c8c5b0cca141468f92e71a221a7c2838ce70cea20bc65997a110824c6c61745078cca141493c8d1e8a0b19941c58cf908361974666864f032a2da4337887300f2316c5898b0f111e19dc33c842319ce32cc68b857709d244b4c018177031a118e8e197c92d0a2ec220dc38b19f2106c0bb819516d219bc03c8c5b08c62ec4501894f1cbe170c5fd835d0a0e4dac3cc8c2f2f2e1412283c41b02ee01e462d819516d219bc2318bb11406486c2e18bfb10060d74520894f1cbe24f4202838b19f2347c99b85070bb630ba283c34900f2316c1ae819516d219bc1c58cf916262c3c1c0826104d25a6468496950a0e4d643328d110c1b20a444b45c3883605dc03c8c5b032a2da433784631762280c90d8a41129e397c2e183c51a3e06545b4866f071633e403c8c5b185e0d842edd341105a32cc89792df19cd170e20d817700f2316c0ca8b690cde118c5d88a03129e397c1c58cf926d61e64617979706c214165dd8ce688c72c3c589838b19f2106c0c6819123860654439850517f6176c23196851a2e108cc1887e32f41118e6598b0f16260e2c67c841b031a06448e1819516d221cc2138c890bb65a1468b85570846152cb22936b19ce478461781331fd621fc801441b832a0e2c67c84630b862fec171841b0bb7109c27487490eaa1d04961846b2fa9170e1c58cf908c606545b4866f00f2316c401850517620b1c2ed947d199a254490d95db0cca29041c58cf919121da42748cb309ba01e462d886d21aa547c3e2869f112e2b9a282c19516d219bc2828377084211343154463832a2da4337838b19f201e462d864b0ae215fc2bb8ccd19ce118c5d885c3185e054c099870f17f6100c306974a8e1f0e2c67c8571199a15f4b788c890e1e388c32b8ffe8b8721e42318bb1032a2da4337936b0a0b141468f4463871633e43258571199a20042bb85610fb619240ca8b690cde0b7c20d846317f6170c617466f80f2316c21a910b1a3d170e673807918b60d745b4838b19f221b4a3e894f24365c1c5208d110b86540468f882b102e4cda2e1c38b0b8633e22edc07918b60d743b58405058e0e2c67c8c891eb6195c28e446399ce01e462d841b17f60d745d88405058e06545b48431242e04cc41989448837106c5d8876b00f2316c20282c7032a2da41c58cf907c626bc589896119ce118c2b08571199a20744cd866f0c92591c33283c5185e04cc9bd88330fea176c6e185930366)) (q (ReplayFast.packedGroup 6 0x4446e488db0516360406897f703e625362348e8685170a2c18a8e86851738fc0888dc902ae4a5c022892111e600c41d2828b2ae2093c0f481f71c4a378c751803b129a1aec94488c082234b6c743811108d23942088d2db1d0e4c6c71f82a5008a24cc01893611c06057408888c0a6c34b6c2358e86a637037c2358e0282231a94353926d1d4a044495252e789ae556474d88612b854b8e07187a906754b6e96d87450e9e10bc19352db885e1f843a292db11362c9a96dc42f1c7e2484484874f0fde1a9c35488951d4611cc2378e0307ea057494b92e317824fcc96d8ea4a5c73a6496fc0e1047d4b6e74b86d3052210cc62b52c381c208da94bc05f054a4a5c7285279a4f211ac6c081db1c0549e62358e0301be074c4608de30d763a64ac69278a583171435386a90bae131474b52b1857a1a9c355829f06220eec189839f1d0e37246c081f32ae14a7e02280431c7e0eec6e45297921208fc945c4731c05253635586a505720a043a286a725163a945e092a52a2e3a644a69278a517555426780f722ce3a5a944c0dd1d314a0e0228e252aae093c94f527989963a5a936d1cd099e3fac74b52578da63a9292ac1b71ccd48de0ae811ca4630adc16f80a2a407020c35386a92bce142c28c84c31d2d475e9358e96a27b03ec6f180ff020236946e480390096498a6c8c185238534ee44a8b269a67034c06f8d789a5f00e46c84d2b856a2272694c3cd238d336637880788e371a94353871b0e392fee5fd81d303aa35b2659cdc102063672634c7450e9e3196024804d065d302e3ec873d13c1302635386ab05620a7a5fdcdbb03ce35c25e1c0390d561aa4049810500591c6e352873d0d4e01dc00a871a977f0d8428ec2c70a392edeb9c95809743241c11a4b859b7e37543698dca96f70cfc1944b2797421d3c3f786a50e7a1f649188887164e3a145db846907ea2dec9e28e37067e34a25bdd23117422c9c5db84691d2a1fbc3a783f50fb21cf444383d5177e0adc1ce8e371d0a2dec3f786a50d564f0c5c282ef1ad206fc0d28ecd1bde21fc1f28c68977f0d445b44bb7a4622e843ec873d110e1d143da8bb707aa2da25dbcba1164e48c474287d90e7a221c3a787ef0d4a53f471b830525ca34a2593cb2717421cf45db8bbf07aa26346994bbf8fde48c43a7846907ea0cc43ec873d110e1a949e28bfb23ae34ac6328c0b067e100c64d8bbe976f2c9c3ec873d2462221c5bd91c717421d143a786a50d561ed46998d3b07b60f54901828318163194182840319663872593c7d90e7a48c44438bc302ea2dec8e3874f0d4a1aac66c8d2f07b60f541419203164e0c1489e87a51c992c9e60486ab0d4a0a0c3ec873d110e34bc19f8347176e44f470e8269164d48c65bd91c7244534ee6978d3a97872dec8e38bc324471d143a7846f08ca0c9a901c7450e9e1fbc972843f08de0c9a5e1c7d90fc22e8443191d70e7a221c5b44b85970a2f0a8ebcba10e7a2632753d1d71d4d47568ea8e069a67336435286a700f25e0c69951d79d761b4c72151d59bea1b4c70a51cd89aa136c74d51c78d4e1aaca6951af9d2e1ac471451a39aae357c2ca8d409a5f1a943538d2ea257546c6cb4e8d9d1a385285dc8052255345e68b8e569a6b3674aa18ddc996734ac6598c0a981f1d3c3f790ba97f71a946078c69067e34d25d0cba10e8a1d3c3538b7b0d560b0414f832718661a9468690b90dda1fbc39e87d907aa11bc19f8bff110e0fd45da835b100e348489e8e2697831a943539548974342e43768b7b0e9e1a9439e87d907aa11a4232951d110e0c146868c3317fe34845da835b100e101c7134b8597822e3c5c28ba096f72fec5bd87d927f1467649882f2a32734e48a7947ca3130afc44e42b78d4a1aac15b518380f21bc468a51819c56352c27d8e24a26b355c27e8e989d9737dc1748dfc96f72dec16083cd11392dee7658bfb16f646041e29151226a3a128c0cecb17f61d3c8c083c522a23a149c2913ca3032fec3a7873d078a0d448a894fd06092dee5fd8b7b22a31d1439e923696f73b2c5fd874f0fde1a9474283c529fa38dc5bd81a507f64544694d13d1a52303a89ed13d24ad45463a7873d06a20c1289ec407080a2f5a5bdcecb29fa38dc742874f0e7a35a418582ef17862dec9c29254a26b53f49d38c0ea2571d8cc234be197c23482885cd471bee0bac6f850d59bb237741758d44a17759741fd50839c3a39341758d52a0ef396c71882eb1ac5400e24585be9fff1d1439e87b89fd71a9c35485eb09893eae70b86b11c7d3d6e2d8964a9d973b2c1a48bfa9d971bb45fd87450e7a1ed2746d52b1be136460d8819d24c534beb5b8d2e9a6b34a45e184011c39319e39e979897f72fec39e87d9078a319c4f08c0e98cf346c1e68cd90d4e1a9438c83c517f6319c21094fd1c6e1a942128d2898cf1a9c35283cd0e32346c66c83c529fa38dc5fd874f0e7a1f649c28e85274e319c4438d299a5e09a45e14c679d0a1d3c39e8883060a0c2c59f8c6908d253dc74a83e51bdd2fee68d874f0d4a1a9c1e683c50e3233645fd8d29270a3a1420188a918cd34a668d83cd078a2fec35386a50e323364a7e8e37084234a413488a91781302635286a7181134b641786d69a53346c35283cd1a51339e35586a919cd302660286ef181134a64548d2c9a3f0d7420183809a3b) (ReplayFast.packedGroup 6 0x6fc11c8e671aae242417791d79b4655828e6c1111b4a07040df8e671aae24e6aa2871b85be0ade17782ed1c4a0adc72844ab8c1608ec30744a9822206a46d243398d561aa401b943684d7021406d80a2822300c4254826b067239440888e0302ba037c6058d61120e242c47884ab1d4a0b0444e871b079a0f7469495771c7e475c152924c91eb1d94a4647ad8a1612ba255c3391ca20ab40888e0301be0574254803111ea231493691d68273020c05141118672394413581390222368c08b874d0fda1cf43ec81a1033e068c7338d571d3e170444682ed01b6028c0418d810d7619145cd433984d6044447386a50d560ce46ab8037011a4ea40d58e251cce0dfc0cf8e0302ba047407d80fd2386012c6e4433984d604446d187ad1272360404180a305be0adc71282ef1cce12ac3d681111b4624e46c0808301460b7c09c82b71c4a2f0475282ab067212a447380310e8a1d3c0ae811d01fa372493691ff11ee4ac44f7c469065d24e63d6833902722f04752826b0222239c02489390126389415584731c06057408e80fb01fa470c6e48075042a49b40a58313073e4a0c71f47ad81b24a2a255c1a11c050ce61bb94fd1c4a0dfc4f7426b8672380c0888da31bc609ac6ab84ab08e63942255c0db11f2558219ccde304d6355c0888da302ba558c91888f90516399a135cde301fe12a409c811111ce0ce4701815d023a0ddca7e8e25095609ac15482ab1ca22f0475244ab82721a9c354806109562d44752926d099e37248eb8e9711ee130c46f850b0a5a56bc6c044ab81e200dc74d91cd0956133475281670f5a3a5a254c045253e471c71f4339867239442549255246303fc08888e7023a0ddc1bf94fd1c4912a60b8813901e200dc088891702ae37248b696651c7e0ae471281b71cce0ba4ab54339827200dc07f811111ce0af419c811d02ae59946e443398d561a949d48e2506fe4952135cde301fe04444738e0302ba04741bb94fd1c4a0dfc733826b051711bc728426b9c0605746f1803101be231446e828b04d63602145c0311c06057406f8de3006e04e408b87ed0fde1aac3548049011600b408a95191d46076467741398222245c01881391c7e011419c828b1ca20a949188e0302ba3a643d484a9174d48c614581390e8a1d3c2358326929b13f405548f98d4a1aac16f82eb27823892145c111122e04e471f83391b460a2c6c092371aae020c4a68e0301460b7c15b88f91c4925361458d81246e355c0418111122e04e471f8339008a12a46d1803102ba48c471282a3118a242c11b81e1129948de1458d810222245c09c8e3f0672011425480310d4a1aac9d48e25054648dc0d58de3011206dc701815d03aa58d291bc6ab0d4a4ea471281391c7e044448b88e71cce0dfcab582df2dd202346f180ff023a0574945493581fe48da145c111122e04e471f833911ce012449c8e250516380c0ae8935006e022c8e180fb24f2399c94bc37f023949e617e93b8926b04e471f8111122e0ce449c8e251aae24d44f7c46f1ccd24e602482bd0222368c35286ab007653f414093a906ee0b7c6ab94032ac2055c6f18c511b910a2e0888917027238fc712828b1aae23e647c8e67126b0bbcab548f99aae044448b81391c7e0ce46d181a10376378c74f91352be90a2e0db93b90516399a19cce990d4a1aac07180d701ba03847288d811aae380c0db93a92772399c712828b85be55aa09cc4a91d3204e407180d71ca20c4c6c041398272471c1dd8dc902ae4a7c01888c523fe24d447b92b125c6394209cd1c7076a3a1c1dd8dc9027223e447b893911be0a2c72883131b0207cc05e850b0a261f2c74b428b8566471c35286a70d560aa41568e251d4a55e4140871905be1e7419c4139a38e0ed474383bb1b920e7c3a2874f256255c4728832b03ee07740f482a91d46380c6f18e2501ce563401d8e9722de505474d4111822e00c43a287ed0e9e1f644798111238e0eec1da92b1073e4a7c6e491d71d0e3944ab8832b02ae03f40fb81dd03d204e47518e031bc6171407386bb2b1a068c74c8e970b82038ca0a88c11d360ab4aff8ea4822338fc0888dc902ae4a5c018804511e6475c46089ef05163a624f7c0e301c24a2c728428b8516355c01b8e3f022237240ab92970062011447991d71182045c3f087ed0fde1f9c35387d913de3a6ca91926b1d2e50541d28e8708d2394406f80d51c063604024808b033e55b24f7ce3f022237240ab92970062011447991d7118227bc3f087ef0fce1a9c3ec817516a23a9493c85c524d63a5c369862110961c0c944c79d2a1149e607e815702720e947438469263639428ebcdc90d4e1aa425484ab16a23a942678e9709861314294852d0b8a3a8c6c081f514152d46160893390c22272255c7e10fde1f9c35387d912663a6a145ce3f022237240ab9297008a00c43f087ef0fce1a9c3ec84ab051605d40b88e9b1c06036446084a912671334a9191d68957236c06788c1095203ac07a8d811c06076cbfb44a98d4a1a9c9738e98851738fc0888dc902ae4a5c07e804500621d143a7828b1ca20c9c9448d8101b6230447987e10fde1f9c35387d9126604dc2e292c124d63a8c74b8225099612ac2548e990a5e2d42499c0db126649e475181eb03be378c70181a11cce0bb419b528981b6236cbfb81f303ea3a1c93c8ea28517)))) (q (q (ReplayFast.packedGroup 6 0x361274cccc90de2331a74bcec72afa3aca743c1011419399e7008df1062637d412780fb1b2e1fb43f78dbb022a0e940d5944b1bfa239494b4e3f858245e2701c7a32a0d378e4528c309b930baca514b5196a21572236c7e10e8a11b444d4da59d76144c7594d9188662c9a6c0c15727a92d463a2873d16a211cc3da4bb98a162ee26abcd5b0a323592697c1831b2133d63a7832a98d3055cbd648e1924e238252bc1ed08da3552523c3bb238d291675f85d11ba124ce2028880813b45dc04e471b90fe37f2145c7450d4a1cf4353871923121ee2111cec91d56175c6e8421382ca4e1a088c04b02160ce205fd3d9014502760888da5017e02742e2828b1d36084c2f98e97099a088c0d481c1036a06fc6f18e671c06355c0b0871b2ac6234447cd2430955088e0888da50426040c0b1809d05160adc01c87ed0fb23a7c2dc8ce72279084e04e828b056e1fb439e87d91b92084c1118e9f0b7231a414582131d3e04446d2809d056e088c3ec87ed0b72394470185c5034e06f47438de2856f1f843f6804b009e17fa145c09d0b8a02fc35395130bce3a5ca928dc9056e01240268d811c7e23e470181592406034c4998ea5099e1b4c1538a4514ae22e414588f11bc6040409b4933856e01c449948f9856e013471f8071013a02fc2f38dc904263a7ca898e97022236943a687ed0d4e06743258e51160e184c369889d1d490ade04e80bf0bce37241098e9f0222369447c812d0252291c70181b1036634bc6ab95751cce59ac15b91351725291e0888da5007223e409491c3025a027405f85e71b9217149018a471bc633d4743cd5701b2362267ac09d017e179c6e481590b8a480c0888da511f204b401c81292386291c6f18101026e23dc46f95131d2e022c6c095b5277e554c74c4a47822236940d381a5030a399c6ab9575056e2d0a47cc1111b4a027405f85e71b92084c74f822302de44f409388f92a263a5c3538cf51d0e291a67ac09d017e179c67a8dc89ca31cf43ec8e50a27b1cf4097941917353a1e8e3960924ae38fa47cc8f90e7a027405f85e71b92084c3ec839f1d0e22341118b9b1d3d3a1e0888da50366069c0de8e031bc6355c06c959499eb084c2544a47a76e344a47cc09d0222369401c86130fb25534353943d1d4a1d1439e81972dda1ed20cbd13d00f1027604e81111b4a05bc0cb83cd0c4102760888da5013a5a746e4821300723a6c47c8ce72412013c0ce8e971c0617449018b5c832f04446d2809d2d3a37241098039032e339c90481a7034a067430e8e671aae380c096871b240655d452341978c3a02fca898e97032e38fc0888da5025a582475286d30222369404e969d1b92084c74f873d0d4e1f644428cf5190a195468941978222369404e969d1b9202fc0268223032e471a47cc1111b4a0274b4e8dc904263a7c3f6873d0fb216e447c8e031ca306cc634c88d173523e63ec87ed0222369404e969d1b92084c2dc8e9f24062d5c5b086511695084e0888da50352084a111c1111b4a00e435586a919ce539c109c1b51bc6380c90191cc832f1f843a28697076a226a04ec0bf0222369401c874d0fda1d3c352873d0d4e1aac3ec82130096058c081959b029e088c11091c31bc6065c743809d037e06f40578e9f0c96399c44683e51736315c09685b9050a544c74b83bb0d4e1f6471f86d3287a3a92109c1111b4a37241458de302da084a145c0bf0222369401c8105030a087463491c2842749b405f81111b4a00e43a787ef0e7a1f640bb828b036a06c40d9821104263a7c73383fb111a3a1c5cd83e502522abc931428b82ee49b40e880bf0222369401c87ed0e9e1fbc39e86ab0d521f647018159239a3a7c14581bd1cce0fec44688f91ca23a645cd8237025216e4483951311b23a5cada8d81247301249a74e51ab2a0e7c0ac80bf0222369435392391d2e08dc6c4890b0ba23a6c92a954d238e2184aab8b79283e3a9247cc1111b4a00e435380e101be034c74c8e511b0248e402482251d2e18fc74383131d4a0f9471f86d318ad0a2e0e88e03239a05dc6ab81cb250623e41455283aa76355a8e6c159239949b60e881111b4a18940c48de3241204040e081b5037e399c7018d5701b21c6c9e5525582de1882901c1111b4a074c0ed8de31786360289ec6a50d4e54c2751c1032385389611085fe89531cf4a7940bf9d4612a474f92031bc6189c3a687ed0c8a1a9439e86ab017e220ca0c8e24817f1d342548ea31d3e480c6f186270fda19140888da50d4a1aac5cd812d017e38961428e2519e62fbc1348ba4817f12a43ec87ed0b7204446d28129025a3a7c9018de324aa355c3a6873d1d46189c32280390e9e0b7caba81b31c06076406c93cb15f22d8489e91c3017e541292acea309523a7c9018de30c4e1d343f686450222369439e87d9037a399c446887f19f5480e0888da5240606946ab5203822236945e18d811d46067470181e3240648de46c93b09273056411b44a99d4604446d284a91d3606a40e081b5037e378c7338e031aae07640b08938978701245e152318d4e1aa426244a9895204446d287e10fda05bc2d6861d10f248c40888da50b5a06fc6ab816f0c3a17140d48de30c4600e406c8d891b92040c8cc926307ae48d2254c1111b4a12a4918c1b51c0512a674c8ea30222369407084a91bc60764aa68e250382) (q (ReplayFast.packedGroup 6 0x34c69f83131a9a352c127809d2aa22f046b486b11a8203fc1118d5b0da611e40288061006a1a943538081062a35540eb800f116a2dbc4bf8901044256b425981810cce3592045c2330389002633d80e1019e1a943558037275200246c292791c56012404583131ce2390c08889151bce220c75183151b563a241bf81d7231d245635586a5275238aca7b8dab2ad60b7c059488381c200246e68de703a62d4c07080090cf6361402480370116470c07d83131c86017409a83a52475044607080090d5619ec35293a91c5636141898e43049e012401b808b238603ec93c805d122a246c47588831b9a044491d48839ce200dc75192971b55044602f83a528950026355867b0d4a4ea4069809d178200246c78d750d620444441896f009a3024188839f148e35fc6c38d83046602743f087ed0d4a35b42ff85d12a4e07746b58b5f29ee089a4b7c0d30012220c6c381111b06027433d8bc11b1e1aac35293a91aea1ac43f086a70fb235dc369896f10c634924b7cbc110a2363a441c0d3001204446c1809d0cf62f046c786ab0d4a4ea46ba86b1006e033c353849b1aee1b4c59092328937013491942fd80ba018444141118cf6033c02792310f9614a417e80cf01a619ec004809d1782363c35586a5275235d435892310f9614a4088848b0fda1f647f5849b037e16fa24dcd87013a126c2ca81bf1ad5126e3528cc682233634027809d09161fb435287d91b1644bc17e81111fd635bc6c385b90c4e164466142fd806e1f843f692330bf9002600482238a5a1f2a004c73d0cf600240d587d9035a223404e848b009253dc3f685c10e9a1aec322811102ee00dc04591c301f60c4c5e086ab0d4a4ea4069805d0fc21a9c30182fd0a162e14111849b1b2636cc6cc8d9b1b521ac436985d719d9088e6e88ec903be088a24dc05d00c202743528597023e2394475897512de31246618cd30caa126a624c09d091646bcad68faa970b375471b928b1b6e3a1475981df0bae28461bf93d485fb19ec02480370116470c0c1920a828b20b41b085048013012401b808b238619ec1898bc10d561a949d480510fc21fbc6248c6124160c545088d330f960514a8c80092efa38cc69d8e20828b03ec04e874d0fda1fbc3538db9022a36f46df8dcb170a06fc127847928a6315c3258cb31241002604e8d330d62022c630867b2416012401b91c306261f843f687ef0d4a1a9c3ec8ea32a3205140ca977d24622c9c0048db31b36329c6d440098116482c3f0977d164e1fbc3ec87ed032a027435881d1009200dc8e180fb06261a94353800906fe0bf473f8e3d1cda329e65386d319fd0bf604580cf05fa02ca004c05d00be1a9408e88e511d623f448d959104de376c7238009194e0602699c67b0116318418a920b18922f043f08dd51d2a5464bbe8d3b1d9d31866248049006e022c8e180fb0cf62f0435586a527521f843a2850b0a5e14b46308d33062a228469d8e949a671aac33d86a527522f040458049006e470c07d8c490a1614bc2968c611ba607646994dd3862602746ed8dd91bca56b4127897d124e514a699c6ab0cf61a949d4850b0a5e14b43f787e10626017c04e848b0e8a1d3c353831511420ff40658b271a663eac35891af2b5a3884369897d18ae249c21982909a671a945b14cb3813a00d435286a7049e1ac4458817d19fd31863f787d90fc21fb40ca867b0626014404e80350e9e1a943538e471c6637ac6e98eaf1d9e093c65984790d621b4cad68b6f19fe25dc10f88b107fa05f46304cb383ae0c547494883910604da624c08b009200dc8e187ed0fde04c408a867b00920af40b6923496a723c49d8443987ca10e2111c13100ba018404e850b0a5e14b41118eab026e11e4441c8f712f612ba33dc0df01c21fb43f78d331d4a3954024808b006e470c44181310cf6396c0d681bf022919ee06f8d331d4a038472a88831892012401b808b238603ec02e809d16a6165c6ce94f71bba32cc285852f0a5a397472986270bae19ec09b4cb381be038472a809d16a6164472b85971b3a05bc7528d330092220c62480370116470c07d87450e9e4f246598e5d044a44f41934b539d4a34cc024864f006e022c8e1809d09161fb43ec8b53025217025a9c0df1d4a34cc0708e5511062d4c624c1d103be4f242978e5c96a7193c4418131009200dc04591c301f61d143f6874f0fde2d4c6598e5d0d7608946ee811507fa393c193874f0d4a1cf40de81271c9a46441f28e19060a2f446248269170d32ce11c890711e254a42e285d72462394a5a9c03700921f843f693c919ce14bc296934d1cba180c5a98b269107012401b808b238632cc6e081112a32377472e81d91106024447389090471220e6e081110fde1f643f087ed2a32065402480370116470c659809d0b06165c72d93b91106198a945cdef1b1e1aec76752838d4a1aac15082a9050638c262dcda311ce316c052526d81f6047a92bc1971ba917a62f49408a47f133c8ff523b862a3a22901c5e9024538e635286ab1c724ea45bc4e419c82291ca9251cd81fe4faa8e3c2c1277944f63a2874f0d4e1aac159829f22da0ed407b923e9d47012c751513589ae153c91d860a866f08fc9ee83369d0f074c7434ea581be03646a74dcf82c205646e74e41808e01147204a45948a3aaa74fcccb1d3722a46674d8581c2) (ReplayFast.packedGroup 6 0x1aac08a820f0142365c6b880fd01ae03547048df727522f0424d8df11d1a37d415881c31bfa0dfc08e93df2b210ac6067800b006e00246cb809d09161fb435287d91c1a17042cb8ae5246502863f687ef022a0144005805d013a122c3a686a50d561f640b981b9036e34442e0864b0142035430e85c505624ea417c8db11bd239ec71881e714210be604e848b0fb21fb42e08b9a856302746ee8e5b1b3a04040f3859727dd02863f6874d0372192c04e848b0fb21704688820f1736362a028c00b006e0274245874d0fda1d3c3f786a50d561aa43ec85bf00a24ea402f82b1022a0be40dc81b71a22458c32583fb0142361c6b58d8b1afa35d42ca837f14fe2f445f28beb005a101432a80af172102863f7800b00a2017c15882f9036e1fb40dc87d90d561a949d491631a22027424585bf01ae119c5e080a11d8e36b47168e751d7e1ac41bf952088cf1fb43a6864b17363ada050c6ab00161a949d487ed013a122c3ec85bf2a4648c45e080a11b623664aa38db70b2232fa050c09d09161a942ca80a11d6639b471491af2ab5028607e80a085f3002402e809d1c16365c6b88dd70b2a03f406b8bfb023e38244729523246223c49fd8e0685631aac35293a90fda027424587d90b7e00243f7819f0356382c6cb8df11ae237f41ce859502230dfc06b8be91c122f04746405f8d56002c35293a90012017402f87ed0fde083c08a819f062a399a028c00900a237dc7058d9701aa038c07e8d711c12088c70380a18ba20282028c00b0fda1fbc0cf8115041e01441588d870ba20442158c5c501aa395c91885d11ca504466bc8d8302225572028c06100a203546b580fd0142361a107c0370d561aa491c40a180c202742ca89b480a302742458e571b3a345c07e89b48017002402e809d09161fb43a7873d0fb2014406d82b105f2548c918800b1ca637dc6e08e570ba260ac10781b50376367468b830901fa51540508b9c841f02741078e5a80170144068800900160e7c60484731b7635c46fa83a507fb0c54700400b80a20344004800b062611cc6b842fd937612aa005c2f917820ac4a91923100120174030805f013a0bf42398e0b1bea475470384790ba212ccb09897d0016565a17ec00908e636ea17cc05101b6037400482f88563014406d80dd00120ac417cce0908e63952158c0cf05622d4404e82f900a2036c0688d790446394c23c8dc1056205cc03087e10fda142c29786031cba18742eb8583095e56844bb84ff11ce396ca0485ad1b390be623982b180a2036c0688009019e027424586a50d4e35c46fb804904462f0418991d5246600ec7468b1e841f13fc2c88c708223548c918405180a2356c0278d430012351c02e809d09161d343f686a70d521f640888039036a06746b1864b1a8a39442dc81292a26470c6b284c50102189c0f593ce822301446ad92310fda027424587d900a2356c0888d652a2616fc8d18d411a86171407e80091a8e01743f087ef0e7a1f64a0488e511e204dc1078d45034606846b1888d173644bc3fa420f83d2079c6aa8d3f0446357407183151a9d04466a080511ab6350c0048d4700ba02743f087ed0d4a1a9c35586a90cca48c42e285fd02e6130c88a980f164e04442c185970c46358c0d181bb1a8a354c1ea81eb2aea4f54142837f1a9504466a080fd013a122c3f687d928122394478813703d619c46a28cc103461702028cd43013a1f843f684a708f201446a080fd022219942eb8603041e0ac417c8d3f03ea146417e42f98bae027423c80091a8e033c942850b05fa07dc2358d548563083c2eb8d4503d62d72107c5d70cca027423c84a70012351c3f087450fda1fbc3ec81d105fa355c69f820f040a22840ca8bb9164d04460888d65056259ac69f42b18012351c06a84731a9d01466a1806100be033c04e803900a217142eb85d11aca357c1588d3f01ae03546ae8d4f24aa2f0424d884b1ad2353436985590abe142c3ce95ad233e1c0a158c5c50012351c067874d0fda2f0c17c82111aba06d4071864b1a9e11b434b405180a204466ae80e31a9e00242398d4680a300246a38039013a11e46a1805d00c2014469f80d51a9e2f046b4819d1a8a040452b813711ee23ec4bd89bb09661b4c6a6804d0562498cb0a84ab1abd01460048d47013a11e46a18bc31a8a040402882fd0a16573a028cbc31a8a012401c81d103d207ac6aa8d650a5e06d42268ce70d31002603080cf013a0364069867b0012554469f8bc1062635a46a682231ab611e436980511a8604446a2810103a60be425985452a510be61118d5b0bae35942978558822302741118d5b08f22f0c35d8d411aca077c2eb808bac22282a028c0d9001219ecaa88bc11ad2034c69f83131a9a088c6ad86d30116012462880508117027435286a70076022c58f40518012036433d80d31a7e0c4c6a69551178235a41118d5b0da61d3c3f786a71a8a01446a983fb18ae0f9418a8d5481171ac46a5405180a200e4751800901b219ec0698d3f06263534aa88bc11ad2088c6ad86d3013a0be46a586b108ce351435286a71aaa075c0638b6e80a303640048d450cf6034c69f83131a9a55445e08d690446356c3698049013a1f843a2874f0fde1a94353808b05f2352c3588051163e0c548e18d5507fa075c62b8b6f0442050c4508d911869014600480d90cf6))) (q (q (ReplayFast.packedGroup 6 0x5c434803b007a25bc4f282c72c2e25444a7921b1482225c3328425164a2a3440686c90d961c244048741165a4cc41fc85612f8a2bf24f2ca7307fa29b24b7c3ff002225bc4f24a1d858e464c3d290dc93cb10cc53d8a61058e585c8c987a512a224bc86e496f87fe004400a8493084a189e5398a8d2c2e453c8934509886610145df445fa66637e489340378ffe4cea00ac01715be203c01e80392b160044447803700760cb41ea82f912de117c54183c3069200542078457162a1a5c533840729910f0e3138b14802b005c00a875900220f0c54d8adf101e00f401c958b162a1424533496f807200f44f24509807200f440184070a122bbc560892b0c9e38bc57a45098a1210cc5564509880e2ab4163841a88db10fc1f2c40f08e90f0e1e6801685cb00f459286c3166506660218c6880ef1c34a4f4017802e004443b846c80eb20b4c29401792de005c03c4073806e00ec01e906b215e3c1c23482e4802f005c008807500ee01cc1ef9713114e2a82039c509002e06645758a97002207ec555841125ca229c3ee911315d1005e0cc8b1307ca29f41e18a6327022aac20083fd15c609a403b807500e6005c1cf8011007200dc01d8445084a41a48378f8d086a29349f6824530b23f5a508c4252f2526be249826920f125be59b819905ba0042495c66926750e061ad83809237032cc0a4199802211b440a8075007200f40cc856f0c4219842dd4199807200f433085c0802306640088b18922b1a7492547798ace4b148fd463185da419a008c011095f1f8c8ac40118c6212bc0088075007200f42df86212ef6294a318c0110faa597c52944af906a597c0088a5280271034257401180221de48ac401183a21e6401c80370026004432e891b0c620ffc0e2819b05ae2872318c64f0cba1984495935f15ea01d40398077155a2b048ae82f90c62245453387f7002e4dec54d492b8cc22c5248dc661162a193c32e866100ea01cc8ae82f903464b8458780770fee2ab4533840526f6245400b8a9a922b01e457a8aad162a2b040bc87f711431da494a481383de079c7e947cb9e8607ac78f4779807200f43ea87e30b8119ee3f885be8c6740549cf8fcc833306648ae8b188b0306bc896451da9e218ca24dc5811cb1117641a965e86df202c93942f9884212ba0cccb1315bd02fe3b5851c8177020c06880bf2fed005e0cc807f05f20dbc24d80cb0f36117400b86650cf60a74262853f01760cac1a4855e8e371a7445f892b21b919ee065845d002e1994b1583250eaa26bc8f593d72839126e17c836f01961174332877886df066403f836f0cf619940cc807f002e0be422e88130292126c01d803d234a130cb94871b0fba1f2c441c1892381204e1b7819900fe2b4c3398aee86df06641b7807e8cf719ec57a47f5900a49c23e5d41d0e821d5436596b306921c823bcc1490ef11eb63b282692dd51de6122822e8e372184a0e467b8cda2b4a24dc847029217f4bd387f12e51117e577866915e90be60cc807f14a60be40cc807f08be126a2adc35d1012195c3b4855a8b47211c17183632421119e249912688bf199422f846706de19dc5898aef078e44b48978a831012197c2d18ac08c4f229458445a3962a193c0bb876903262ab421a835d0ab7100c9ae83ea895f0cfcb7a449b833201fc332845f16320be4332845f033201fc23384e9007200f433b8aef15be562c884846d80f2228c58a4467963219e456943fd90265bf21f2c42b07c90f0e21683c285f3066403f82f915e90f9617183632f7d0be60cc807f05f20dba1e1c2cd0ef255921b7c66508be2c6217cc67114a50666332845f03322c72118c04d00921d543a4832e833319940cc82f906de117411883c3159e19a40c48ad0878719cc578436f86de293c3398a4a86df19dc33c8ace85f3013c026804b0cca211c30187f10aee0f0c22e82b1856219c433c8ad08563292c3368a508333013c02680490cca1e6c0cc84e901760cbc22e8a55044719c457c420fac5e144cb9f411581d614b42ad411183da5602050d1990b4616cc3f9405f86de0452028c7652989002e004809d09161fb43f786a50d561f6400580511b7606e40d8819f036e37446c985c1022a37142cb820f1ada035402f8dc11baa4ea46de91630d62556a02fc05101ae03546e68bc11b8101460058009013a1d3c3f7873d0fb201440d881a5037e06f46eb8e0d111a37f41fd805f0142382406b84f91ae21c6c61f83e507f90286004800b00a206c435586a500be4ea40d28dd7037a37f439e87d9037e2234706809d09162f0474680a11ae22fec044811110fe375c5fd86a50d4e2dc4693822706224752088c00900ba48c43e585290b8a4fa470840a18d561a949d4809d091606c45e08e8d0fde06943a781bd07f637f439e87d9037e22343538313041e088c8ea812718ae30042018d2680bf002c02881a5001206c40de87ed0e9a06fc3258df701aa35c410781292a9a1cf43ec888d1c1a1d3c1828df11d9651aa028c00b006e002402e8061013a122c3f687d900a2067c0d581ad1b2e38342e080fd0b2e047c472897500be37dc06a80e31ae2382402482230d7634bc7038e11279211e42eb87ac80bf00246fe8d970016027424587ef0d4a1aac3ec93a900be37c41ce81111ae10146028800b006e002402e80cf013a122c3f687ef0d4a) (ReplayFast.packedGroup 6 0x106e201841a8a0b20ac282481d8fe2207258cc7652ea52c5639492a0961f08ec5aa4a0590562812586c8032f7929767ad8a5c94af152c52b4b0990ea4bf2580c40119352bf64018d1e95eb152470149338ed624ca577c88f1d211b6633f86d895d71e1c8484ae9900a6152572c7652f8d2b8e3b297249537100454d4adf8eca5baa08ec1570239298e0758a628af315e476146e9889a1ba2569c0d12fed0e76171839c94f715bc53d4ad185c650122d9c7d70fb21f6c3ea85b307352b3e436969a958f0b34bea4ac580465dda560c4cf28992afe9b5974c955b21ac9904aab90524b1a552c86b23512a864038e269537201c8fb4a978e825f4a54ac7fd26f92a36435972a95170b8ca504a878ebe5cc215fc011057e2e2a541d4d119e2246208ec0fd023922161dd92a6803b0074442804f009214fc34b84e909212a064528b1694ff202c4464a7d83aa3ca2442c01d163a0124027888516161e342a087550692387a442c049009e17a4037804b114a221458b4a77914e01e24fec56f0c262982123c80b00de013c0258246910b5f7c44282478faa1f6c40a82468bd31cec3a08540803b007458e44638f1e0db41a487431c3d0ac6027804b0aee29da00ec01d15aa0ac434d85770bd22b842318b0314f627f403c4a7b809e012c3098a77907217fa4fec8a325722c5a231c01f0d5a12844fe861300f2229c58588a308c62c5a4fec577009e012c96a87d50bfd17a6589836f162e29ec58b8b130b06007c561849f0bd2124c58186c3114a2c2a2f4c04f009243cc7b3851321e10ac652a867913fa17a41588a7715c22c4c1b78b1714f7195c5614a77a5da576c58b819f03422b0c43f8f0b09fa432a2f4c679009e01240258a7b1eda3cac07081d302b23cdc53e8583158613f476d81a50bd229da53ec04900963cac0278f6900de2b84589824d15e218742e88f70849b013c0258577049929ee027804b03b64004289900492bf07840ee8f2a8563013c02490571e86144c82a401d8d322c74158806f00da00740388af915aa27f48c58b172a72257c95c8a7b14d60a04542924104d241fa53dc06f00da013c00e804900e254e44af92b914d60a04542924104d241f42898f4a93fb013c02489fc94e727cca48915e8a7714ec29a875694df179c98c462d99be12aa2facb1316ad17be0b385ef27fa052c0a885f528c10d8e1b1862c946f0bb413547d3802257b2316c847146d0fc62b2882d0efe10ccb5487d3292a28e490d88970c5a0fc2536c1d3026d1af623c84c909311a1e15c87f30732501435e87212b861e243434a6785720e5ca60943e94c714b406644838b6205bc30f8859093e120c1cd4a5d8b6205bc311861d10b258a41cd8579093d219623b849e8dab15bc41c8a5c8a371b54432851a94c3203c2de40a985de02a252dc031005e3b7252bc4df0f02146a529c839101e2c32528c33f149f4dcc192919702d5293683594892181292e1348807145a24f468f487980221f943f888791d8600b2524c2171f110da617183690739291e0ad813693932724ab149ff8a96310a4fcc80b0dda1bbc431883718ad2796008923293bf004490f47118ede1c446e3499b8022012c6f9496f81ae144c05e49318bd6536401484c48e732004329928f2d611c6e00896cb08e9189e09990048b3722a403c44f783c207cc7e444f5908227e2279c7a32ee1107e3b3871a87fb13f484e43f99016221a1e1c6050b350be64058c4a85cb10845034073880e1da434e826905ca449c17c9333145e24bc03989fe85f313cc27f919d0e710b96203876913aa277c4e888bf126228b417984f7266501ce27a82f2807b1e244cd403b881e4e1200bc35b1229005632988010ed24a3c4f94011883e005c01e82f900761b0c0398011002a299c5418ac11602124c22f40738022005432b8ac08077004443b82e48073124c32b845e80272034364401180e648341e18afd002a15940398013078629cc9938a8d07f22c941348809087e004401c803b007a103c22b92e126fe4b9452d8177154a0d648ef84371f1e165c83843f9802a01cc99383c3151a202400b8011007600f440686c90e122cb41fc8afd0aca103c22b937f25ca296c55283590ce24d221fcd20d00e50f0e1fe8b0100e610449728359087e44ec32791ef02ee0b5ca53801500222014bb6845707862a5455f94b714910f0e03984112eda005c40588870eb210fc89d864f23de05dc99383c307f209a454143f9802a5b4c57a43c38026299a039c07315590b961e1801080e701cc00b83cd153501ce00b82f900e60fe41728a73297629ba172c01505ca201434e841f002220b401c803b058e25bc546840104d2614c313858f1f1925be20f8015002e00ec01e880b22262a2c562840104d2124c83542e5802e0b941fe880b22262c8a1fcc07305f2005c1fc842505c90fe61ff8011002a005c2128ac709260f54313407385f201cc1fc875b0ec22792039c2f914ce107c00883610866005400b8869007600f44b78a8d10121004a3e807312a2253c497893d143a0e0c592858f101a1b243849331165925be20f80171016222432f801107fa0b1c219896f12a224bc5238401143a2c02523c015002221a45438a7b2e562a024b7c011086651f4541441f87aa005a1fcc0110f3a0fe420f83c287f30ffc008877f08660be41b0882d002a)) (q (ReplayFast.packedGroup 6 0x4e422d2c583262a30322cfc86b2d710e8698a8d0c86df4c5420895ab18190b96172837719fe114432f836f00e201bc1ef437da2b6529a172d315032633fc9cd8a9281870b9432e8cfd0b4a1ad42cf83a106fa0b942b785610c9e2c746468c5f0ed213841e28bff1006100c1ae933b0e4a2204332866b17e210bc5138b6d079626f4122863702ee08b406183c9879201fa2d2c6b50b3e0e841be82e50ade158432e864f191a33f46198c5f0ed213841b085a517fe200c201951126761c944408b6d0cca2fc42178a27019609144de974104591696172859f18be30cc1b08c8d0cba33f42708b1d07420df43308d030b4a15bc2ba85a70fe2158432783d5083a01e41ce87f707a654440a78b6d048a244c3328bf1122a2ed420289330e4a289c21789bd2e8208aa48ac2750c0202bc1698a989227485499d89c1080a283c5da869d260a343235ac2e50cc234822cfc7f1081e4b921d0c2e50ade33aa1bec2e50ade33ac412807910660b941bdc3cd18650de61bd837906fa3e8a1bdcf9106f641ba172c9130d6a0b9432e86611a0616942b785610c9e01e445283a117da33941e688030d86308c670882d06b61a744b38b0d15ba42345d143a18b3e1f8c3ed82e500f2197433085610b4a1ad44898863114a340c327882b0742200c48a8cf7079a1b0c6138cf306b61a744b38b0d15ba42345d249158d6a19742b085a50b3e1984681891305ca01e43ed87e3114a218c1d088031056193c3348915190e0f34361870d182e320c642835b155a4d245c28d791695245633486b50cba15842d2859f0cc2340c48982e500f21f6c3f887e3114a218c1d0880310561bb43b4892b242a0ffc20384031386270445e8add147e24544d586c30e1231645d78d0f05a20fd4217860c9357341c62a8b0317560f741688c610ee60d2c0d68308922b4abc48a43a190561bb45f78bdb17f219a41e686c30e1a48545e48bf517ee270c4e088bd0ffe1e0cb8389e7147e225c1d08a1292270b941ea80788d6b0b9432e86611a06167c2b787e30fe215843ed86b48e470d7448a46b58c9e01e46748cfb191637642708dd7138622f44f3882b10c61ad45d9876d1226344c38687091a32342c3bf8dda8d6b28fc41586b51a321dfc44b842f079a4be4618843318b91ad63768a3f0e1a344c3c1860d1a5a10bc144957e85cb19743308d030b4a15bc2d387f10ac21f6c3278821114633a46ec8aef19f6322c6eb84e11386270445e8add131e26ac1728cb50f0e4514217872312c22eca172ca3f09c22c5c57788210fe21f6c327878d1bca15242aa82e5112e10bc35a8bb30e471db44898ddb1a26342c38398088d6b1dcc9c483510f6a09243e942e595de20843f885610e461e0c5218d13013e0d249ac8d0b1bce1ad46ee826105ca2eca6f3c7e30ac21bb442892ee9bcb5a845d9876d1226344ca4d8d0b06921eec3768ddd9a721ad45fe8261083a0e726edca3f112e3e742178dda922728fc34f87830c1a244c21782c71bb74d5462e4dd98cd233ea6ebccfb2426322a6e9c61300f10426ab7864b021204ba6e6c2bd05720c0a6e5c02f01b647fa6e2c15b099a17442554dc18f52038c2a946d98d3e12b44fd429b8aee44b433f829b0db11cbe397872b2fe936feafc84fb286936f608081e7030136e6352880d0fe536ce5398cd7235936a63bb8dc69b3700c40ae80df1171365e0b785b10c39364e08085cf14d9364628b80bc9b1b0344b9c8ad29b0f20b441c86130ade294c37683ab026232a26c2c2d7087e0caa6c1c52d2cd135fe1a38bb89afb3c3c17790748fa31f441f54d7987fe5e4a306c7830c19349634e837f06f65b5435b4c2f811e02ca54cc18515312116a34853c85374e0c61782b5053612fc42287932e8e34942fc94a9028e05a46008d3b0a8d35de36f91609aeb1dbc3dc4d7190d6590a6b7c44323a535b62219335296935ae51688809a8746fc4404a09805e00d432884e10ebe4b246a149d793ae28226afc3731801140e26f875f0a96140a6adc1072d79355e4338565255a3b026aac67722a53536a9691269a871594b9b4aed81b60a94576826a8023004489e4ce38022338a697c0111a5d34fe0088ea29a77004491a4d3380225972607c011181d339e0088ce694070044501436780220d9a120c01104812b9e0088ae69a4b00449784d1f802260da68bc011223d31ee0088c7a945300445144cff80224a6a676c0112e35337e008941099a70044b5d4cc380225b2a65fc0112d2932ce0089664994f0044af04c9b80224442638c01129cd18fe008863e98d30044a384c6180224bd262dc01124c93146008927e989300449304c35802249a2604c01124c50d2e008834a86ab00441aa4c018022476a300c0110c011b1e00886c697f700448e14a238022288a5f5c01122d92f96008916e977f00448b3402d802200b203fc01100fd2ee60089154972300443b9947087fb13fc1fe4b8b85da0ba4769488b8fda222c04e4b858ffe44c25b8c8712f9d2dbe00887eb06e60dc4168935096bf0e2c8e2948696ab1a74403835b119d2d4e3f687e30fd21f6c9bb42fb85f60f141574b518022487259bd5b104f61292599c15b0ba2144c89a4a1589ae2852596c8392fb1196e435865a939303644e44b2581b2316a284c76b0a1101ce43380729647036449c4b1f84763a7a40dd3371035) (ReplayFast.packedGroup 6 0x1eac69c947d18a91eae52f87ab17ae2f445ea88351b65297e5e58a73178d1f261ea838506fa2f6a3d5c2c71511167e4058889012619941e6817707aa0e1444387590e8660643d5888f0d321a4c1d0883914be167c27084e306fa2f622cfc64f0c6a22f451f8e8b112e1f243e3882d0b3e0b1c60a47aba2ba1eaa4fbc3d5070a0be41be8b748f570b9440588890346024c332817707aa0e1444387590c9e455cc0c8cd1297e1a4c558936308ea20e44e189c70662218c56e89f724361bb468d8bff0f5634e4a3e878118891eae5ff87ab28fa27fa049c2f922ae024c5d5869d1016221c39d928107aa0f340bb91e515622e944348b93173e2ddc5bf88092dae159441696da95630be45da4a918ace15945ce4a5f85f2455c5d583d5070a202c5bb837d1b662e7a4d5c6691745024e1c2915707aa0be41ed8287101622240d686310126221c39d9281303247940d189ab08ea29245488a5f156230765f7866917d92ac6336844129c617f4b3b866919c1297e1e683d505ca33442258bff1012297a548c8390bf6218c25f92a494bf33ac67e8c5f18664b4c5b649ab9016221c39d83dd07b61d04c0c846915220124074807e8cdb19b4bd98b608d6b345468d86b5191919b633897fe8c630de42348d7d216d0de61bc94c88c4f1dfc416929086f30de417482ef1e010de63188ef88127202c44481a33032202c8ab83d505f20f6c143888903520e1404986270896155c1bc46278126202c443873b2502455c1ea82f9070a1d0c5e6883910c61bb4bd589ab074217f4556866d195e464c62145fd974a0dbe6799677189d024e40588870e764a04bd491571016297c02788870e7a21bc1e683dd2fe260642ab83d505f20f6c1438889035205dc1c2874306de20e455885fd17721b8c3f881ad04be316c04980f908d20de67d490b720ea30f4871436fb032202c2ab88870e764a041ea83851112193c8ab862706fa0dbc1bc8c1d0a96137c6838c2d19ee2d9c68d8ce50c6a201c2b3933894bf202c443873b2502202c443873d10de0f341ee97f10bf660642ab915707aa0be41ed8287111206a40bb83850c9e2f3452f8093241611d421f862706fa0dbc1bc89ff183a152c5d796771a0d30f61bf97d094bf17ec5e69819079a0f5452f86278aae5f445e48bed0c4e2d1252fcbcd3032202c2ab83cd070a2224327915705f20df41b7837914be30765e68caf19562d3c65b8c1d194a201c2b3902894bf297c2a5843f175e341c6168c5916ce346c337934098571d0c39d89ef065130862a58b9893b74d944ed912698330bbc609c6b11755304641c97f893ff31644ff8c3a97172e2c3d487a5205d2e2e80f87a320452a465488542943b2e2c7a482eb1dad244e06594e08b4b1e9485343859016221c3a183cd0b4a0e841c28c15070a0f541e68bc922ae10bc1e685a5048a11d4198838518520be45808b7e870b10bc40583d5143a169417c9157110e1cecb4491e5079a1d0c1d0824508ea0cc4489838508662ffc6868b0117690e1640588870e860e845e9880b110e1d0c1d092b70e765a248ab82f9070a2e24627983918a90e161c28c409227244c6688433188d244e6098c2116fa2c045e345a5943a0f5495b91e522ae0be42d28b6116ae2d0c5a58b4530722d8a2d2ca1d085e0f3495b91e51016221c39d968922ae169417292e5086e1f9460b8c29184e36cc60f45a5922610dc2d24a91a996157a489c913186528761ee880b110e10bc2c783cd11121cecb4487431522304460c831308ea068c9708895143930662c78c5129c130464058887085e163c1ee824516ab314423a4a9187ba10bc62883268eeb1dd450ecc3316da244e2188c5e8eeb169421984371691169660a8435168d163e3a1873b18c90e161be8385086610461e68c16870b0e142088c3a870b169461d437d85f2287451c912918560df41ac835b070a0f34608438588224b921bec2f917261dd46428a1d0eea0df451e8add122630ec208915719050df651c9819187a3254172841106fa20a44349157183232445aa8a3d15ba455c648912704d2201c51d893d070a47942c78c748eeb318441b86a7101621bc3ba92b90e124b449438a9108a931866418837143a28ec72f8a3d15ba28d44058e051a720ffc3768887079a1cec373828918c2305c41683a898c30b948ae8c40943b34b4630981919fe1004a3e8951125e321c50e8d7886fb202c208837c99ff60644058c8718761dfc20888870e86529c60b882d112e33fc63f867107422d2a67fcac319fd35e69298c829a5b45746464c6185f22e4a5e6cbf117992bbe2d584a4959b00a40158374955b19b45cc4a999f8a076c79b4815863a497c3ab47bd902a1ef2136c35b273a28ea127c24f054609b49ef940895272004c0d4a4382ee55ba1b3c4ed06cd284e3f991770b7126ae68686ed05ca0be462f8bb5122b0d742008aa08d6b1ad403c877d0d3e1d841728c5f10da0b1c48a88cb09c24adc67e4915865a33444e8842522ae612468649138dde34e235ac32d19a90b9698a832d181a0b9498a865f87aa2ffa172c41122ae0b921b7d0cb1f620dfc83f42e585ca4c5467e832d262a0dbc66845a59016221c3a183a1888260fa1b7c3a108220dbc405888905f24c5421f91ef02ee068c23a8bb504d22b7c5668d7e86df16941b793150cc233422d3c49324de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x584a9e4d2d8f3a4f446964d7dabaa2ca2696c79d1a5935e6023923e9abf03ac2af4d3b8216053a696c12d1a0354240e74cff83b63632670c0df198b05749014cb98f523c42655c1b92c1e4c42652c44d16d131d603c88a918612da63ce8a7716d131963d48fb298c31ddc629c80d226d31164c6834929c1307660e8bfe987b188431185c50b062fde50593a128112f660b4862097ab160cafd4bd190e221cc34b4bcf85c60e443f94bcba84a1af25e3c5d127f6151425a4bc59626332a5cec8430bfd2c2621f92e51612533c6af4b879f8240540ed8f3297032e040f681d703d23c7a5c0c63303aa074c79248138f96204c0e981d91e551f2e5c088130f952e067978fbb03ea4062006cd490b2a001c0068dbe943b28747a78ed505de3d1a5bed38f01452dd639d874306512d063cc889a9647159c94c97b8962b20cc2b386552a2105160bc8144960305c407a87d2959b0b3455ec6a50eee1d5a558c42117252ab60248d3a8773132c1dc4aa584aa09fa548c7dd0fe216e2546c74d0e8a1502544c5132c4e51742584a4d809e38fa502c161197127e635f95c50fe615bc71149f781d601240ba87d2938f03840ef84fd1646241c48488f11b464f94adf49ab81fa56fa4a2c4c1259a15cc2df492f82e61872444c57109d21974322481383aa204a422cf312022076c7de42e78f360b9a3e4d66113151eb612d829e8eb304c44a581d303b63cd239ad26b159a131235ac9ab174919b6113822b01961a4a31acbc506c22f3a1d0c35d0741184626b86108c6318c477080db1f2918c606e80e31dbd189e34b86950f2e5a222fec66d16da33ac3358cfc8b3f1afca444093884a024a24dc48b09420274b99446786c220b44a2931c87430d6c60a43859052196a17cc04d056a01fa173c0cb2539024e95b82e722ae33cc17c82e707421f2404983853032479423391ef189d119e1348401058e51f48c9895115ba24bc9c890dd0f4a331217cc2e705f22e92173c09323de455c2338c5509360e141d0947d12a622f423382e70f92202c443873b1112193c8ab91e51a1a1384b449281089e19944f98abd0c69119e24d83a1070a59dc233832d188d119e24d83a104d20b9c3e4880b110e1cecc1986652502317a173c49b0f92138443583a107aa202c44387591112193c8ab981905f2119c196859f0d3a201c1348c590efe311c2b284932722169c57189d50c0a22fc4fc82e7094a29322cfc49b08ce455c62a4467865a0e141d0947d12a622f44a882c706ba1f2440588870eb21d0439d88890c9e455cc0c8add09c221ac2cf88090aca27cc8fc8aab0cd2119c3328ce1195e341425f88448b3f331c665877f0e69126e1e6838507421f2424d859f0bfa0d7417c9819065a455c5d5869d1016189c416863113e62e7a318c9c10cb62e7a313cb8116fa1dfc6d9881f252117f6334867105f2024c5568b432d222e8a2cfc2f91711126e17c915d17690e861ea82f916ee0f545f7809323de0f54c0c83a117f10fc694086651b650e8619687c907aa455c1b78bf507aa2f9c34e82c710d60f5440588870eb21cec4028a8d138627cc33283cd25022f245ff837d86c20fc21b7c3d517a5024e1b7809302ee0f541c2880b110e1d64444864f22ae606417c837d16ee2f6c5fc8bf509360b941d08bfe89371a743bf8a0517da184c5f396d709262b7c55289c3130a2c521d0c09307aa202c443873d0e7621bc196849a86fb1ad41b7c80b1112024c8ab8aef0c0a05dc1ea8385110e1cecc0c82f906de199494091e50bfa0df42cf83a1174a505c31843a1870a202c444837d23ca221c3a1864f22ae0be43388627173e331c5ab83a12cee311a313c8092dae15944e089c71342486c2cc849317562d8ca3e83a118a90dbe1b782f922ae024c302880b111247941c2837d0f5a0f542fe8aef02ee193cc0c83cd282e18c42708635138e22f490d8a3f28fa27dc8d6862705ca31524fbcccb183e311c5ab949305c918c66608cf319ee124c134907b20e21e94234906486df0be48ab80930c0a202c44491e5070a0df43d688870e761d0c1ea85fd034606b40bb981907420f34318821d2d1211d42cf833106de189c58091ad188d1eb65d58ba5235a2e7a12bc257050917f61ed8286893720d4b4484492502126c089844f0d2a066c96e917e8b3f0b941c2837d22ae3344558859f08020b1ca3e895115ba0d74a0784671a01167e63187ad18a5024e196859f1982024c332859f0bfa1ad224dc8352d12113c71a811303360094011849a8f57087434b45fd870a0df41e6915730320be45d28c2719e633dc2fe849305ca449c3bf882d13aa28d444b46b587aa2fba2cfc0930cca0f340bb83d505f2167c35a8b771016222432789f709c218d44e082f922ae2eac34e88070f562dfc5cf835b105a196a3d5c80b1112193c4fb84e10c6a0be48ab8bab110e1cec1728ab1106a5a242278e351b662a445a08b7d173a2e1c41991848d6b202c44480930cca0f340bb83d5070a221c3a1864f30321f242708635138e22f490d8a3f0f561bb44318835107220dc34b83a1151251f462b860d0d692a265ff8a3f14bf18345fb47ab9016222432787c909c218d44e18add07aa0e148ab98190f56189c69c8a7317cd189e6148cc70c4e341a3d5c80b1112193c3e484e10c6a271c90d89c315ba0f541c2915705ca) (q (ReplayFast.packedGroup 6 0x3a348858baa983302741818d4f1c9a398460c8e189b033d146c08fd49b7f401c0ee90e49b0307cc829488b8fb2222a319cb4b1b022d820e6c1cd0c6536ae013819a9b0319545b54d7f8aea15c4bf64d7d8d525cca6bcc1e31e392e0612d802c8c6718cc5c08f2f03e63eea696cfbd03b23f8219bc0df066d32b60ac8cad0469331607f9586995702c403f4ca5819e157c52d425784ae0a1446bc6ab0fe5007600e88d7194924162b39510811f40f480f81d31fbd0076652801d02ca0f14122824b02960f44aec401d994a1e749e88ca5048a04b400e83c5034632ac4768661011e160c1ea8b3b0b36331478b8f531ea23c8479880ff09ae24144da4cc5811e00743308cab194a09141ea8b3b034611ac662901d03e63ef2662c1ed03ce3f72652ccab003a198420e847507aa3292655c3d307aa00743308c510b362c5a5c3c0312a9d2cfe71a8b689677166c5b548eb91d601e2599c4d1093129d66db87a31b552516aea80b2839b2e045c381e103ba3c7200ec01d039a4aec476838891d305d448e4389825a4c442dd8573094107361c481cd11af039c124804909870f4403f41cd87121e749e88389048a04b420e83c514ea007404782e30b0611cc0e693110ade2d4c59f846b09864f4c46b41cd825a10740e68245078a007404785832b262cfc9e9863108d6235e59d88e9214a424c84c8fdf10fe07cc5b544c39666160c7cb8f951f323c5c26184d709fa58c44a288d70a165b0a599c0d101ba3d42474cb3311a223a4a048c138f463f8a59fc08f159d2cee7a887a31eb12cce3d1963121552b3e78187a31df929d61c4824901da11cc2358beb0649296e52d80d901c23bf252dceeb01ba40f235cc6b91e720344775495ba15235e4850495983b6077c7ab4957a85e312248ec04901ca01fa1c4c38911db4f4c1e983d516d2456441f862091d71bd4bfd47eba07a1e8c82146319f361e8c7ca44c39f323e5476f84fd0c610e2620e93110fe204b42dd81cf03920e74261808d07111bae79c8fc903ea4102318cf971f2a18c47bd8f1716663e4a35cc0d901a63b52261c12d00da31221c4c5730c0209e4250414d90662b3a00ec3d5003902b63ff97b0803b1e7400e9139084e0534a0b942318f61e44056401d8f3a10741e9814d28ea0072056c3891672229c59f401d883a0534a11941707a60b0409682e30b822474056824504960072056c12d073a330c056408f87aa023a257c0f11af902ee23f96ab0e12130a047c08f0ade580c05d43898f3a4cdc4548b3a866b1d743b08a74824309142359758817702ec04784af018502ee05d879d083a0532047c08f0f3a02ec0b882c104964f4c0908b68803b0b0409682e326221704a0b9423093a4fc49de8121003902b609682e30b82073c24e87e5066a01b40564335a77a5754ba3816b0165023e05d93d30f3a023ca1181750c42210c8ac8b68811f02ec160812d0f3a4cac8bb871f25661e5435c86eb0fd60e2419a808f2fd11bae05d879d27a62da417182c122ca1c7a204c0c501f10cd619a871908121c7a19ac7950669023e3f287eb0e421c7c24e87950dd6023c65346eb8f2a5d1a204c071093a329a19ac7e52e8e329c23f849d257e1baa198c15d1bb1025e16c8097065106de13c8600815b02b4653414d825a4c442dd87f1123a0e72090c71f0f2201fa05dc331025a160c05d8957171605343d283771972319406d80ff024223ac4699561146e0bac52d83930f5243320a6c7a5182606dc0dc80bb12ae0cc45c5812d06ee160c63280ff0242239447688d912b605343d49103219a401c43f8959081105363d483770b0604b405d8c6512ae0cc45c580ff024223b44ad8c13036e06e488190cd10fe102419a814c92b305c417490810572569402495b31edd053602580bb182606dc86683770b0604b47d98957205e03fc09088e511b205c41749081057211ac65590e50aea15bc088814d04123dba4abcc13017604b40d181a1033e1e941bb8583197231943d480db219a440c43f82ed0812255c4ac88e911a650040904c13817604b42c187a520b20ddc6708c648f5b1eb48b0839c96fb40bc7d9918d2209296e3d490809493059c1dd814e8177107405d40ab85d602aa243c2eb1825087606a80db1da1048e96684c1090e170205dc79d27a21e742ab850b025a0ddc2c19289038a048c2af80eb0176292410e8ce116f908766df8cc481770ddcad48d7f19c21e947c18fa51e363b8c0ed82ed0175048e944879d0aae142c09683770b060874696855f019e03ac6f28a5b198a048c6c04de599c236fe3d280df1f723e0c6df8f1b03be48dc05c4d2d825a4a246f2421d825a4a240e28d2d0f3a155c285865d0cc20ddc2c1852f0a52379c10e8d7f998a2df63d28fd5209a3d1477a80d516f933163d28f8a843b160c06f821d198a1e947c18fb51e363ebc0ed85d12f1d08762c18ce1043904e61768138843b35fc10e869714a62da26bfc7a51b7e3c6c6d98d7e9bcf04b46f2c1c514930cc4524847482470ab40918f3f1e3e136c0cc4123855a010409184db1de2411c7e78b7d85da020c5be4d81a0c241747ea8f450b9e07d46c04ddd83c6076c8074ddb83c6076c7c04d7f81be3ed46bf8f1a8247376409188eb23fe372c06a8ed09bb3057c0ab8fce9baf05640b08f7e9b7f3c6c0418ee29b67076c0f08ffc9aff) (ReplayFast.packedGroup 6 0x296c567863102ba00c45c58b7d12b2021407f826b0302202419982e10aca35c48ff89a309921662215d62d035e2e2a0eac257035e095c0e0879d0b8a29b43f58b3f11be31943d281d5085634b2632cdd90856390a46fc79d0fd6542463290111f0a282c47b88df194a157c2ab80eb0a1656bc79c4c658f3a1e9477a8f8b141623dc46f855f15a603ac7a24b3f9faa1e947e44a6d94da095c59f81c314b52cfe4a585c51b122e2a536c61304ae1e742ab912d1c5d252e4a58e3687fb040453642578f3a0ff435386a50952095c57a950b0e32184c719884599ce2e6a12bc3fd09521e7412b8b3f0aad0ff61fe842508e354dc5b4442b8a5e3a7a1fec86107fa10ac76988731c0d0ff6207841d04ae211423280930c2620e421583cd08e2217c3f58e0710e615dcbd18d7d093e31940d58acf1d2236fc1fe8ea298cb21146328d809c0f095c04986131c0d023e3f58b8b011e07642f385a49b033604be18e9096df1fbc5b7491981a62462541c0e11505120e7ad8482841f132c1074ed79e4658f24a6c0dd129902ae06d80aa902705dc4094145886605126fcc1610c21364606b8d909b2705846c94a6d82b229b26ebc59b265d150e6fc85429b5305746eb4b2785463f9a4d3c7151b5115e627385788003056c000462f8d1a18ba28dc7850a35083e06e820e87cf200c1f344f7996e152c64642579072184c3ce84f70aae44bc71a8b270fda1f9c35287d90126107421082571dae38c44528d0b134e2ff276bc093173513de27b804b1dae10acb0e84f70bd6179c7678ed289ef13dc0248ed781d62ee227bc4710856024cb0e8e351d223b5c430846509ed3b5e30980932c3a44bc5cd4e93914a333a6f1cde3186536ce0ef81e31e5136065b58b610ca62d5a27bce931b021e9427b8f549b0336cc6c04ed390be185c59683b32fe13abe8c3853c998b3484646865719a12c9669897f088573abc59281b3034e5f2c1ca885910c2217c3098521085611945dc80eb1d8110ae57a884508562e6a592c4710f3a3b743098edb1dae3b7476f86130b0605d40e888450c6230f476986310fd6074452d8acf198a2ec45c58909042a2c9427e8e369dbf1e746af4eddaef63b7453b8c0c9dbb3b5c02480c117713b5e76b86131d5f10947574edba82e4ae47574ed788e23b5c0d584651d813b5e76b80f902ea2fac2328324845f08bcb57810b00593b5e3ce81750c46218476b8465045e05241ed855727060b9a76bc79d0d1a155a769ced31d5d3b5606f80e121493b4e21693b8885721bc2154ed1883a356a767c7470ea2151a761cae1162e194c57c4603a5d257ec3014ec1844e179c1164eafaef62da2752c079161e3032751cc8b114a32323e2c21d1dfe3d543e2903e9d3f03ac2ae45438e9a1d142a14e9591ee237c5694dbd811236f242ac8550c3d3a4e87787a521352a065408b1c8b4b42b42d291049d232dac744c8a516d939fe34b869b09d255ba66fd78119bd1be626c87008d6b1ad45da46b38df21aca385d6ab0e16443a180c73b0e860c9a13dc27b060138b60c381930d2d30fe2038401187d0976aeb837504ba0c126d4c27b1b51325e627865518b92e0602795bd09762e02649cc931c5a07640ef8fc29927405c7e881eb20bd1ace64b8c9287d721ec43f83eb0d6539b607a855c95df16ac5774e678ae21932730c2770d95388635c87a51bbb3774b7c4dd99bb23882700d09f0f5243d24accb8b14b638021f5c9d5228e0faa1dcc50f07711bae0ba861c8d732564375421d843a1ae2577d2e915de127c4068d7c9cbb138439c495992b25b7c7f04d2d9a5a5b9a72cc3910576501a71bce371fbd2a9655286c10ead36fe3d487a51b7d39565ab8b6b0cae2d2a729c83516813946232889a843b037c10e48ed91da393e8ae861a9c8f202c9334e439e8a406c0f38fd49c0f198c70348ed91da4574a1981751c8532e65618b170caa2be2609c25b06ea0974194408f8fd62e2c0e9808f12971ea4609408f8fd6023c3d2894a959f2b3c3d28cb89c874dac1ef4e378f4a401a700c7eb198a18c26f3c535061d31966f387ea8c6318c43d28c649bcf379c3d28e009c0f2e6c422ce07108910ae2158d5a9c67396c3d48eb69c5f024c3314e078f52381a4a5c94b1715381e3d190aa908b42943d2910283ab211470381d503a63c82703cf3903ce3f2253ec0e913c9252e0e990068eb3381c3ac8a7d12952bd6a838af50f4a39523f5d0590fd538b681981d320190e3e1c792ce9c03380481681d31ff938462b898309bbb37747088f2c92b73e54018895a9c5702340594e298c76198a713d0972076077c7ed4e219faa41840f5901a861b040c1864e1980de187213ac275005938460ef8f769c0f1d647e14e0582d234ea696cd2d03be074c8104e0382ea0f7a700c1d703ba3f1a6fcd51315190c2e39e874f06150bfe2b8969329650bd617a82ff0ead37d639e874f061137ce3a0931e991f1cecc0646f98df21bd46474deb858e55026f2d5d92baa066a180c81928a10bde18082f6891300b430084889b5705748e64cf5900e51b2011c0231b55235eb00940711ad0ec61d88cf50fe5296e52d8de49bcf379c0eb81d31fb9379e80e81dd1f7936ce6d98f7494b7037c52d4de594b6038c06d8eee87830094b77425b84b60f041ba4dd99bb2074c0ec900e9bb33f1c0ef90349a9f))) (q (ReplayFast.packedGroup 6 0x443a10ec21d1de640fc1769048843b08740b081592011087610e87c5046a241c46c8cf3017a0bb476c4dbf839e04146df4eb987a601fa74fc3510ee6281c1848dcd059e0a0a169c2d31d2335fc2de43c18ee60f0425085bb05a70694082830905a6066a12ec25d0fe5390e27485569c6f1e6c5664e338ae22982717c12b18a1381e171947e9b7f073ca1f83029b6703c47154d8187aa114a5f4c8010ffe200c5f44d799432157a6b8d43108e92af619f82cd06062af4bee4d5d85ae10fc87d4d278aaa2ee267cc29906510f261e583c899e73c245698f5c994b3294ab793ab039532960c486bb0d3615543c68c49025638fc5f5874b0651325e0e785bb27725aac2a0472390da1c8a632c4a10b75318e67c855e980f0bac81b46478c96191c274869a97e7203c96a4be390e65a121ecc8a300f10e3e1ec838e8e0b0ab4382434d869a45e22bac5711cfe191a2b9c87323e509d6988812d22661fc42ba8573039e0e74046827497bb538c62f4bd791462daa5d4c95918b907ce7a181f31fa52e3e3b991dc9717343462a81fb18512df67fb88a312b325646904b73888208aa59fc09d09fe13e46ae4b199a3233dc32a8c8685171d1439e828b0f65296e6b18e5b14b6028c9418eb09563253c49e8ab112a12b3e51d893d147a2ac656e8269118f449c46383869557325c61d448f8f1e123c3da4a9999f605e45b54a8998be2ffc5da8c3326863432541cb6b168a2d245a1876b058e106a16ec2dd19a129f63c6854694db037c06c8f0094b7296c81f80db1de5296e06f80d91dfd26be0b785b10c45256e04e84d509923aca4acc1fb186125165898cce90cb2b84581849315850b86bd78b56811f0b84432808e91bf1f2c55687b890cb21848a8408f85c202743528613011e332c409cd070926321a388c657190d0b86388834905c11db6024804f0a7d1c4604782e10c2e2c2c62844778e821d243dc441190062f9a1ebd78b18750e3e1eb807e85c34574170838f10c21eea1c7c40f084210740498613011e237c62c8bf9199634645d78c871006195c28483cd18590e1657e82611b8d0b862078421083a024c30983ff0a92204c23b8711071e1e3470782e12bca2e6c1c28be7173e31cc6238cc719920b1c3c18072870b1db41c28b7717562eb45d2835d0d3a2e14414865b14590e16434876b058e4a345178a2d130a0e142088cf31a0a138434f96a4882300e4249966717dd0e165ed8c8318fe32141ae869d07090e3e2c38549081e108420e86131072156403d838f08222f9c5cf8c731946311c66382c70f0e01ca208c40f084210741ff876d08222e645588bab0cae2c648df8b848823104432b928d145e26144328bdf16322fd2432c8010cae142401c83cd185110465ed8c8306ba09a49279147085210423b6cc3b17a62e2401c8c548e2311dc409840f0842107404986130e22156470782e11766024c5fe8cfb1916333c62e8d1306ba202427085650eda0b1c555471188ee204c2c384210126184c41c807b0aaa0e3c5d9861310d2103c20e8093196a2ff46458ccf18ba342c3c384df0eda124c163869d2e0a449a23bc8130b0e152421080930c2e184c41c847705c21564ae7950300f603ac1c78cd11a4246d45da841d0c2633441ff928d145e26143888bdd17c62c64602471188421074207861319a20ffc9468a27228e1c44163876b1072106c4ac842f035e3b0476981cd135d1c466208bd7171e00e463142e185c244ba23bc5870a92103c210809307fe2e6c4328c5f0e2215643c695e519a211dc5cb8ba917561da42709773170911de20e8cd101262e6c23b83ff058e4a345178a27130a451c4ad835d07de251412289af02f233f24d7cb4d00722dca4a2c42112b20f6c4a2495b97ba2fcc60284932ccd1c4620e842101262e6c23b858700f60e3c2528cd1050e32345ff8bb5135e34321c7c711101a1b0c1c792ea92b30b1c1ff835d07de05dc0e3885f1da1204e2078421083a024c309808f07fe155c170912f1736237c4098c5919ee2fe46658baf190e200c1ae8015112a02fa46fc08f1a350fb616383ed12a2486c56e8a410c1a301c8938d2690cb024c6904813812634623f5d16b061d023e212808e8f97012453e47a1a25a198a2c0c5772f89023ea9b808f16d22a042c046f7996e229465a46319e8236cc80681db1ee5160630b8c5083df07bc79e44718996022a12bc4cb1511023e12b808f0b02198423845ad80f208ec6394581811e552a23bc4250cc510ae0448a8284d711e426484b283ab25d425941bb90261f2c54c81df1af1023e430879d011e155c71a8257037607543308b688377023c0ea879d2606157a047c25704d616b404781bb038607442c181af12b1023e12b826b03aa06bc0dd8661011d09ae0ea825704d6070c0e081d1035e06ec03c823b12b109ae12b81bb04ae0754135408f811e2cea135c26b0be9075612b81bb0c26095c3ce81d508561faa0eac61304ae1e740ea842b8aae024c1704333921a3582170c5810cc5075612b81d504d706bc04741d584ae07040ea85e70bd6184c2e281c30b4a18c40ae8605159e296c11b8907121a25d4215826b05c242a485184fb2be6219470042e18f46256c85080670dee12cc23b8479093e4272135c63102ba296c11b89091b46241c47e890d0c9e1e943d087a921f206bc0238eb90ebe) (q (ReplayFast.packedGroup 6 0xd74134981c84033bbc5eb843b086a42dc2228a88824f49ecb4983511be632fc0d296c718c9000e0018093206256ac084c079181a229c5e2408d99e24eb2001c0030d2e049c04681c9061a19b2046c1270212000c349850b0d2e07440468e2d0f563b4410d8201046a0cdc10e834908a60f5477790cf2092058417a4337976a2dfc2198b8885eb41247f78f0919fe3d7211ac47501de0d247604201a16a439c8278ff91ec23bbc0b0823901a60ddc484973b11ce020c08e8f0d034a3e9a093c0030d2e111c23a83491db5042677e8003811a189464d8235000607240e582f502120c3410083372266049c2f4434d972630845d7433783a23bbc81290491fde08e448388fd1b7a4ee47ae42018006072411a82f5040204260e58337088e042448d8474866f15d41e6873485eb251c00181c9050e080664d887e8007326c04681890d36080417a91e1000651bc77540038eea142c7778a83219e41247f790b52d92058435d8539062a0c7c76a90c9218a4254842823f09ae1744152800312190bd611a8eda84030a1c100833f1b7e326c10080b117723a92143c33f192d0806a3782df03121a6c3218177046a326c439808d0cca114c71981a5079a1dd4143833f0f362af405a831f04020bd48679049212a42140b082a5066d0bd638d88a526d23162143c84b0b0635c4873904f1e1a43840b080d91ae6184211acc9b011a1e741a6823503920bd4bc98c9b0c8e15fc14385e885eb072c73f946f2ade074477793ab2772433c82490c91eba28548b98513218908d62fa823503121a6c0c68641193621cc75283e31a4e0bd441d81ce8beb08d40c48641069a326c439808d07c63bbc1e68445162617d460690b5086a311a11ac34d193651bc777819103120634321808d194a47843ba8a83216a5b249dc8315046932961a48c97888a11d21a6c34d10e6190cb4243ed83f6309a046c08d0392072c1f68c9b272e1a5c186844122964ee4113466d889619b2552c7771cc1246e27796e8869b072c0e480b106990fb61f6808d0392246c18681cb128e4ee4225822692370fb40468aa50d26325c48d8eda96ab111c5aa491b8396111c9dc8227088e0eec48d4c97888e2f849c48b19114e30ae1e68078954b0fb4223808d039607246158aa52772089c1e29198821307241e583c5021130ae1f68447011a072cab784ef154a5ba423a4aa5888e4d1a1f6c08d0d2e15d432383ed0afe3a942db81c890ff15d475286470afe16da41dc3dd025d0fb62ba8287879a3b62046c08d1c5a073c082828707da17a675285b787aa5dd21f6c3c52ee90ebe5f08aab10222c641ae88a51bc610cc4ac4287811a073c09582870f562d52143ce2d10e6190414383af07c73bac703883b1db10ebe143808d192d0a1e04681cf1c5e11d404681cf1c5a21fca3782871df216dc0c4869b0c82190c4398105022e0ebc2048ec0875f05dc777842f075e329434d879b0916199435d855f1af2304c03d8a13103e215c41b83ed154a371c61582890bd233ac62f8bb516da30cc16383e2994b33a462e8b6b1a423c0461843ed9dde0fb42f48c5f176a2ffc54d8d0c8bd322947818b6687db3bbc5d98c5d07da3482143c08d039e06240c88643020a21fc23a82358d361e340e7812b28de32943dd87b905821d0c3b78235050e2fcc54883df076a097c244853901f22efa11ac235238e03142f4487f811a21fc13a833f1b7d21fe43f8efd8d2e586c349487f811a21fc64bc1cf020a5dd24a5cedd192e3b7a43fc08d039e04ac0c4969d0d3606443218873020a38b40bb86651dfa0cfc3cd8e372d0a0b341818abd0a76464405a86bb0a720314180842f1dfe21fc10091c71de63c0c6758d1b186604cc4a54f03914a31646728c2d1e0304cc233420184022daa43fcbe310fe080277fcbf3091209c41ef420199d2348468c8c310efe04cc8a990ff04013bf6439833f0f3638dc1668445151e0c0a77ccbf308a51c6e62f840317fd02360d2808d0d2e1a4c3d5961b0e352a265be8a889deb22944acccfb0a0a33a2408cbfd17de19545ed408d811a256417a88111dc2206e1ea8b129023206c046895905ea062434d8643034a38b44084ef396da2dac4528b669de32ff45ff88a517f13bbe7788eef080e4962778cbfd17a610145bb4811a7723bc477088112bf61242778cedd1dbe325c777cbb30802317240dc9591c5a3b8c40d4eeb87aa3a9240dc18912b2023417a864310e6069440d8ee11dd6204640885910b263e7a775c69b1c6e129264bc657080630ea40dc959011a0bd47168edd1dbe202433281891caa1a6c32188731c6e21fc68c8ce91a163174690877f0ac620ac34e92b48e6b3034589881a85eb062434d864310e638b43c682f5192e150439a8ee387aa0f147524945962625146238405173d1cd639a8ed980f22c4c16e47358f761c3442b83cd10ba1cd264bd685277125660d28e3312b2114a5f1cb4916d6100c5a24959834a06247168e9110321a6c321808d0f1a2f8c64b408d9c5a023434995091a4e01e45f08aab1db207ec4ac8c270caa305a770ccd11d26332a76fcbfd0cae2f6a76ecccf188e100c5f3408d8c8621cc04695092d0a2ca217ac0ef05ea38aa76dc3cd08a53b6607883c89da713c49e44ed184321a5a760cbb908a533ce7a58fd903b640e23e2c1d12d3a18c211ad6ab2cf6) (ReplayFast.packedGroup 6 0x14161ae85048beb0d241b6910d053a360c19245e990da5c3a2e4c0cb1226123a2e1c349071652f414486ed06022632170c7e105c116de1a495e4882320042084511a59a3182278c8030ffe2fd2236c44b302510ee4198361141d10e63c796a087ef0b1c03943e3914a31621ebc2db06e2097a1e0c61918a10ebe80981eb1f950e266d483311f0d0d361a88e9c86771f643f6900301390bd66fa8bcf06050b863ec87ef0fda284a169d6ab04f62efa143cacd059a2a3a13ac71300fd08e61768eb1146d08765f5940a83af08740eb85c2843b40ac0f08f36836f1d749ab412790ba215c3f9412586061ddc72c40bd9bb63c62001c0bd00061f6439e888d036e074469781c90396049c04e80350fde1f643f687e70fc2284c0588b9b015e383475f8de917f634fc004816109a604946e8862d2ba217441508bbf1d5506de3f787d90fda1f9c3f08a130e7a22342fe869717363b22093c1d10fde1f643f687e70fc2284c5cd93b91c1a3afc6f481b71b1600240b086930112142cb9d40bd99ce000e001809320620424ad58003800602f40938c9b0bfa061c8fe81c9061a2dca093c0bd23de02f4001812720be061c10e843f26fe43b4900900d03ba3bca10ec34908d9049e05e9327017a061c093969d034a326c001821d02ee2f843198811047209d4203904b1fe2077421f90b684eb08e46748c8b19f6159c2708639117a28fc21f937f05ae30c413a8d190efe355213ac3490f1e0c9c157837884732ecc5d28655172508a67b18ffb03b6414210ec0bd024e0694100c875067e4b941818df3191e2b34ae24127817a326c5cd91e925c902f613a8003017a049c10081c9036e0b4c0658bcc840317f4bb18234836f08b411484470619049e05e821d000606dc82590d102c202f481381270396072410081d10472242c92182e1050e212c86885830c22432c0788bb885c30724813904b04025e4c22942d3abb60a1e8cc84f08403058473e969d1fe2074c0808b6b16da2d745a48b43168a08e440185c9058e241c03a9534836f049c05e8eef22660b82093c0bd0392000c0938275036e409c869904b04025a7431981d31fe109d605e821da26608720dbc0bd0392000c0db903320be09d40e88239120e2574278830d073e111c21c90ec84eb5a746498be2836f000c05e8127039206dc100c4f1050e0c320dbcaab1022100c54c82d317c5049e0e581c92bb65d8c7719199024e13c47f8902721a6412c0e98e54824f46642788ed303762f8a05ec127040202f40db881b04e9080605e8201024e000c0db8b9b21a60b861ea8944836f0b8c988812d07121fc4748839d030a06da05ec2011dde049c0bb8003017a2f7460e86b506ba0b1c1f7921b14660b849998b8285c305dc1008127000602f42fe818317360b841d7844708ea330c0958b5485c32f342fe844b0196604c1a48a49064902f677790d321a2412c5f08b9b155620440b0858306ba0b840e882391216490c05e82f50aae432c229884b0c210bd60e88239121a24dc777879d0692425c06f833b054a0aa484382af20dd02f60e88239120e2364777850b03a2032c7af80d301790b868698aab173605dc319843512b2228c03c880f079a3a448f0810530523b5a13accbd19a219a46604201928e080413a821c8403049c2fe800304022e6c869910717c63b741eb82e12fda3edc0858595201a43dc2e895fb21f9080609385fd02ee000c10082f521a62c645f08633155620441ae84351de90bd65f1817704020b4c17084531afe2982170c10530521f12169cbe1155620441ae843508062562100c3510ee60b4c40c83c0824f0624093946f0439049e0bb81270402000c17082f5069a317c6908bb516da3314668880126f63b6c619434d9dde05dc1fb8edb20921dd421d8a8285eb05dc1708eef1dc2434c86885931f460634bba42e19dde160c93d84dd09d2390c11a8453219639f4868904b10962fcc4ff97d12fc60d346fc92cd06ba2e544dc90c71bd6280474585110dee22b2100c12708a60f540018177024e0bd4100823509d219143ed8cbf0bd20f8c71182e1198a3234686912519a10b861fb9049217a0b8421dc67703ca33a46268cbd17da156c63c43f79caa19dc67483f719790f8e5f183d70cee1c6c69043d799d231342018bec8403000c09382f50b6e000c2299693197e0804406849f15490806b4984a308762f8c76e820107c63312100c55721ee440410083d687c73b741f1894b0ac633a22dbc003024e0bd422985b7197d17a69748aa48b6f0b3c27486450afe1f8c3ed88730b6e218c1ed83dd039e02c4a218bbf1d5e14fa21dd0bf1dc2434c2c890d087c73b744a58edf19d2342c68c8c5d101220ac34e877f25690bd693d87410eaa114c71981a5240d0806be884032fc5049e0938201043b0f5476c42018006049c1008eef043a08d476c82f506831dbc9f342f5a1a25a4c86984a3217e13042c8803d218e32f465184ad19910876001820109d219142bf878d1db2349c2fb85b72772073a100ced90ee60d4473b83cd07ba53ec3c7836d0682280a093c177000615c493d84e9024e08d4a378eef21a2412c0b0820110324b542de92cd034a5a7409590c706aa29b47f88d731b89080693d84e9046a08741008078846b53fc6758b6d0cea32da10ed5cd17e50806777820118be2ed45ff8d0d058e)))) (q (q (ReplayFast.packedGroup 6 0x1cf443087b51d9a1e940ba80110356391463688fc86730ce439e874506521edc01b8af50616222c0de8b3f190d0ce639e874506521edc01b8ccd006e3b3404e848b0d4a06ac6368d0686170c2c665432990c2003201bc1c1006d0c2e04e86a5102502a604e848b0d4a321c9c59180806f06bc0068861035605d41ff874d0d4a1a9c35480a90022023c37584c50b0639044ad81c30cc2197413289df01ee50c42ac883b0cca2bc458b8b0315f200dc561426596f2027424587450e9e1a9439e8c53060e1ed46a78bfb1abe302407d97851a8236646ca8d9d010a3722054c00d10c206ac35386a9011e13140e1846f015104be04e848b0d4a1a9c6438d0f1a0e460475386b109f635a2054ce41001a21843a2873d0f660274245874f0d4a32941838af51a9e1d3c39e8307013a122caac86a5175e321c68390d52302124c35882651b5636da006d1b7015200340b6830b025e0f1c35386ab29a62f0c3a2874f17820ca2185c30b0672072c006839501521f9c18582e1001a4664a9192311646308400585210e7a48240b687e10fb2218cbef87d3173603ac75f8e0d0eb2291431643939be23a347658baa86730c2c39e800d0fce0b840de8a7f015203c4904816d0fc21f6443182c10fa629344cd82b715e23b0c522430b801a06fc1c9800d2a9a0c2c3a787ef07f602a40b687e10e7a1f6443188871782004419c845987aa3bba19cc09d006a39d46f08c971aa638747268e3d09a60bac0228aec81530034aa6816d013a1f9c352873d0d4e1aac3548339034e04140978377078e534c22c82e114fe06944328ce7005a2e6c0408eb71c62358c73d8e4509f602a222cc00d03520ce600687e706721164170920903960e548cc8c21095202747068eb71bd2358c6e884fb2ead116604e8339001a55341c9830b08b238246f88d471bfa13ec1778b9288b30ce4006954d07260c2c39e87d9110e1d3c3f783fb18ca027401a800907aa34a47778e3d192e387402282a324990e4e0e0800c867302743f383391c1638241c982e12a6638321c9c1bf00190ce60048c65001a553404e80350fc21f9c39e87d910c6301c5268e41037e0b8490497df17363afc7188161249a0a8c6948e448357027424587e10fda1f9c35287d905720e4c46b400d8aae307400681ab0aae307419c81ce83571f843ec886317821cf4bef833b013a1a940d5886519ce2e6c75f8db10b2a11643a7873d060e41dc5cf4487813a1a946a98e1d090e3a122abcc1d0e7a155c0d783f88aaf307419d809d0d4a1aac354886518e2198a0cac7e10fda1fbc3ec86630aae1a140ca4c53801237dc06d8d46983b30740e28d2924453076006833b013a1a9407888651771003619d809d18ca003460e833918a62cfc63985910b2e36b219cc33b013a1a944328ce710961cf40d5833914fe03ec5cd8c931d7d12a62548b9a801b30741ea80930676027435281af035a0034aba88651a663bba60ec84b0e9e1fbc60e809307aa11bc1fd8c61067e3bba2f9c5f302a130de04e848b0e7a1aac15c8fe8983b32947ff8c6510961f843ec8863058253d468483d51a522efca7e8e41183a30da652c0091c12038c6fb4b2396460272097c1050fce04bc0d482e0992f37f40b08e74980f1d1439e80ef180d0036632884b013a39d47388d53001a3682649cd491b61318604e8e751b42550c6f04c3798c2212c04e803523fe49344db8e0b186e494260ec09d183a34d472b43b1876a0ec2610cdcf1841116635286ab2a3a109c22c4c65813a13442698eb498c355a4ab94c539096027475f8eb71b6200346b14c37813a122c8954c219c16056c6dd4c1d85520a9470b4c078f7234225fdc06d0abd2f8e03c823b1d312f7630d800297b301e458186f1160d2f5e038889c926f1d1439e90b90f6902568ec945b012a5f9a247d4e1091d14d697d8936861f14d43c6852f061e1ee25e8c78b1ae92dce5e88b72978b179c5ec4b9d8c0216f253bca7705c90a0e64783031be646e41414b838ede53325b9c69723e21a6a5aac7bb28761ee2591c4c909a63aa258cd1bb250e09fc015849e87d71d8c1f54acf888a3a92566d4331c051f163ea87c4957b1d4c1844aa596762d9a29dc4bf17390c7618e853a9533562c05d86d488cf10cc2334a8f933a370250ac82714292a065408b0a95131d0c6d34a83a67e01e2536c55908ed292628c93ac946f17fcb5585b8942b208c61b45f982da15b2198cda9066112e60168c5b097100060218000871338942fc433186620e240ad8f7894271e9c2a946178c2e01fa4ffc70918a5257603c8bff179207ec5e9425d820e09724acceed180e40ea4a5c4d70c1d2516ac591950da924de2b885bc92370594a31491382be3df247ec6d31a45171e2e3975c91eb09a43b382f290ff0b1c436971e90bb201c56741438286017a42bc3dd069520ee024804f14f9204641980168f9312b43e447db901e180469847d185aa33e23e2c7e30b7d1eae921860e8e6b124c3c78773068653ec3dc86ed0a9223d238dc6ed21751446384851125ad1c4e26f875f23911ad62b187228ceb113c8f1466d8fa25c62333c567104a199c25691bd1646270c4f38851297915a63508569141d19162cd8c588c73112c52845e98bd218e2321ca3b14725e5432d464189de13b4118802c8c232014028451b895a146a2fbc0930211) (q (ReplayFast.packedGroup 6 0x2f6c5c98c3f2105002e005803f038600240b987450e7a0d543da403f817e070c766800d032d002e05f8ce70fce0b8400686a50d4e0a2c05f8ebf0012003404e86a50d4e1c643ce803f036606740d88de91ac60214064800b1d6d032605f8e7b001a1a9c35287190f3a2f0444e8e5b054202a606d82388017134c005403f817e3afc6d8815f0152358c00686a70d4a1c643ce809d017e3afc26987e705c200fc2d640a9817e36c475f815f013a1654004819f1bd203fc08f88ef1376344426987e705c200343f084ab1db21714090403f89f63adc5e0889d1a56396c15080db060d002e27d80dd2bf226542a94009801a1a9c004804d009e2f5c00591d5160d002e004800d0d4a1a9c5ec800d00122f5c03680bf1d9a0664005850b0ab1002e0068bd7009637540248d8f03b6056402680bf1d9a013c4ad800b007e027401a91211ad238e4677408f83aa22e2004c1bd032a02a400482b7017e222c0968ce70dda027418584ff1a8e023c01bcc0f2aea00da047c6ab0d5202fc4458129005a339c0478ce3034e14bc0648d451aca0764af841958152002437687450e7a06f459f8194837b1aac35480bf0152002415b888b025200b40968ce70dda06f40578c0f006f1aac35282850fb202fc39e888d1dde00dcae042b7801a1a943538be2801302a40d580bf013a1aac35482b70b06222c0e18e15001204a4096802d01020ca46b484ff014a23446d1896d12120ce4004823e867302740328159092a375423c8feb1d650ca635586a9005a02fc39e87d9037a02bc44683291d090ade05481ab017e003430d9303177a099415b8ebb0ab244bc25442b7801a027427c85ac815300340d580bf056e222c0b781c31d9a1a9435386ab0d52065c4758129025a00b4040833906aa02fc35286ab01520a1416f8a5a815302fc04e848b18da02a219cc0bf0e7a1f640de80af111a39ec194cc0f1ddd0c2e00680790d4a1a9c64186f119090c1e05f8e45008a396c04e8035174d0ade05f81ab001a1a943538bbd04ca0a2e5f18ecc84cb003444e41ab817e003435387e705c21a945f181c30fce02fc1708ecd19ce302c5cd41998092013c546809d001a2f5c75d8d8f09f2369455d41958f66003435386a50d66324466c8c94817f02fc037800d033206543308622833302fc006806f032a557c3108623001a01b40cc85591c6a2a0a0ccc583001a2f5c027895b0096002c02686a5051606ac53a801d14f22de40cc9256835700341458b0a832b02fc07cc00d17ae013c02586a50d4e0adc5788bd91d2d02fe39e87d901f2221c05f40f9884a02fe05f80f9001a1f843a28899032902fe07c87e10e8a1cf43ec8899017e221c0e181aa817f03e405f84250e7a1d143da87e1113209920d5c7b504c903e607c800d0fc21d14237846918ce226c0cac34908a504be0ba8aac81f303e40da80f9001a557c07c812f037e06a405f874f0e7a0c24352954d032a306424381ab001a24dc0cb8ec71bde35a40b089c8832b1d3c39e8305013a122c3528392825f070407cc0f90e7a1f64443842501f303e400687e10e8a1fb43f787e70e7a1f641838195181e068c0dc830b178a04ba185c74f0e7a06e4184800d0fde1a943538719186e0e7460c8eef090d0c1e0e181950e7a1d143da8475089a099600684528387003485c4195832a1cf43a287b5001a1f847288452832b003407c87e10e8a1fb43f787e70d4a1cf435387d90e322f140e181af025f30d4b3587b881f303e400687e10e8a1cf43ec8887017e1ed4229844d113503e63a2873d017e1ed407c81af084a0cec006819508a503e639e87450f6a0cec57a830a817f003435386a5126e1c62056c405017d00360068473001a1d143a7846b1a520c9a054c74f0d4a1cf41839077175500de04e8e1d0d623a12008c7a10ab10036008800d0f9600443a2874f1a5227ba008c0370e8a1d3c352873d0fb2221c00883290f6a553418280a92a122fec60c8487181e1162054c0a90e9e1cf401b80110fb20ca4aa683050e8a1ed4006816f110e1fbc35386a915ea0c2c30984c5015a0fec04e8459190e39ec27c8e70815b2bd439e954d0e8a1ed45e181a501f22fac09740a98e9e1cf401b80110fb20ca4aa68305110e1fbc35281a9037e0fec60c8459090d004601b873d0e8a02a419487b51a020ca400687d902ea02a4008873d0e8a1ed401b8887013a122c3a786a50d4e1aa46af8bfb2a1239241848c371832121c05685832b1613144ad82651a6611620d5c2e905da352a056c6ab0d52198c63881c481531cf43a287b906522bd4054888b061502a61948af50e8a1cf43dc80370e9e1fbc0568309186e0e7405440ad801a0ca457a87450e7a1ee40568613061502b6006832902ea2bd43a2873d0f7202b415c8c37161632aa056c1ab001a0ca457a87d90e8a1cf43dc8037110e1d3c3f786a5060a0e740d693b907f6150c32e8c871a0e339468c8cf71dde02b465841ab86522bd43a2873d0f720c2a01bc46f006d023e2ac966900da338a01bc00d067200dc04787450e7a06ac3da86eb1116357c5fd8ce283570e54006816f006e1cf4bef83390d4e1d143528c630e2e237c006808f02de18740d585571972338a2abc037034e48221cac00d011e00dc4458e190e7a5f7c42281ab806e396c35386a9001a023c2628eab0672027424587450d4a) (ReplayFast.packedGroup 6 0x32f433b843503a217d476c83490f1e579466385db19921834230866f198217dc5cf45db813a33441d88cbd0bea333c3c78ed90e1a491c750834d0512307c5cf85db247a10a22fac68f0bea3322347c461145633022fac09d07c217d21d8c09d07c20ec4664867519961a3c66785f581261dc42fa8ea48d1f1a3c1d88cc90cea332c3c48843013a334457088771db2345c3868e0f198e0d346518b9f0cde2baa347c3b1199219d4665809d19a220b44108c1f1d4201e233ac09d06f50ec604e83b10c530dec66543b188c2330404e8cd110521b3421a81d10bee2e7ca3e921b146629045758ca3225e193c99983b08bef1e3c4398773087212543d084e9088a4cf2230c09d19a220a43c181d107c225542018401199e2e7c4378093159e1e8204ed537013a332cbf28c1f197a11845ab84310bed118665e809d19965f9460f8461199220c434f835d10da46c422786752e7a0914c11869119824e2403c8ca30ace2e7c3fe87852e2117de04e8ccb2fca307c0e881330b4e2e7ca3e894f1cbe45743ab80788b4f21c43ed4461813a332c41e8a1e876328ac667409da2ba1e7403c809d26d6307c2188b5705ba2c7a04ec0790ffa0d7443691592a6e49dc9b5881f107a32f460f8cc90d3e1df437a87d70dae52f41448ca30dd21a443428b9f16ae3304200809c86f733443ce85f71d250d8e41c85a685bb01e42279709113e5dec2129681143633246518cbd0c9e199c66042d380f24c543ce8b1e8193032416940158d061a3c67e810900f219940498d2105ba33441ea8bff0806005464642dd8d1e042403c837b02121a3c03c80931a420b74401865e85bb042403c83d50d1a1a3c65b810900f21a0c67e8245012634845ff840306c2294c37683631a1a1c2468a88310fde0b721b1c24506c22a8416ec9471769042616e868f065a212c508810885bb08ec34782dd06c6118434783e10762212c2298b1116f90ec62b7884b07c218a454188a308a62df45fe8bb31a26211c1d88d0b0de224521d8c3cb06921e3c22388190ede263413a80c106560c943a983b08c530f8442588a308a62df45fe8bb306ae342cba4891486c711841b1884b0d1a1a0c347886d196e348467e8bff06ba100c22987f31a2a1e241ab8d0d0d3a204c5da82c7149609a4499967d07de2454314884d1281204e21096a12a063a7a3f9c84b08a6348441187ef176a1084bc947ef8f0a1a7c271886d0ed60b1c6f5887f292a289c31489328fdb108419f82cd0eee0c141308afc88c3212c347846108a50d8e34783e10fee1ff41b18ba9078a2ff21b1c7f90ffa1a3c3f6836324fa2fd21b1c86f0ff20f841b1981f17151fb63fe823b07c22f9c66883c5161d1fae2bb836723811f9e0e888ff03011f8620c94ba8fb711343d041c3887e070c52886a72791189e2218627295d1f6641c880f0ade0ca22fac4450be91f5e4f38a2113d625244f187fd0eae214c46747d191c22b4a3e5c1892bb51f0e3eb87e90b791ee615996b48cdb05e433647b38ee60cea3d0c4390f2b125492f922e8ef31a7cbbc4455901a1c243bb84548eaf209c9b3473982f220041ae840311021ce451387372fdd1d3e1ad93388a3720bc28d432386461a9218cc31929051d360759284863b05e43e1400980120c72187c009061d1d1600494408e7b00245b9425d80120972397c00912351cb600487da824f0024093471980122f3a2b9c0090ae51c5e0048b8e8d67002459246ab8012379a354c00928c50bde00482f68d4f002458440978012025a352c00910291a1e00489f88c870024617462d8012356a2f7c0090bdd0d8e00483628be3002434345ad80122dc2050c0090141168e00485a28b53002457345a7801248422abc0092fe1154e0048b2c8137002404d4543801247b2254c0092e2d12560049684864300241904487801216a223cc0092b45044e0048112873300241cc439b80120e6a22cc0090be11036004946087f7002454543af8012519a1cac00928850e4e0049464820f00240834355801245fa19dc00922e10ce60048756865300243f9430b801215bc43a880f1822059c59243079822294c3878a9885c311e425942d38c86454a15dd7350aa10ade05d85fe8517183462b426d822e0f9a132c39f026647847e940bd817a3c5211cc00901d21faa0f8c1f12dc6078c0ef8f2683e3402c82d41ef80124ff20f6c3af03b2077c7df41d783de075c0f881e503f23cba0ebc1ef03ae40640f68f4283df08e413281ef202909960ec81e31e6508e60eb9050845f1364509420185a657ea0eac3612e05070e2068200837b1dcc5b741b3904228520d5c7950fa10666404826c832f538466f419590661de20a6c8071a4904860b0862c81f308bc11640c98e5a1cba05fc8011aad0276218814c807f1f945c04037899a2f1a006c6531525002e40285a680131f6439e800d017e0024005806f006e188c445803f036606744469209197100fe05f800d001601bc01b862311162f5c027804d013a122c35286a71c8a3aac76686d316425534636403781f2002e05f8ce7007e00240d5817300160034311888b025a06cc0d88036807f00240d58173001602fc006809d0e7a1f64311888b025a06cc0d89575111a303c01f84ff1dde354a01fc0bf0e7a00340d5800902e6188c44581b10366303c3ec888d025a55d413282bb2312))) (q (q (ReplayFast.packedGroup 6 0xa062b78a36819320242b2882d06b6032213ccff103a6412a12ac3f90bda4c6205fc0bf037b109416e40bf817e2d245b581bd013a0fd4400915d16da09545a38279168639542844279837a0fd48ae8b6d16d602744008b4b1caa22945b38587068212545b184dd0e6909560de81c3879a0fd20dec27916d62d2c0e181bd2bde0d245b1878f16da02fc2c3828116ca1e0c12a834916c61e3c05f8b4906ee0fdc5a184210ee65a1cb5084950d4a17dca0d428196920f343868b470eea3a741b083d51686595c5a24279838606f41a095ee84ab0f545a241c3a6d62dac0de81c3168a09e45b1828114aa347c03c87f7017e2d2463d8b43080a0952140ca551a3e31ec096865d28de1074be192fb12ad09e60e18b45037a1ab413c865d025a15c417185c1094200ac20e8abf0ee64f0c3f28a1e84f32dac0e18b45037a1e2c05f8b4914aa09e41ff840516860f44b50844d102909e63ff8254838706f40e18b630ede2afa0e1cb4704f21974708857116d606f40e18803017e2d24201837706c21e2c3568813168651f49a18ab1101e01e213ccb6b100602fc5a4840304ab2d8493b95370cca09545ae41c3900602fc5a4840310e210bc50f91e3107e19943d08b5d16861dac0e18b6104ab4cec5a541c3817e2d2443887a116860b1c50f883d16ca1a7c41f8b5d10da19747088b4f0f0a170c4f19129224627c426e8a42837b2dac5b38e8922ba2a9205fd2e114aa06f420b80bf2272070c5b3886504aa068c59d885708e90956970818f14aa062c0de8417017e44e40e18b6710ca533c01692f90fe21f943ee949d03262d9c5b58b3b114a22a45b686271ba64aa491585fe838706f452a84170ee610f40e141bd84aa2d145a192e103262d840bb81bd01262dac401840704f22d9c4328e8926a61994140427984aa2d140498b6b10064b840c98b6102ee02fc6b78279050322845a542798cca0c2c2fe41bd881e2d0c13c8b4704aa2d14970818f0326062c05f8a55037a1ef41408b6306ca0b6c2d64365903200b424e8b8285032dac1ad8633161906f65b381bd154909e6970818f017e2954207803b0e860b6c88b872d2bde5f945524255817e00745b383a304aa0f5498095ee84ab02fc00e8b670746104c1b2812d073a0f44970818f031629541ea83d304f20a0412a85ada43257ba13cc3a305c609e4300802d093a4cac31085ad2bdd06f60498a76817f02741fa87e1037a103c05f8d6f16cd1f861fa8b6d0fc22d9c049886e8fc30fd43f08b6b081e47bc0c98b6102ee02744298b4b0ed23972429c3f516da064c5b0809d100215944348b4b10a627049938b45080e2d0c21e83510ee62d1c73b939916c902fe4378b6d16d60fd404e84432d1235b49a9922527261e5c8d58b450cca2d940c98b4f168e0d6c34f8831017e2d82437c8a516d521965b584431d11214e0bb81932dae2d8216ed1e505b921360859306908b1afc1c88719090e388a40ad4cb1d711d4e081814f26b61d4a405cbcb023d1fce2658cee8fb703f4bc247d7aa121e34a8147c3872e0aba3c4d45f27591dc62a283fc8eb305649d7475782c2136c67742878606323c6f982868ea717841cd408d81a6023448c442b82ba10aa2a7c4fd0a9e265c08f46e9a7ee58c236cc52925991b5e015833c8b671c3c081969d077e0ecc2d985e106511b36321876f27751b1692f849527711a3e1608bbe8ceb0dcc0c592a28cdf197464d462998f219ac5a645f7a322520a2fac76917d222022d3d16104a6466cba743a582020e9409a44618cc62e6c3ac445b82661d5a20cc12d0c351046419890487f310345c643f580f208ec04e43f1820e50fc36243078ade20e44078307081a07bc953430787e20f1c18343f19096374c36a856f07e221cc43887470b8a160cbd48ec50c1226cc6d188e707ea251454c8db52d9a057c936888487eb21d443781a9037e07040da8ded1ace3a047098eef05be558a1f8c747101e48ac3e185b90e1e465425083bb2d9d0ec632b876910020d74201865b1ad50dee206815285bb027411d82d3812601e20dec23b00f2202c41a81bd08325db41fc915716c22d2c39d83f116c506f622d818708324e4a04ec2d319a2027462381bd199e106404992e500f21f744539113199506f604e8c4705ae06f401d8c1e837b21dc1bd8b5705a6334416e8be7013a311c16b8ae1086e10fc20792e1241a0fd40bb8cc10ce20ec42038b9f1736198c45290ed199606f434c43b185a633445ab8cc10ce20b7420888a118e50dee04e950f188d0b4e04e8c4722ba0b5c207921905a6332a16ec09d264e311a04ec3b119960dec2308c1f22ba01e441382dd16ae10c41b0809d2a6e456493b8cbd107a19940998cc90b4e1a1466081790ace176e9b689430755169e3328cbd058e0ec4665886d19461b64639409da2ba01e41d8809d17ce0b8c5cf8c4b163d0b761d88ccb22ba0b7474d807888c30274a7543b18bb65e4c2308cd12a6e118466897e516ae0ec4a5885f5080a169c5cf45f588c23344bf28c1f197a04cc21885db089a3f922edc09d083a2f9a230c461013a0f545f34461911e0ec443b8ed88763333c04e971317cd02761d88b570cea332c04e8a11199d027604e88771db219d466583b116ae091404e8cd1079a307c21983490f1e112cbaf95e5173e59dc66343b1813a18a404e8cd10762) (ReplayFast.packedGroup 6 0x49dc3d083490cd64894247933b061e0ffc7778301025a0f443d6451d8a3a31722afd5371899054eb4e931902a62d4c2de85bb00524c322aed36b0a0e15748ae8645089a49dc1a48abf244a123c3a095eb143219622aec7992f2e51bc8ae960283ab009401080af03a9155e402925d0b31152e04e8d0d15be3232083c1070226071225fd1d7136510b689c842d1c8e0fd222ac83708a9104e54485250e9506ae25f81aa8033006420943f980320fe2261c0190985150e00c866e8a7f00643f5453d8032277a292c0191601148600c8bdc8a3f00645ce44f58032185a25cc01909710f0600c83c084eb006413a4415803210521c7c019071d000e00c8002879300641e441978032065a244c019091113ae00c86a6894300648e3449180322d42231c0191721118600c960e857f006415f445180321f4a223c0191c7d110600c8a0286cf00641b3424180320902212c0190b51108e00c8c7a88230064514434b80325faa19ac01919d90cb600c8a968563006465f424d80322792123c0191935089e00c8c708447006431f41d5803231a20cdc0192779061e00c8c5a81270064628407f80320d2a037c019180101b600c8600809f0064511404d803245e2016c0190059012e00c807e809300645dc401f8f1a13a42a3401b83be3cf200cc01b00320cd4447804b15e22be43348049153a007c5578187017e1a5c0998437087e3fea00fc049153a0064578833500362be4334806f003e118c5838093162e10cc3068a39239e48545614049879a007a00dc01f033601b419a801915e2013c05f867700de007c2318b07044e088c0c98aaf086a183451c912902ee024c00d804d00920754161879b16f501b619a801915e2013c05f867700de089c1118177003e024c2318193155e10d400d806d08221572113c06d09d21562111c33500322bc402780bf0cee01bc00f8463160e024c58b95eb013a158c4008223153a4d241ad83d51509088e00f8093162e200400c8af10ac60cd402780bf0cee01bc2318b070f061a7c4158451078e2abc95a8a84809f112c220401f87ea10940378661135a2fea00cc22700320cd44478877003e0934541401f809e012c00c85fb066a228c6e98877111e2a0404e8af91d86159400f80bf0446091c51c91cf223a46f426e883b15a9091e19a888f00de21dc5418463160e1e0c8a9819b879a2a7200fc019048a112cb574019803218140cd8247066a223c5418a7b013a1284332801f15f22b0c24f91ad0d862c0a00cc019048e09143328335111e2a0c05f8a7b07aa0ac457c8ec3013a0f3454280c91539089e1238b1683370cd444782471501006e58b8b0714d6108c3064019866a223c123801914f62a0a00cc06f092201b42ac852517f6089c00c868d003619fc0cd87b3081e091c19a888f1c52312429083d51505089e1138335111e128405f844708c20cb454144618092012c1238460888f128411380bf14f6111a250c06f00da19fc2ac4447812601240258460844f01240258227085e111c34682470d060cd42508a7b1d862a744168af915aa0cd48a284bd8aca0272250c247084b0cd44478a82848f01bc123842522262fea231c06d009e00f423187930ab9124603685590f1a2fea231c04f009a4d2a208c2cd06861e3c70f440d8caa4dea1cec69f0f92259a19acb1d00de01b4206855e8463100c39240718eca0e72037c06f08c606f4540406f88c6013c02484110942124456a87970d0a1a2c038823100de07440368de509ea0cd40258aaf15e22be454e8179026611347e0441188c60cd43c8804f009201c4226915d22b210442c7871f0faa2784585859b097a13ac597451d865a0fd2286c245017d13ae3698f650a26439225ed0d90f46437a118c44304610cd62178335046308c42c7854289232b5405f86910ed90cd6217879110e2013c02480710462163c3cc8b4124ea124419c87d5107e20d433282c3059a1c7c4f084bd166a2cbc55c8adb15e62ce419a86f510da12b487c8f6b0a1a262a25ec42f168220d4118804f0092124425e84eb156a22a455b44eb885e08c43cc88710b1e0ce41668b41106a207c9b5879100f214742758405115229c228ec8a9165513ae3fb842f11522a8c538843106c229643f7844115f512f656b88a915b11046027804d0092104218ec6550639128629f8ad488f3195c04e4441848a062425e41878092012c1228441030e089a208cf4d2112144c845440dafca1e2c3c8804900e20d24226929c875f049c2b643938aee21cc41c8db88637072c96c81ce83574e0c8ec82b510861e4cba381ab295205a403f831b035652a40b493830726188c42187932e8e476415a807f23ce1554556872128d23b3c40c84e709d60954194840d09410e4e42187932e8e4e0c8ec82b5035652a40b4807f23ce1c3442d84110c2611e455684a528d23b3c2bc84eb075e09541c984a1882600b41b8862e88f314f4b4f87510aad06ae9c1856f03564ffa18dc0c50a7d06ae2bd91d910861e4cba381ab0a7a0a6460041ab8af61fa49c191d910861e4cba393090f5e1ec418d8a7d0356300218dc31b08f1127608b89fc88270b8c6538328882312fc96b43f98006067471943f78cba1a243e543a38f02137c2a5851e860f0c1c608439d8aca1384965436582f2159c1b08431082221f428e42dd8f36361216dc0970199)) (q (ReplayFast.packedGroup 6 0x1a8434e83bd076a0acc73181b5033a06c473c8ddf1aa207a40808085115e22d446688f712025584ae980a5027a060416f8e650caa171432887c30b62120c5ad8b5907f657fc58c417f828e370c1cf817f1c760acc120417f82ae367c02b805300c61a8c350869f051e248449188dd02fe35ec10282679bbe04044588263810a09460d88d5082ff055c6cf817f043b02240d9c19d1bbd06561378e1a82ff0744af44147873e017403186a30d3e051c0e882030412377c6bd8089077638ec14788e1016d051e1cf805700a6018c35186a10d3e051c6bd819501f6042c6ef8089116224840bf4195873e019403186a30d421a7ca5c94590b8a39ac259897d124e05fe147817c828f019403186a10d3e039c0a394b928b2171473584b312fa249c0bd817d877638ea0a3c06500c6055435186a10d3e00a40108147019a142c1dd83bf1c760a34494897f096239ac347821c82f71a8c34f828c829b039c5f240a38e1a294a043c577295a17fc34185ee80ef2a9c96140718b265022028c6530e71002e6688c0d00ee002c2168d20801701dc005807117fe159432880872dae05dc95187e50fba201c24980510146335c2cc40a3882e0b44216865109261d94270856505be1bb4403869d10d6268c4cf8add130a5b644de9391271a140439d87732dae0984133809f010a03740bb830301464a8c8a088d106b21f941b5897912ca0c4437381b3029a1bbc4188c38829b1d9427086510926140426c8d3730821c0a005c00b18bd021e24988070d5a270c4e088bd15ba268451893910b3a0dfc2fa4071801601dc0288bff18821594403869d10d601c44e0843d18360d6c54a9331193e32640a68c9d0ee60d4473b407180e20b4443a86ed100e1a7421e8ab318362d341ad974518de021c64c86ef193a0d44a398716810f021cb5489a9169a15944358793270631f431481950c0e04cc64f85dd094e5d3a043c831106632649c18c7c80e3194c0bf400b80ee01445ff88070c4a002c3578071144e021c63b842d194232042018880810f01c4513899f1302014400586b117fe099c357803306ba01dc16f88070d5a13841428cd10aca19449c68ae90a3a166428080dd06fe136c0bd88c11b4655840518087281d05ee2168b3c80e333445ff805100ee002c64684e1137a1ac413186af00660d7416f88070d5a1a7443585650ca227ccb6b896502f605f412882910baa173446480710b32268c4d08985145a4e3414280dd2ac22cf4bb0429184a22ffc0288077001632344de96d702fa05ec1ae88070d3a21ac2b2896513e6194427086b104c61abc01982df0d5a0a44038859909b2268c4d08985145a4e3414280dd2ac22cf446889631166232428786cf09690a465ff805106ba002c35786b1191a26f44f988070d3a21ac2b2896504a25e1c32884e10d5a213c1488501130a28bc162429180a2136c5ff800b04ce00cc40386ad052214744d08a2d058b0a1469042918c1e26c44e5867d0a9a0b12128c42d00ed002e5ff835d00ee201c312800b0e52094463b842d19423204201967911010946128800b0e6e1ca45ff835d00ee0b7c02888070522334215dc8b52acd0a4634e886b0aca124c3288adf27222b8cc1989650aae27742e6884f130e2694280851d01ba12fc4a5400b897a2ffc1ae88070d3a21ac128800b12c9094603b8bff13aa09449c88cd0850b195420185f484a331dc08d817f885a328208dc35d0806493a005cbff00ee201c312800b18ee10b465084030ec632044408a2d127a2bf2005c9bd00a21a7443584e10eca22fc66884930ca24e4457198332f0e002c4ee84db0b9a261c28080dd0f3e145415d407780a22ffc403869d10d605fc6688565050a2b2c5648b9718821d9c134835d08020b1c03b835f21ba0bc417982ad061e0b94052811b11a20e1c54d8923127e24ec0bd8add228e259435b947d091a22cc12883a705210d7e200835d04d2201c644430f858e10041ae82690ece201c46288d1061e322417942918da20a42187c2e5014901de2b286fd09b6135437986fb193e155c64c8c9d0ca601dc65042e588020214272848e850b33445ff8bb5050a3354169417f97fe1ab43128c8d05ca103c1878663176a09a41428cdb080e05fa142c0391a4105fe836828528ae05dc2a5414d885a3a8a028c0511919046633590d680a305fc5ff88070d3a21ac2708cd10aca2824249865115ca29cc8af87f513aa27744de89a52dae2ba4042811900a219ac2e585cd08fa25941ae835f16365f02028cbff02fe334411d886b0aca2b9453986510fea201c270805101ba135c8af89d5137a5b5c4ee89a515d214740a6860f1372280445542c5963658ea0a6c4930eb600e445490bb2ac2053446885cd0f5505fe6688c8d0aca2ffc403869d10d6138424986510eca2b94539915f0fea01444ea89dd09ae26f44d296d715d21474042811916360b144db8901095619ac2e68d1d02fd0b1606e802f1332234c2a880a30a2a143c45f847d058a22d228ec5650ca2124c574815f0b31123e2b282c706ba2a6c1f7895112a62b7445e91270b2e18da1bdc37b26321c3ca1440c98ce203221ffc671017d0c068ae8300861f194404e43018a3a21dc180855d07e90c0662780790602317462186550abe199cbbf8c56860301e462e8c4f0fee227c2af936b10e2191405f83f5089a) (ReplayFast.packedGroup 6 0x5a400386a10d3e561c04880fb1bbe053cad482150b8a39f46bd8519096d01f60228e7302d2001c69e94d90bd624c4087810d282501160af8045029601f40b38150811f1a8434f84cd011d0546003870f0096468407881c4829700c40178d9f1aa2058c078804a80fb01f474184db029a392c15681d1008a057c6fd80df02c239ac23f814b0282012c0758d7b00821d5a0a5c0532c4a35ec0208cee80fb057c6fd814d1c96001c69e807d029638ec0a88e6b02ba05841548e1b02ce094c5688d770d0e1aa20aecd3d0d3e00c40198b0502ba367c70d86df0056211419e4161808e074406f800700a61a8434f91ff117224344ba84b30b8a0c345d88d9e82bb00ccadb8e1a82a311fc36d944702a1052e152814a80fb07440a68e4b02be37ec06f800700a634f403384cd1cd611fc36d944702a201f471d4151ac0a1b8412c8485067101160a68e4b02be37ec02282a102ba052e0e880df00a601f6351869f051a249411e4045854201f403d815f1bf6053472580070d461a848d0814b02a21c3c6ef802101f617146cf803109422fac7418e3b09b601140b08d9b1af605f604488ae82bf0534725800700a61a8c35081651966017407a82a11bbe057c9d293070e1e171401080fb1b3e00c42508beb1d0638ec26d804502c235ec06a80891cd105863518a63158239aa0afc00700ba377c150814d1c960446351869f041608247318d7b01aa044446e8923051a05761598e3a82b3014c25540f781ee10520aac6a30d42053c0a880fb03a222bc5d0414d857a0d1c4cd413d83a246642c18a04800f014c1dd8e3b02ce0edc731813d1cca001c15082a51c96066c07980e901de37ec6bd8d5103c23632003c14d1b3e00c40b383bb1c7601140038e73073e014c35186a10d3e0a3c494891f124e25fc0aa82b902b2392c0ae8e6f09ae51244618d51019e038406b8bbf1bf635ec73582092792142c258415d81ee266a0acc15505720e7c351869f077638ec147891f120e05346cf8031076e398c02280071ce6014c92d8e6f1966266c6fd80f101d635446bd81e1177505561cf86a30d3e0eec71d828f1242245c0b380071ce61a7470d8b2705be055426b84db1cde3a0c11182c11c9612bc1758d5082ab0e7c351869f077638ec147869d029a24a44fa89271b3e00c409e8e6502ce01140038e7300a6230c06784a11d062144380414d827a39941df83b3077638ec1cf8d3d0d461a7c34e8103090e4664a1f83771c360a8c9f1413d877638ec0038e73073e1a8c350869f0d3a134c0aa8d9f020604f41518e1b287e160c0a6849882ab001c73984d3077638ec1cf86a30d3e018c0a6c971124e0a4a0a4c4d300c504f61cf86a30d3e0eec71d828f124225ac48f8045000e39cc02986a10d3a00d426988b90932164473c81b5037e37ec06c8d5080c71a8434e85950931001e0be8063000e34f415182a7027a386c74188470bc217ac1d985530be104f615395ff1d05018e031800702d21872031c13d073e1a8c34f83bb1c760a3c494897f00c61a842e285e7029217ac73e8e6b2be612dc737850b0a3235ec9e4874d038904f61cf86a30d3e0eec71d828f125225fc350813d0b8a179c2f58e7d1cd657cc25b8e6f0a1614640a3d6691af504f61cf86a30d3e0eec71d828f1242011400380631b3e00c40b486a10426377c07f88b1011202146bd8d510c3e0f3c48e40b78bd639ac0238053014a133cb1040079a7a04f40a38dfb0b06018c6cf8169073e1a8c34f869d1cca0eec0038e3b029a0a3c49088e712d658dc35e80fb28b239aa003c1d1028e37ec2c180631b3e05a41cf86a30d421a7c34e83bb1c76053414789211246239c4b588dd012258dc24c8ddf000e018410a80b71af5053602986a10d3a0a8403382a50932392c4b5849112124b7c73741478b0634f40a68973028d05362c180631b3e34f4477814d1bbe084c2f081551cca16bc0f741558216080ca2c8e6b04261714350869f00ca13242e9414d80a64fd20a3c0651cca04f62d785a103dd0296350869f0b8a17ac73584cf0965028615282a71c960afc741406582d21a8434e849916661af426a8e6f1cd63a0c07a93d10bd6110497d40639a7a16cc1d983bf029202841e3841880a734f4351869f00c6014c6fd815d02c205646cf8e731b8601941cf83b307760efc0508e3b27c204f2032c0531bf605646e1815d1b3e040c0b08e7300ca055469e86a10d3e1a74186875329b217142c185b11cd6581c7324053814a014c02e8dc302ae06746cf405d8406213202bc5190f11014e6ef805d1b3e055c6e1815f1ce602940aa8d3d00a60b8c12a82430985014e6ef805d1b3e057c73980ff00ae014c03186a30d42051c4f6891f115e02246bd814d02f638ea0a3c0a52c123a0c03280630d3e1a7438086ff1096051c701405d814a017402b80531a7a1a8c35081b5036239e46a8808502fe370c0ad81011ce622bc46695d314ba39920bfc2450e1d051e15e972c827b1a8c34e8146814b017403186a30d3e0e7c0528e7302be056c6cf8dc3033a040c1d983bb077e377c71d828f1242368c09e414786ee0e5c0ca413d9a7a06d40d88e791aa20214ae98e65090e4ba41cd40a5873e015c02980630d461a8434f81471b86055c6cf80a51c760a3c490819d04cd02960bf81471b86055c6cf839f00ba015c0298d3d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1046fd80451bbe01046fd896b1212014c0d28d5101b208fa022c8f1000a370c02180530d461a841fe81d30202364c2e285d1026a22bc73e8e6b073e02240428d7b1aa214e49e482251cc60e9471d831322d2392c74180df055a01a2020c969006a01040228e730b2a003c6cf404580ae25b4468897312d200d40028dc30086014c35186a1008a39bc02e80cf01e6039c07680691c9635ec6a880a10552029c0418e3b1c360b7c45787c301fa367a02ec0451cde05cc02b80410b0625a44ba8035000a370c350869f00ba39acb1f826b096239f42e2850b000e393c34d405d92e600146e1804300a62efc150806901c60934725404582e625c402b80410b06273c34f869d01ea012c31182a110961c04022405789a2135473780458a4a3a0a020c97311de00146e180412812367a020c969006a003e0028dc300861a8c35081b1033a35446ef8085020222ba003c0051b86010c35186a1040e08446ef8d7b020205f2002c0530d421a7400380051cca003c6cf8103061a17140208e6b29b239cc269804529aa1262022c00f1b3e040c00380411cd653647398045000a39942c88047836a39e2020c045000e003c6cf870f041235ec18685c503a2018c73e805d1bbe001473286a10992015c0688250801f001c022805d1bbe001473280350d461a8407f8047041235ec0208089115e25a40a48e7300ca160c49780051cca1a8401a8007008a01746ef80ff008e08246bd80410d4602244578969029239cc007897f0d3e17142f5826b1cd5011e003804500ba377c07f80051cca014c34f93a50b8a011c4bb826b1cd617ac7398595285a0522023c007008a01746ef80ff000a399401a86a30d4225ac0a48e730bd601947358597008e39e4458808503723542031c04502ca001473280070d3e08342f9870f274a29bc7358d9f0b8a39cc26682e12b3e018a022c045000e02446ef82191cfa02346cf830d016e171403e8e6a811b01140488ddf043239f410a8d7b000a39940468e7309a637ec029806312d6242448c4091800a39940468e7309a637ec0528d9f0b2a018ca128090814b0014732808d1ce6134c00380530d3e0c342e280a5016f37ec05b80df01c2392c07b8e6e816f001c18685c5000a39940468e7309a601146fd8d3d027a0b8c1c68458814b12ac73589b112ea0b82046c0451bf600147328035000e014c0b480a51a76377c0468e7d044235ec02080d301120552046c169000e029469d8ddf1bf60c346cf814f01f601140e880051cca014c05b8e6b1176142c04680cb1af502de029869d1016160c30e40a5808a07446fd80051cca1a7c2e285e70bd639f473584c905c2258c46e89cd00fa377c0528d7b043e398c05b88950cf902de735850b0a1e59a473740a581a6292203ec0051cca132434f82e112c601146fd8215042e35ec73185192cb101166fd8007008a39ccac98a6f1bbe39f40ec80be808b001c3878d9f000a399402984d30b2a018c4b58973136623bc30580910b8a47846ef4005800e001438780451cde0534725869f0d3a01f40b293a5260e043405289d3016e3a0c15684d90f4e1bfa05bcd3d016d0296002800700fa4c1c08693a502ca1c3c69e80a51d0602de2bd8127075e0da41cc88432c1502964db8005000e01f49d285c50e1e367c018814d1c96011473780e300a60ab405b8e7310a2252a03ec14d1c96014c6fd8333000a011473780070d4225ec03e931914de17142f58e7d2be639aa03ec97b000e00140228e6f0d421a7c73984d700fa39ac25985c5296101f60228e6f1ce6135c4cc807d000e0014387814d1c9602942e292cd0a16285a052ce731b3e377c07f8bd5136901f600392a9000b053472580451cde038c003805303a2001402e8215043237ec6bd8e7d2e723642002c1d1029a392c0228e6f01c6014c6ef80051cfa08341108dfb176e35ea002c0451cde001473984d703a2053472580e3000e014c69e807d1cd611fc05282091af6145c6c888dd11c6490c4ce96ab2bf6154440c85830f4e182c74185c5098a1b7439740a59bbe01f473580451cde0014739866509ae07440a68e4b01c6001c0298dfb014a087c6bd842b0a2e02246cf80b9061a23742e288f8814b39bc26b81d11c96038c029823d1216490c25585c52f1a4b3203ec0451cde001473984d700a61a847f985cb12ea26c42554005800e34f40b4807d1bbe0014052407d83a2011473780070d4256a40858e05042a39f4a6c85c51af639acaf9945d12dd0016018807d1bf605a40e8814d1c96011473780e300a603fc0888005011202146bd8d51123a0a8467795870996052e2c1810e822303fc03e8dfb006207440a68e4b008a39bc07180530d461a849619587120e160c4578047021f57ec735407d83a2011473780070d461a8434f805d041608341048ddf1cc639f46bd8257008202247358d9129b2236c07d8103116200c46cf4045829a392c0038d3d008a39cc03e8dfb196601741508ddf0222043a03ec0451ce6001c69e807d021f2e3412a80290b5e127a03ec0451ce605a40038d3d00fa02966cf85b10ea501f60e8807d1cd6053472580df008a39cc0b4800700a608dc4838975123e043c2c195b91cfa02940a78029093d02960b486a10d3e171405284b3096e3a0c033851902f635ec71d82b51559043e02981d1046e2424473890712ea) (q (ReplayFast.packedGroup 6 0x39f42eb8e6b2d5602cc385827a800f06e423080072866457473f405d800a370c02180530d46040401886a1057602246bd811f11ca25d4040869f17ee56240e88e7d2fce588c02bc50b096e39aa023c0111cca06e473c80352d8a129497494e90c962e6a01ac063001e39cc0088e65006a16ac73c8583000a370c0ce8d9f01fa05cc737804300a61a8c34f80dd0dd2047c6bd88e501ce247c02582a1051a4fac71d84d905f23a0a01ac00f1ce600d42e2892e806b00146e180111cca06746cf8e6f006a043c350869f08e100d60d18e79006a004473280051b8639f40fa8d7b19761e6cb1c4035801e39cc73786a10d3e24bc0cf85e31aa239ac06e84fd0996083c2598d7b12ea32ec4c995e2801f00146e180351bf6003c07e81010366367a007c0351bf6015c0508e6f09ae00146e180430d461a84023805d1bbe003c6bd8159136222bc0418062801f39bc01a8dfb00ae011c02e8ddf001e367c029819f1976354428580a7034639e2053c0dd09ae164c2a7405d800a370c0f4846b1cc5003e05080111cca00146e18053033a377c0f38d7b001e26c402e894a814300c401782511b3d011e02b80351bf639bc0028dc3008e35ec0f38ddf034639e4029819d1b3e164c3748063833e354202bc0351bf639bc02b8d9f000a370c03181010365018e73780351bf6015c6cf80631af6011c050819d04c6377a023c0051b86173c0238e7c814300146e180430d461a8452388f3014222c2031ce6f006a37ec02b8d9f00c6022c050c02f04a1022e06b80111cca00146e1804300a61a8c35088b100d223cc2858513026e39ac2e292cc80c7015c10e8d9e80af004473280051b86010c01880fd00c639f402b85c50ba2011c7358d7b259a035c2858069010602246a8819f1bbd01a635186a1102d015e0028dc309ae015a031c0051b8603f426b80111cca1a8434f85cf141a022c0a5405d90a2511474140359cde135c0028dc301c200d46cf805d1cfa173c0ef806880bb00c40088e65000a370c02e8d5100c601a42e88e6b17aa0014aef8dc280d300146e180579416015c47d4063800a370c0e881db00c635ec4bf93c9008214e4735405d800a370c018805d00d2076c6bd804700ad01a60028dc301fa00c402180530d461a8411b890711e222bc5058083008e35ea02ec0531222018c11b405780a60bf201ace6f09ae00146e1803503a6076c0ee8ddf1af6398c0d483151cf2392c0d28d51005e13f45478062808f004473280051b8617142e895851cd500d601a8e6e80831a8434f85d1096500d607084d7006a010404e823b00f204840088e65000a370c69e85c50ba239ac23f94d722364f6cae396bf0d820fc2020c0bf046618140088e65000a370c2c185b5140a17142e880031cd61a44966403581c2135c0028dc31cfa173c09040118d421a7402080111ce6134c0a484971b3e02840088e730d3a1a8402084d30932164473c81491b3e00146e1869f0352377c08081b51bf6019402380351cd5011e9fd854500b900d60238041002239cc0a48d9f0d421a7426984990b2239e40da8dfb00ca00146e181a91bbe040401a80430d46360ca818d7b1aa2022445888db15a5011e02080111ce605246cf86a10d3a134c24c85911cf206d46fd8065000a370c0d48ddf02021a7c28580371cd6360c2948d7b1cfa173c9df401180821a8434e80471b3e01a473780a71bf605cc07a80570932160c2cb93d10c46187473c94bb0346004202bc057014f01a473780a700cb00140328dc2814f011c6cf80691cde00d40028dc30086014c34e81750a7a30f4725884b10c2037c74187a509aa1c12046c0051b8603842e28d8880d31a8434e804109a2125c27d8d51008e367c59985971cf201a40dc8dfa80d305d4350869d00822ccc2c1806927fe3a0a034c0e102ea1a8434e804109a2125c27d8d51008e367c59985971cf200d40028dc30086014c34f86ed00d2212cb1982a1054e0ab41558e3b1c96386c07782fb177e169a034c0e102ea00146e1804300a606b46ef81d300d2239c49a83771762241c48588f1118a1d64150839f07bd01a60e989091761011e02080350d421a740468e8309aa125c0238dfb014200146e1804300a61a7c34e853d1c960ab406f806913ea02963d286fe808f1a743508041011a3a0c26a84970362354427f8046812306a46ef408d812239bc350869d0082023424b816f10c21144aaf80f11cf213fc6a840918d3a1a84020808d0122125a050ce6f012313ec27c8d51037e39e2046c06709a213247378e6b008a015e02b8dfa808b00146e1804500cb074c0ed81df1bbe35ec35d8e7c808b01144fb8d7a808b111c351869f01e235440228e3b0fa20a32022c0f11aa200146e180530dc201142aa9422808b1b8446a84c700561714b02839f1d2a04ea020c035000a370c4b4896b11b224240208dfb008a018426884d5099239bc7418e6b00ca367c22380eb01e235ec6a881db15a501960028dc300861a8c35080fd176222bc0e881db0102298c6bd4045808237ec0228e7300ca00d44b980411bf6018c4b58909000a24e46e1407d8d421a7c28984b080cb037c0708e4b0a7a39ba031c0051b86010c02981db03ba35ec73183151c96037c03482a5063e38ea022c0411bf625cc47780051b8601146cf80fd0b2a58da02ec5d104d5011601a896912e6) (ReplayFast.packedGroup 6 0x12dc01a84b100ca04cc74180671bf60a3c0b980f505f238ea019c6a10d4600146e1802f1b3e03f40008043001e354404188b111b62b4c00380652b9e37ea018c00f1aa200146e1802f1b3e03f400080070022399402186a30d4211fcae48e7d004a13042e280311af6020c0fa924480630044732847f001e354400395c91cfa59a4012c0051b8600bc6cf80fd0002001c021850b0a5a35ec068808303ea01a2007c0051b8600bc6cf80fd0022399400380531a7a03c4012858300661714a8195090fae142c3668773023e00c44728e8312ea00d473596ab001e601201ac6a10d3e133c2584033804a160c00380f1002239940028dc3005e367c07e80531a7a1a8434f95032a121f5c28586cd023e2fdc01888e500ca25d46fd84b702e60804735402580223994003802f1b3e00146e1849f094a0094594803312fe23ec01a8a0b00ca37ec0b98461134e188a01ac0070022399424f80250062129459487772d8a34f42e287d70c360bdc6e340338022399400395fb1cd600c474184cf0d421a7caa984b08063001c078817508a100be0088e65000e00bc0b785b100623544078849f094a012c01495b12d7a111c95d403180620044732802f0b6200cc74184cf021d00ce0188061000e00146e1844701ea37ec0328033120e24e2019c007088e03ac6bd80f51bf6019446c8ad2806300c401780010022399400380051b86010c02986a10d3e00cc4ba80351c96036c46189cf00823a0c22380f51bf60114735807709650106018869f0d3a029201ac02f0a7a001a019c031005e00040088e65000a370c02180530d3e1a744f688b901b2036c6fd8e4b057e26bc741884b0e0100c60088e65005e16c40b780070542124472582ad05523a0c70d86bf14cd00be0088e65000a370c7398009005e35440188e792b0639ac2668041036a25fc6fd88fb07fa0242017c02f0012004473280051b8657ec0d881a51cd637ec6ef84cd0ee20102018c64f005e001c04f80311c360ae40b6943f020a57f40e54031800e00c415480f71c9500c6004805300623a0c26d8033136e587a019c001000a370c021805323fe372c06784151c9500c601780090002004473280051b86010c0298447019e023c087402f8012001c0088e65000a370c02986a30d3a160c0188d51006637ec03280d9005e281465682371cd6019c26d839f1212242c23f8e83122e490cadb86091c36212c13783770bf100ce0188d51036600240008007000a370c02186a30d42040404288b111e6291c0f581e71cfa59ac6bd40318b0600240028dc3034a377c01881b11bf500262e28008806336240308e86805f13348a48040801f03c423f92cd2ce214ac29182f70c85002600380111cca001401a8dc28003001c0088e65000a370c0188033005e016402d80551b3e386c6a881b11bf601940048e73001e160c00085c5006b173c2e88e7d0db239aa007c0111cca001c0188d9f0066386c0178d5101e22cdc026400981e205bc2d88b370095001e0088e65000a370c0298d3d0d3e1a74737800f1ce6001c6fd80e1001200c4019802f00b22c146cf8e1b1aa205bc2d881a51bbe074c01a8d8925861714485861f12f2212c37c8e8310b621143164035906e210c30f40099cde001c6fd80e1002239940028dc300a61a8402380631cfa00246cf80fd2b0e08dc2c1890712ea0ee408740099cde001c6fd80631cfa00246a88035002239940078e73000a370c0d48e79138e01de2e28d9680c7018c01a821b017e011e03180071bf6003c7398e6f002239940028dc30f8e1cac3df87cd03ba077c73183151c96011c73c85ab0f520fd404e807710961664487899f140228d444b88ac80ef001c6fd80531ac1011e0318035000e37ec0028dc303ba398c18a8e4b001e39cc0088e6503be39f42ef80091aa239bc02984fd008e367c2d881052d7a3584171800f1ce6004473285b102de39bc0038dfb01c234f4484890d1b462664055822f1c363a0c1c8871906aa2152023c0071bf6354473784fd01c2004473280051b86014c96f8909121a368c4738999129a02ac08e822f05be386c1bb859f1d05002601a80631cde001c6fd80e1002239940028dc3008634f40d280e51b3e011c0e881dd03be4f247318e7d063e0c54004958d1c76392c71587771cd60a9425284cb0b061f6a023ce6f000e37ec01a80111cca018c0d28d9f000a370c07e80e12b0e160c023810e80c700d46bd80631b3e00146e180fd000e37ec6bd81db1cde03840088e6500a64b0cac389070b0625d408784cb00f9018e0038dfb000a370c0ed8e6f00a606940d48d511cf201dcb184035800e37ec0028dc31bbe39bc070800f1ce6004473280350c9e36242e28d970391011e73780071bf6014c070800f1ce600146e180430fe60a844744035800e37ec73780111cca003c7398e790b5602343754007802239940078e731cde00146e1804300a61a8c3508173006a377c08080071aa200bc06e8085116222bc47280631af6039c02582a1008e23046cf84cb02964fd2031c0051b8604040f3808a808f1a8435180051b8600d46ef8101000e35440178043010a22c473780dd00a601ec15088c1088e13647414007800e06c46cf4007802239940078e7308c203b40028dc3006a377c080804300a61a8c3508031008e160c08f82bb11ca020402e85c5000e))) (q (q (ReplayFast.packedGroup 6 0x64c299841083d704745f68407174507a6377814281b720bc06d41e780f260040ad4141911e00d4c00814083bb1aac11c41d5a2ba01e20b9cc5f02830f8c08f4127823e0484219813881eb050411540bd869202f2031c06300f102a67e28ee901523fc2025c04b01ea05cc5f5853d08d6012497d8127017a104c8e54127acc638d4736404b824e05cc23987bb03aa02f41ed824b009507560ea846b168220d497d41db8266076667588a50239075609384730f7654dc0ea83cd0179075612581d52a6e049c23987bb03ae0f6c05e41d789ea380a0ead537024e11cc0ea41278582092c09341d58f7605920e0c75521d5049632e8a610c8e069c1fc408f833a023a012c80f0b720ca401281c1037e049412e41d3858e061a0e4c75d1a862a1a0dec56709c21de20dac16d00f106ce32e8574835745341fa41a982260c6a0d2c3532491065e0c9811281db158c415867701d9017634e805c832b27fc96692d6830f10cc44891a6830b10143f74087882e4bdc6e6808683030ca4a6d92cf0d9105fe1a4844b019617243868c4482fb112c1734123807a20dc4078613024613040968d7c82f71c541398dc682eb092412584c282df323423c8120803707d400d40898f1e1dbc044412782ea012a052c159196100be0528325005e049a0b6cbff114604da0b4c6890d06000a0b3c1ed04f2409a0b2c1bd1b0100260de8008806b06f401a4163837a3bc2019c1bd006505860de8ba882bf06f4bf1415d837a2aaa0adc1bd1fed05660de86f680c706f40314157837a378a0aac1bd17c105460de95c0829f06f45cd414d837a51aa0a5c1bd1f5905260de8a9e828f06f46814143837a342a09ec1bd1a3104ee0de8cfa827306f46184137837a2ff209ac1bd1a2504860de8d20823f06f462e411d837a33a208cc1bd191504560de8cb4822706f43314111837a2eca087c10f1fda055c7d0410f82b6244a086c2b31c0501c66ff94fb00e210e2085c1bd1a42041e0de867719d1041608281071df60ba477b410785de0bb48314105a0d2423c1758f04820706f4777410184d2201c6a640ff8016301207ec1830252050a069c3011875026e3aa874909de13b4b5683350c8215fc194405d8ac62014033405ba2ba1e2cb50805b01360f440488b310162281c13e805d107a1c7202ec2e310e247d402e8695020e118c2be8398813709241e880d280bb1dcc02e92f305c61e2c4388e352932061c2ac9503013603d417a81c481f70624af5403f807e1b9207bc40106ba59ca079c26913a224f446340cd90d6033206ec84b01b9039e3c380e6809f4e5457f829919a5008601380210226013a078c0dd00f103be06e82d316d103b640492b481cf0b1c271886928fa1f3c90d8a390f81039621a81790a09038e222975e81b30b1c06c40e19ab24dba06ec3f5003a037206fc4ad098e3fd206ec1bd16d222a493b9537089a199467492251a26037465a84ad2a5e27a49108a57191503760de8b6926d631d44549537184a33a493b80dd18ba21b45fe87fd113e1a1459d80cd19f503760de90e916d1036e27185670739036634e8761083e232c3d289d11a71035e335883310ce0d9443d80cc805300a409484a280ff01fcb7440d381ea012a068c8390a7d033e0c296fa819b0d842188567305e04642b39184817b06f422940b982ea2184310408f834e023a05bd489240a1ed2059c6ed122902ae218845a814f2ed403c8b7f03f62e22052c7470ff5028632091c0812f29b4326409581aa04e2048c3d30985023e0d48002811b531c16b96b481171b5cadb408985b2025c190832a810f533c141407b80f61ee2042c2cd06121cfc14340839e2a376c78981df0179010611680408103137c28d407d8d3a200c1ae886d0ac6259408d40778ed2138418e407181e21142034c873010d019e436843a80cb20e43014063911e2df2030c7fd0701017621381d480b71e2c1a64059835652aa02bc86b06f9015604a832480a721cc0cb404780de21e2022c8750d65010e30c804a8083075c05f40378c1a341201acde3185900ce61883d9186500c660a840516fd00be08694dc804b1f7433d4011977e2072007c833075900265da88a51765001e3ce8114800b05d41c786208003001c0178d9f001e39cc004801100ca37ec0128e790b2600046a8819f00ba377a000c00f1ce600bc6cf80251cf2164c003801100ca37ec07a8031001200146e180fd0002010c02986a30d421a7c03882bb11ca020404189751af6298c02b80cc804b001c00880651bf603d42ac850b001e39cc00480051b8600bc6cf80fd0002010c35186a10d3e06e46a880251cd612dc4bb88b1010a068c6ef4025800e14a40128e7c80630744008c6a10d4600146e1802f1b3e03f40008043001e39cc0048a4711e622c404080111cca001c69e869f0062142c01b8e6b08fe14a429685231cfa35ec01280891aa2377c59495092bf606b49878717059e01b2018c6a10d4600146e1802f1b3e03f400080431162001ca818d510106051a007c0070062003c0a34031800e003c6bd80eb006239ac0028dc3005e367c35186a10d3e142c2978e7d0bae12dc4be897f124e23ec50589ab03ee37ec7318173063e012cbad8e3a801f00c4735800f1aa200146e1802f1b3e03f4000800700861a8c350869f01a2020c45b88b1124e25dc019850b00d2) (ReplayFast.packedGroup 6 0xfcc1ca401f842e06ec88a81d10426007c2a395a70bfa000c67981ad011637cc06185bf103202da019c2c5222a11ac0e5804908ca11a415e81d1042614b429395a7159a000c03c82cf1a5a399c0b3816d006617f402682a701530584201815a809b059c9dc976f03d6013409982a101510b3e03c864f085e06b421f825112ba029c1d081610ffa02b40ad42c5839601241fa42bf83763b5c15f81ad032f065c15d8102857f1484318912f029d0af60e583c885774dd4181981116e90ae615b847484cb05fc1328db283f3085c19141e5803607940fc8f1e81370adc222809a855304845ff8bb508be3432147c3d501e109b62b8946f2cda57ac0d985e506cd06062bb98352959026e1668873045a0854136826b041e0a3c0c093c9158a026c56882a883871da489f416986b6070a017c169005d05ce3ce8172856f0d240174089811200ba15ad5f7005d048e091802e834b069401740cf819e00ba06fc0df005d016e02d802e855b3ab4017407180e200ba05bc0b7005d0aae209802e812f025c01740a3814600ba00fc01f005d058e3ce81628553601c01742a78f6600ba151c6c5005d0a661a0802e85271e840174291a39600ba147c795005d0a3621c802e850f1d1401740c9819200ba142cb55005d0a0e39e802e84fb16dc017427b8b9200ba13ac275005d09e61a6802e84e71e7472142719aba00ba137c477005d09b6916802e84d715cc01742679d3e00ba0afc79d02bd099674e802e84c71e74a184259af2600ba12bc357005d0956a39802e807b00f4017425392c200ba128cdff005d093650f802e848f60ec0174243ad0e00ba120cabf005d08fe8e8802e847b0db4017423baafe00ba11cd7e5005d08de3ce984c84675f6c0174231a6b200ba117d715005d08b624a802e844b1e74a344223966200ba035c06b005d087e2c3802e843b2634017421b8e0e00ba10cc70d005d085e3d7802e842b1e3c01742138f1a00ba108c78b005d083e3b9802e83ef1dbc01741ed868600ba0e5c555005d06063db802e82ff1eec0174045869201120bec80f03460674025851e82d3103c1a4816588ea092c0244153982e309c32a8138827b0d64586407f831e4ca2022c0f1005f01148748165005e074403f8625008a054cbd28c2d027a035c62c416599ca054ea9b8044807f1f9401f407b857a01ea018c0310271006e0fb801a81bf0f340bf402190e60082032cc1100c9033e1a48e7681930d245e8409383a20992033c18111ad016611c82da808b346c09e9337079a083c02c856f005e07446168437111e01fc312813d02ca375c5fc8839101e294c30983dd0dda019c62c830b008a1a6429d8ca91a1d019e416802f00fe04f40bc840308ce255409887831d1614ec6874059985a00bc03f8671111e04f46728dd7190e159cc2583d517f2200c3a7402f80ce00bc05f40358d1a0162017c0c9027a0914bbd8dd7013a112c2b7821302ca203c3098a53006a058c1ed83dd06b6543cbaf8103019e037c2508093005e030419286e302fa4652017c839071200bc2ff40dfa57a2aa4327826c80cf019c05f40cf972a04f2033c13d190e33940678d1b114601e4033880307aa058a033c13d00fe19542b38669242622f451f89c1114601e441583cd185a054c44b872b00ce037a0a9c43301bf543c62c40cf827a01fc643865519ca227c658845d089e01e491286671a1d01fe03f80cf02d233dc107821504220e7c32e850702a602fc6728c59026610c4658821519ca4564226883d01be343a03fc07f0431033e067820e82d333dc107807f00f204f41fb932c80ff33dc0b481ed00fd05a605f950f00fd033e2a18cf6814b064c0d9407fa2ba05cc68d820f00fe085467280bf042204cc67b813d036605dc1ea8bf90806119a03fc0c9013a01fc1058cf680ff33dc22e807f041e60940b98d1b042a08442198ce502c602944df8bae80ff091467b80c908420274021c1890cba59b4af581692c9a072c06787410eaa13b430c8129016201fc182802d04e2010a10accf7042a572c10742158192027410882170cfe15dc1cf82151072203c30988630cba29845f9870f056d085610a8218842f085409e8dd7073e085c89692a9182108666eb813c842f085409e82170c26375a10bc215027a085c6088dd6842f0e7c10a813d0e1e375c41c880f1532218a10ac20f0cba5f0a109c3cd1bad0846616813d26d64c5a107c0c90139082e20e865d025a5932068c18901a101460bc805108060d74394872707de489cb5841c3886608c20dbc82d0e4906ae2248e528193160c1fa915d1a36032462c820b027a200440d8bf908060d740d58c2d0a1210cc416862b175e1c9467281b7019231641ae8433041604f42018801105a1c942b28cf70b0a28e422580bf190e4d042ad9701196106de21080c918b20d7409e8403041606dc1f385892ebe012c85941ab8b06070a0a0c3d507e9032610583e10356346ca8780bf028207b467b80c9264e2fe20f6c40f03d906ae2c181aa841b45741fa420b8e2204f2104c26900f9081e41586b4837f203c309856f1072562c95e825d037e2af2070c86d0ace0382009c70925ae5b3c28892cd055e004a102c1770365078610382051ebe078485b4207a08a3cec0fc904a840b079475e4203914a33f2100c69f1a09018e031812083df10fc08141ed848e)) (q (ReplayFast.packedGroup 6 0x4854018918501a50236425804d0472023205cd5370172212c08e8bed0fee013404a8cdd023a43a411c808d00b6313461180bf1746103401940b99096013404a87fd017254dc66e90e9047202346268c23017e100c2188179263a486c51981c3006502e6026811d107e0932052c06d01f90236026889f01d6091c41e8a190ab2013415b80c92b8605fa02dc41d009a03ac02d408780ba253a041c0f1011a020c47680bf079a21842fe931911da021c80787a50f463f8429e9004811b020c476869681071bac015c0b911da06cc0c6887301e2203c32e85710122029400e80bf078221641e683db00920ca4a6e8083005604bc062808c810723b419280c5010500ae609825b2bae0dd43cd869b0055006631e8191003105c670087a50f464272047c08f0d320c1a0b6c4e90cfe16020b4c8890229041e08380be82cf1d7c249915f0f4614020b2c8670ace20cc956984a82330f2c2108445059a08ec0d28bea820b19fc44440e7901a5832033c3db079a20e430981d710be5824058834f06360c0c0d488730aee2bbc033407b8dda1842019c119020a00cc03d80bf08ba227c0738211048e0adc11c883d1432156414282c102fd041603d80bf0066039c075c245089e107415c40e780f602fc019845d01e101ee03d80338066323206bc421029a0a34a81825080f7039c61d807b2a6e31e406b915d047201e40868c1681af31e407881ab01ae305a03dc07b18fd039e01990e9191900ce0748032812f01bc3bb833b2d1a176429b86bf015e1222019c0970065033e49e87ec812f046402cc3cd07b100ce61d8119020a03ac452816502ce087c5ed8c1718d6100c21982b70f0e039c5c9820f0842033c642803318f219cca43818716be28f416187370512263c0d28253042a112c1168059038100ce63580e717261e1c219882d0232200c201817102d216142b089431472361ca479341112e05b463f80bf0cca00cc44180970eaa06920b8c11908060004219882d100621a4327816d1476397c5078d87013a16340cc416d905a523c9a08c7f2fae02fa073c4330232200c201876b2c2e14244df80e72436193c63c8c7f14825f5c9a080be82cf0f6408c41658232228c03c810501d630ec08c88a504262f6c60b8403100609f4641869d029a2e4c16396170a1209a403a894f228e193c08d8561013a203c079414d84460122091c80f0cba15c443988370432048c431408d811a1692082c11907aa0f6206ac0d503fd03a62078457008a02fa046ca530d35021e0ed815680ff0fb467e407b812a01368ae80f0808b10fc00d402f914a044200dc01b08e60114970803b21d2103c03f8193034606740cf802f299e0f540be83db010e09fc082814d216a3e9c02690728037006c1f2404d86fe058a00dc04d08de533c02292e13002074487492e5068a0dcc03f819300f61a64954801a80f70b5c3cd806f065e059cb02816c809b03a40248045808a0f9420792e1300203c40e8804d02e2102c03d83de809b0adc026847480770b5c01d808d068e0adc02480f0811b103c2178165085e543c23a824b011a0acc124932707bd05b63cd827105ba098c2a04167805a5d4414f414b8296048201fc1cf025a17e2015c2d504be0704b4740278056009c262803f2ded00f610c803d0a5205fa089c1e90269043633581790ace20941b081330862176a075cc3b06ba18d2061c1ed2905025604a820c809b11cc155401b8036013204ac44d012a093441f8835016f51bc002d42f00090256126883f106a1f542b8865d01d60254025982b018602da04ac2b901d609341fb883f10821f54438865d06f620d40868113012a069c5669428812b02fcaf580950399044e2b8804b3056068405b410d8cba483c0d382fe81d707dc12040c3833a14d2040cc3b188631340408c56816f51ecaf540958e820774049405b856e016a049d25f04dd024633285fd1d1e08d200dc1e500363c940f18fcc809b0134114408f81e22acc20b820f042a10fc2758ac6810703ac0e882350d3602e42d2404d92be07ca019c1890225008e0c1805e803f013400f846908d6112c05f802308ca020c1ee83d52dfe00cc76b9289032e073a019c033003d020e078801e809b007c234846b089611940788889017e008c88c83cd182217f401986b91dae055c0ec8e21012604cc05c92891e563ba40478331012a2a9c6b040338a5a14c42938224804706ec69680f101d61e941ee84511bb1007e00f844b017d007e0e5809103a2072c109846908ca0124235801f0fbe008c0fc8323054609e40fb94c30066389c226808b06f225640ef8ee705d63f5a019c21304f207ba011c01f0fc611ac0e5804908ca11a415e81bb1dae00ccb048217088e01343aa84e909ce148c2fd8023057e21249f887c4804711ac2328ed708d206ec0e8844300460fd40819479060901363ef84690396084c02682870632040a019c46b08ca3b5c23486b90376084c6ee8279055a09940fb94c30066020c045cbb507b20442041c46b1c6a01e4566885103e100ce17482ed06f228740fa8ee4803f11ac23280331dae0b1488a81cb009211a415e807902da022c29182552c12111c041837f003d022e235803303760af488a84651dae072c024807902da02a41f988750426013415383391bba07dc428818f0316530c0f88acd021a0f5c25c404d90ea) (ReplayFast.packedGroup 6 0x6e0028ceb179a1a4c00d401f800a0adc1fa982501f632dc26e87550e92007c1f4842f064e0a24157838b056a086c68a401f800a0adc4a897230462345200dc0051866003c05f87f7285601fc009d33b0065004616381f7056e44a41f4842f042a08741188daf0479003e055923d2649000600383d500220a644528000801b15c400f4001800a00046198bff100600346758833001e33f400980e918be0334b0d80be802700140068ceb001e33f46198bff06b6200c00082990eba219c2888cb717e2036c68a400f800a00346758bff0002108414c800f0a2232dcb0e84f71a2a12b40748c5f0806131c861400f90e600042748e36801b00340008777053220340748005006615dc439883917fe108462f8403001e193c0b797d7225e27f43ba961d09ee097423490b0801f001420188030eba220451782cd001e12a44c2809f0e2632da006c00517fe200c00084210eee0a643ae8cfd004200cc270800d0026317c2018881145e0cfc0078985268a06fa009c0051096374c41c8421101a21d45598675011e1f6405f8371003601bc2348863237205ac2ec8097067a02bc023400d800a33f40198c33013a115468a869f10620ec4011400181d200140138bff176a004c1ad8803000220e4406884b18be0034056864f004244bc0158dd314a62fcc05d8068805700140b74021800a0552006c005004e317c0098bff06b6200c5da8001085e1dd4122801521b64a4c0108cfd001a05dcb488cb700563454418818480571c24027400d858e101c1ad880313e2253c4a9921b127a22f45198933001a0e0c327849d0139009e45282988043091486d880d0726220c0c480a12bae1d0402080f502f61b2c060819a802700140ab82988003001414c815705322294002829917fe2ed4675880306b6101c0098021106e1c2496b95bd09761e4c15796c10d8e00cc000802701ce03ec0414027800a317c0198ceb19fa055458a933b015a02fc2868665085e032c949802701f10006002840f2a1e150c00080bf02ca33f2010c0050042008e0748c5e8043001414c8d15176a004c00282c707c21df45ff835b100633ac3ae8867006606f467e80212732253c516947d12661dd432797b702dd008600285610ac64f1c04e801f80560492009c00519d620cc5ff840706b6200c14c875d10ce32dc3c0801f0e761d0400980331a2a5ec426f869f095a33f40748c5f058e55044fd949502ee11ea00fc005053232dc3c08ceb10662ffc203835b10061d7443381951a2a1a7c0748c5f030a0b1c67e801f28fa0fbc3ba8177004228b4465893309ba193c8ba86490ac25e42010c93d236652f43768384803f1a7c4a896e5006500461ea800709e230a400f8011000a343400380d7175614240748c548023007c00880d7175500460028c290022007c07480071a1a31540a8864f056e10a490d8a41006611e42b88021225e4f1c4448091007a00da010c005000e30a400f803308f234340748c5508522544163815110ce32bc091878704025b9200fc0051a1a22940034011800a343401d843318a9001e0a18007078a0f54002932700c5003e2109322800f001401180f1005a04e409b812101d2047c093800708d2112c05f801102b24d0451c912928fa003c0174011800a001c22580bf08d200b40748127023e008c078880d024204e4416877f026e0124088810328fa255490d813b148213a444b8665020e45ec41c980f225a0e4c01092a9035a0f741ed801f08120042024c00708d2008c078800f8eee10849ba80b10091001e002802301e200b409b8121000e00bc3bb8421059a269c19f975f149e0c24124891c800f00140748127023e03c409c835b024220b43bf840128fa253c90d8e5f1482225c332809503a219e4085814b02b220e4897912d02da060495481ad001e00cc0328007228502560028665024220b405f850d075604c4c09822b03120522044d41d026900b661580050242229c011c005012a600408f80890276048411781350f0604642228215079a01e441083f5103260040fb82b70206255405f809906560a4406380c1052e0a541a59313005a01b409f812b0045026640c82d905aa4c4c052802c812b001414c80e900c502260448299011b00141fa80790a860582044c3cd07ea017e40c887303ee0adc222808900be1d5416682d52bd64c4c113405f800a08542b8865d10e60ce4195829109da0a5c212802d044e0ac4094805f044206ca039d1470235016e10a80c2809b001433280bf029619e40b4403180e600ca007c1af0c76068c0f0400583aa013404a88710172023405f800521d2003c018805b17de313c055894322524c945d2844d0525016e01890e9009a0adc04680bf0172043402d869d0d3e31541188c5680b700c400290e9011a02fc05c810d17a60d6c00787f702ca00ca018c00f0fee013411c90e9000a023405f80b9104a025460a8c27179205e4201835d0ace19ac2f487370e660382002c005001f013404a813b011a02fc05c90e90472047c0868138800b08340968377011a02fc05c85c51096160c026809510ce1fdc0188af726d6309c15b90e9083a016c0028133189e52c45d283610862101499282c7001e3df40008099021e3f6c7f6894f12a60a946708b870b8e240c06a40318fee023405f80b9104a01342b3866b21d208e402d80332676)))) (q (q (ReplayFast.packedGroup 6 0x3400086ad01ae02342228242800700342108019000e0f8400087ff0046100c01680d700f2006c0e883d90022000ca1783c8805b035c1fa4023801a035c00281b48007001400c81b30cba003421080010d5a000c0cf82668037001432e8019017e143400d8002801b03c400284210032001c43680010d3a003404e802f100a00b432780370242047409b80230ac620ac1ae80bf0a1a2594b268003133e045c1e1403780020064006809d100a00b423c8032805b000400c800d013a00bc0168033006e000400c800d013a00bc01684df000a586c0ac4037800a1cdc00c800d013a00043ad800707c202fc011816308360f343ba402f892600ca016c019005a0036210800d048a010a006c005001900b6019809d000a0064003886d00021a740ec81630ac60d7401681211056081c4b3898315ba059a016c75b08062e1485d84f3145d008e0028019000e000434e8121023a04dc3bf80ec8033001c00c80332fae193c0c491c109ba572c04e800109260fd4068802d0046108413988390d5a1204341824507c20f7403394ad276a46640e280b10d1e0cfc0b8402d89ba0adc13782550a9201ea011c00500021ab4154877f004222941f0810310da000406c8110804300140b1401980420fd41e680050046001c1f0877500420fd400086ad006612940168019196e197c002816f024202740008033092620141fa84030392035a00cc00502420fd441c809d000e21cc896912f0af205dc00c855b17fd00b6010809d000200cc24986ad07ea00bc0118839017e001c439882d005a00dc1b182e3026e00e408a84e9053644b433f822d026a044c0c08cf5094e275a01cc0010066124c2108aeb147a2b744c29391067e035c13097890a0500de01083f507aa001400383e10042008c017800107ea00b4416809d0066124c2108775017e035c19f8037022a057c575867909be264451e80b5130a0aec04f8502806f44b4897818d035a575c181402f800a04e46198023004200b61fa802b914a035a011c005000e0f843ba8021013a02fc0008023005600bc0168bc916fe03dc601402d800a001c010809d07c21dd4011802b005e040c00088a5005a0adc12a871b006500be002800117fe2ed4134807328f900b6002800706c20f84015810300461dd40008021013a201405f869d005a0b1c992937b00ea486c327858d0b162904897810126822f7a016c82d000e0d841f0810300021d8c010809d100a02fc2bb8b77005a193c2c2841b006628e4398855b292e615a016c577000e44bc3258b9902ee5434575402b80420502011c02107ea04e41ea800502220484010809d000e0f840008103026e585c134895115ba4e4401940218aee001c1f0887300021ab432e802110721f64309880f152251bc1e6849a8043001432e800707c2000403c8021108e168c011810300562ffc5da835d01ba0b1c13482b72cee59f421783ef02ee0854af5809300a500ae1ec80bf086a000409b8027acee0442011c00501de026a010c00500f2041400383e100021ab43ba80211866008c4ae9343176a108407780bd041e4dd4b0c93c92322016a011c005000e04140108c3306c232dc000808d0ec60f843ba80790ff219742bb88730d5a1a74171931104da04b430a81770b820bfc0199229091651ec2f284df0046029c20280ad1bd60fac3bd87850dda1b9468a4023803a08b2010c3d90119001e002800707ea01e42a1815a80371974b26812b0c41003e002820f059a0a0a003c0e9000a001c60a836f06b60ddc62f8001001e0adc00d80bf0eea008440785710cba035c0818b8910ba4d0462181051112024401e828a804300cc08f80210001006e007803306de047c000801b0043027401c80d71711006e00782b7000e03eca1595cb304a0954137866502461bb42a48080801f00140b94007879a00140f3400180020f340028079003634340038237056e08c468a882303ee00041fa83c517fe600462f835d0fee003c10e805f07962ed413a8cfd00d6061465b400f8842003a00dc3d9000d003e2228819078a1ddc19f80852c3202bc13b806d08ea06c402581b90b7900060028007000201e400788a31a19003e0038001001e4c9c1ec801a803f001403f8c4e80370fd400e841d04b2001420e83f508462ed462f8c3300f200740fb87f7017e4dec3278155043a08f413681751b6600fa007c005000e000403c87f716260fd400783d918662ffc0748c5f0806006c16f842101de00cc3b4801f017e1dd4010894f145a485c44082c302aa09ac119402186b6209c49e8e5f00c20e0c1d5824f0751007e002803308061fdcae5807f0386033c516401b800a0f645ff80e918be01e400783f5014e006c05f80f1000a572c03f8c3306b6209c3fb8005056e095c68a8185196e112c13d401b800a317c163840318660d6c41388190fee485c9bd8237129e193c49e89d900c20e0c1308117056a4aac985400f800a01e4074895d01520f6400280e912ba03c415b80790fee0fd4675800f176a108401980112c3632dcbd88cfd0cba03ecb2696c702520cb2008c00519d630cc4198c5f017e1dd406680ab19fa250c89482052639003e002807901d225746198ceb1066317c1d080f1056e0fd43fb886705be1dac163800f017e00444f1850d003e01fc2b3801b0066055499d87250cca10bc236944f2f69) (q (ReplayFast.packedGroup 5 0x142b280011626160c00386ad0ca6003405f8051138a0f5407f400d800a194c2b28001100a2c4c2c1800706c20f84122844b07aa5d7c0058103086606da003c007027200141e2813706ba000c09d812107c21114006824508e61434072800f023a04d414e8054801b04dc0718103001a0442007c005024220a43c18445078a000c09d83e100021ab44aa8103079a03c4121400d80020f3455080790dda1bc40444007800e00340028bff078a30ca006c3d900b20f545e44007800e01640018c2708060034217844b017e0ffc03b8032801b001c02c837700021ab40068b7f114a090a006c00700b2000c20180011496054c5c24007800a001c0018ceb186633f40068bb5079a00146198445000a03bc1bb80010d5a090a006c40306ba00041638269079a01e4b3b967d085e4bfc9b78177017e1434084971c800f0014201835d00021ffc00181470d3a001c6198cfd0ace00345da8989104a30aa006c005000633f42b3800d105e5e7468a400d800a100c00080030e4628b40aa8b84800f016420180010ffe000c613892b0065000e0028001000e0f8400c8003001a003c0088377100e0d74081801b058e008409c8c33184620ac104809d0ae2197440780f3129e51f44498030804300140008011003609a400c8007004202740118ceb023a01cc2144023800a008404e80010022006c1348007058e000c1f083770206201c34e88330ac601f403a812080430014003801b058e000c1f0801106ee040c1ae8001100e003c00685710cba203c079892d129e28b447a92ff28fa485c04f8177024e14340e38b85022e00cc27f810080370014001800707c200441bb8103001e003400c8111176a2dfc19b8ba3114a0adc00d9487173200ccbb5809d0ae21974c128889012200f43068bac80370014001801917462ed4415800d000e0f8419b8a6914ca2dfc008837702060d74000880710da189451d8a3900ba20442b49129013a15ac1f4931d05960b240bb88b30fce06ca008c00f07aa0014008809d001a000c00c800700022f245ff8bed026e2ddc043842880230014007800d0006006400383e10ae219741ea810317922ffc5f6813716ee10cc0e9802108522f7c15b921b304a222401e8a410122297a007c005001a006400383e107ea003c05b895c801f0014006808d000e0f8400180a7080a00041ae966f06ba1014163892d145a23d45c2803309fe276a006c0050006001c1f08001001a0adc1e683f5078a040c007835d011659bc4a792ff02ee57ac0598254801f00141e683c5036900361e680f08007000c14780030842006415b83d5041e0fd4979865d0416003c15840038006) (ReplayFast.packedGroup 4 0x2404e8007073e0f840008011085e10c43ba850d002a436c949801717fe24543768a53009e460a00bc005001a0f84003839f176a00443ba84310a1a002404e841d003a08fa008c005001a048400087ff000e0d8400181550159003e002800d00120274003839f07c200040078827106620c403c8ceb1a2a0f542b79383006a2ffc37687752325003e002800d00060554002800d0242101400087ff000e0d8400181470d3a24cc9bd8a2d144e02fc50791470ace0c5c3408cea801b002404e800706c20f8400081fb086601e41ea800d0ffe003c08188a50066195449585090b0a2e8c4a180a31b0e2eb2007c00d000e07ec0158078801b0014004809d000e07ec03c83d5026e20b4219839f0006051c000800d084200cc00781150292523c51e8a3b131e005c06b83a30ace295c05a811d094e18e434c86d4801f002404e800703f601e40068033101e0e7c00086ad2c3602fc0268179028a28948be811d0c9e20e4309828126164af401492a6801b001c0fd807907aa04dc2198027000100260028565000220140038361073e0f8400181470d3a00340908127105a283c4a789c1001202fc0a5817903f90026002800d000e0484416839f07c2049c00181470aca0d8400088050d3a283c51d948f022a2c4c06f961b0eb600241638056801b))) (q (q (ReplayFast.packedGroup 3 0x1c07481728013000c00380e9189d001e002800300021a741f08007073e0d840048cfd0276007c3ff8079001a2e9416384050a1210a403a864f029e253c1ea8561101e03cc5f7400d8006001c1cf83e10012007c03c80d7000a000c004820302750026002800f0842000400681210ec61ffc00186ad006605540048bff08062204517833f130a0044b0d844b196e090c042809f0e2500460028001001a04843b187ff000605540048bff080622045139147137a001c1cf83e1017e1dd4336400980120274007801d08420f4c038400f800a000400681210ffe000c5da8405001e00446758bcd00250046002800d176a) (ReplayFast.packedGroup 2 0x4605f950f001a00441e6800707aa2f4c1d080bf001e000c00086ad0896090c5c4815d161900460028079017e001ca87815a801f001c007400b800e002c007c0e9023d002e0748005013a00243298001001a0fd41ea800b079a001c34e8bd3182a0e84416865b138228b48fc9333188605345c4400d800a)) (q (ReplayFast.packedGroup 1 0x3c3ff800b001a0adc004800700061ab434e884b07aa203c1e6821f01d22f4c60a83a1006605740b28c4d0ade20e46e987d914a6126c012813d1711) (ReplayFast.packedGroup 0 0x11008a00140008079000e056a000c0110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44618 : (runProg 6 (evenMask 217) (s44618,get4 s44618 0) p44618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h100 h102 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s44618 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2952 57),Z7275,(R u1 Z5 1)⟩,⟨Z731,Z3808,Z731,Z731⟩,⟨Z1505,Z5403,Z1505,Z1505⟩,⟨Z2240,Z6314,Z2240,Z2240⟩⟩,⟨⟨Z175,Z3183,Z7555,Z175⟩,⟨Z913,Z4282,Z913,Z913⟩,⟨(R u65 Z1692 65),(R Z5686 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6560,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z398 1),Z3446,Z7837,(R u1 Z398 1)⟩,⟨Z1121,(R (R Z4650 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1945,Z5827,Z1945,Z1945⟩,⟨Z2690,Z6826,Z2690,Z2690⟩⟩,⟨⟨(R Z621 u14 14),Z3671,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1310 u28 28),Z5098,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2131,Z6070,Z2131,Z2131⟩,⟨(R u53 Z2809 53),Z7050,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3000 57),Z7340,(R u65 Z28 65)⟩,⟨Z749,Z3862,Z749,Z749⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5467,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6366,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨Z244,Z3263,Z7667,Z244⟩,⟨Z970,Z4354,Z970,Z970⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5707 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6616,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z465 u14 14),Z3500,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1174 87),Z4676,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2003,(R (R Z5852 u48 48) u112 112),Z2003,Z2003⟩,⟨(R Z2718 u100 100),Z6905,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u78 Z681 78),Z3710,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1352,Z5156,Z1352,Z1352⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨(R u64 Z2868 64),Z7132,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z3038 121),Z7431,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u78 Z785 78),Z3886,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 Z1582 96),(R Z5531 u102 102),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩⟩,⟨⟨(R u87 Z315 87),Z3351,Z7746,(R u87 Z315 87)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R (R Z4486 u48 48) u102 102) u112 112),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R Z1813 u100 100),(R (R Z5761 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2605,Z6676,Z2605,Z2605⟩⟩,⟨⟨Z526,Z3570,Z526,Z526⟩,⟨(R u87 Z1211 87),Z4911,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2026,Z5958,Z2026,Z2026⟩,⟨(R u117 Z2740 117),Z6942,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3737,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1378,Z5191,Z1378,Z1378⟩,⟨Z2187,Z6186,Z2187,Z2187⟩,⟨(R u57 Z2917 57),Z7179,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u92 Z3098 92),Z7486,(R u4 Z154 4)⟩,⟨Z864,(R Z4142 u102 102),Z864,Z864⟩,⟨Z1598,Z5572,Z1598,Z1598⟩,⟨(R u78 Z2393 78),Z6486,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z352 4),Z3388,Z7783,(R u4 Z352 4)⟩,⟨Z1079,(R (R Z4564 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u53 Z1879 53),(R (R Z5796 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,Z6742,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z564 4),Z3613,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1248 57),(R (R Z5029 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R u53 Z2757 53),Z7005,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z713,Z3784,Z713,Z713⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z7235,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2956 57),Z7283,(R u1 Z13 1)⟩,⟨Z736,Z3830,Z736,Z736⟩,⟨(R (R Z1526 u14 14) u32 32),Z5411,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2263 u48 48),Z6326,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3207 u128 128),Z7598,(R u1 Z186 1)⟩,⟨Z917,Z4292,Z917,Z917⟩,⟨Z1706,(R (R (R Z5690 u48 48) u102 102) u112 112),Z1706,Z1706⟩,⟨Z2443,Z6578,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z422 65),Z3470,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R (R Z4658 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1950,(R (R Z5840 u48 48) u112 112),Z1950,Z1950⟩,⟨Z2694,Z6844,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z629 78),Z3680,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u92 Z1315 92),(R (R Z5108 u48 48) u112 112),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2140,Z6084,Z2140,Z2140⟩,⟨(R u117 Z2833 117),Z7079,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3010 57),Z7365,(R u65 Z32 65)⟩,⟨Z753,Z3874,Z753,Z753⟩,⟨Z1544,(R (R Z5488 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2302,Z6374,Z2302,Z2302⟩⟩,⟨⟨(R Z253 u14 14),(R u64 Z3275 64),Z7676,(R Z253 u14 14)⟩,⟨(R u4 Z982 4),Z4366,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6634,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z473 78),Z3506,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u87 Z1178 87),Z4692,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2008,Z5856,Z2008,Z2008⟩,⟨(R u53 Z2725 53),Z6913,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3718,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1363 u28 28),Z5171,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6142,Z2171,Z2171⟩,⟨(R u64 Z2879 64),Z7142,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3050,Z7449,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4074 u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1586 96),Z5545,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2345,Z6442,Z2345,Z2345⟩⟩,⟨⟨Z322,Z3357,Z7755,Z322⟩,⟨(R u53 Z1041 53),(R Z4509 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),(R (R Z5769 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z6690,Z2610,Z2610⟩⟩,⟨⟨Z538,Z3579,Z538,Z538⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z4972 u48 48) u112 112),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2030,Z5972,Z2030,Z2030⟩,⟨(R u117 Z2744 117),Z6949,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3746,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5320 u48 48) u112 112),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2193,Z6202,Z2193,Z2193⟩,⟨(R u57 Z2921 57),Z7190,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 (R u53 Z3116 53) 57),Z7522,(R u4 Z158 4)⟩,⟨Z882,(R (R Z4163 u48 48) u112 112),Z882,Z882⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5586,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2413,Z6540,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z366 68),Z3415,Z7788,(R u68 Z366 68)⟩,⟨Z1087,Z4574,Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R (R Z5800 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2662,Z6761,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z581 68),Z3632,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1271 121),(R (R Z5039 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),Z6022,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2761 53),Z7019,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z717,Z3791,Z717,Z717⟩,⟨Z1469,Z5376,Z1469,Z1469⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z7250,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2976 121),Z7295,(R u65 Z20 65)⟩,⟨Z740,Z3839,Z740,Z740⟩,⟨(R u96 Z1530 96),(R Z5419 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2268 u48 48),Z6338,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3218 64),Z7644,(R u65 Z208 65)⟩,⟨(R Z942 u23 23),Z4310,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1724,(R Z5694 u102 102),Z1724,Z1724⟩,⟨Z2447,Z6589,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z430 65),Z3475,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1160 87),(R (R Z4663 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1983,(R (R Z5844 u48 48) u112 112),Z1983,Z1983⟩,⟨Z2703,Z6872,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z634 78),Z3686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1322,(R Z5128 u102 102),Z1322,Z1322⟩,⟨Z2147,Z6101,Z2147,Z2147⟩,⟨(R u117 Z2843 117),Z7092,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z3014 57),Z7389,(R u4 (R u1 Z37 1) 4)⟩,⟨Z757,Z3878,Z757,Z757⟩,⟨Z1565,(R (R Z5492 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2316,Z6386,Z2316,Z2316⟩⟩,⟨⟨(R u78 Z268 78),Z3319,Z7735,(R u78 Z268 78)⟩,⟨(R u68 Z1002 68),Z4398,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R Z5734 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2576,Z6644,Z2576,Z2576⟩⟩,⟨⟨Z493,Z3534,Z493,Z493⟩,⟨Z1182,Z4706,Z1182,Z1182⟩,⟨Z2013,Z5863,Z2013,Z2013⟩,⟨(R u53 Z2729 53),Z6920,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3725,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u92 Z1369 92),(R (R Z5175 u48 48) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z2904,Z7160,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3069 64),Z7458,(R u4 Z144 4)⟩,⟨Z833,Z4092,Z833,Z833⟩,⟨(R u87 Z1590 87),Z5564,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2353,Z6462,Z2353,Z2353⟩⟩,⟨⟨(R u4 Z335 4),Z3375,Z7760,(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),Z4524,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),(R (R Z5773 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2622,Z6716,Z2622,Z2622⟩⟩,⟨⟨Z544,Z3594,Z544,Z544⟩,⟨(R u96 Z1223 96),Z5007,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2055 u48 48),Z5989,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2749 117),Z6976,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z705,Z3757,Z705,Z705⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5330,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2198,Z6218,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z7198,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 (R u117 Z3142 117) 121),Z7531,(R u68 Z162 68)⟩,⟨Z891,Z4176,Z891,Z891⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5663 u102 102),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2417,Z6546,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z373 68),Z3422,Z7799,(R u68 Z373 68)⟩,⟨Z1098,(R (R Z4596 u48 48) u112 112),Z1098,Z1098⟩,⟨(R Z1919 u102 102),Z5816,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2668,Z6788,Z2668,Z2668⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z3639,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u121 Z1279 121),Z5045,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6042,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2781 117),Z7028,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z721,Z3795,Z721,Z721⟩,⟨Z1473,Z5395,Z1473,Z1473⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z7254,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z2980 121),Z7304,(R u65 Z24 65)⟩,⟨Z744,Z3858,Z744,Z744⟩,⟨(R u78 Z1536 78),(R Z5450 u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2284,Z6354,Z2284,Z2284⟩⟩,⟨⟨(R u65 Z218 65),(R Z3258 u128 128),Z7654,(R u65 Z218 65)⟩,⟨(R u87 Z956 87),Z4338,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1736,(R Z5701 u102 102),Z1736,Z1736⟩,⟨(R Z2451 u112 112),Z6606,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u87 Z1166 87),(R (R Z4670 u48 48) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1995,(R (R Z5848 u48 48) u112 112),Z1995,Z1995⟩,⟨(R Z2713 u100 100),Z6898,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z640,Z3692,Z640,Z640⟩,⟨(R u92 Z1329 92),(R (R Z5141 u48 48) u112 112),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7114,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z3028 121),Z7408,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z3882,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5505,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2321,Z6402,Z2321,Z2321⟩⟩,⟨⟨Z303,Z3327,Z7739,Z303⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4416,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨Z2598,Z6665,Z2598,Z2598⟩⟩,⟨⟨Z517,Z3550,Z517,Z517⟩,⟨(R (R Z1206 u23 23) u32 32),Z4724,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2021,Z5870,Z2021,Z2021⟩,⟨(R u53 Z2736 53),Z6934,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3730,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u92 Z1374 92),Z5185,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2183,Z6170,Z2183,Z2183⟩,⟨(R Z2909 u128 128),Z7170,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u92 Z3088 92),Z7477,(R u4 Z150 4)⟩,⟨(R u65 Z849 65),Z4108,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u87 Z1594 87),(R (R Z5568 u48 48) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6476,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3382,Z7776,(R u4 Z345 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4544,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1837 4),Z5786,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z6727,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z551 4),Z3602,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1235,Z5015,Z1235,Z1235⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6000,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2753,Z6980,Z2753,Z2753⟩⟩,⟨⟨Z709,Z3778,Z709,Z709⟩,⟨(R u92 Z1436 92),(R Z5352 u102 102),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2210,Z6238,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z7212,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 Z3169 64),Z7542,(R u68 Z168 68)⟩,⟨Z899,Z4258,Z899,Z899⟩,⟨(R u1 Z1663 1),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2421,Z6553,Z2421,Z2421⟩⟩,⟨⟨Z384,Z3428,Z7821,Z384⟩,⟨Z1113,(R (R Z4624 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1935,(R (R Z5820 u48 48) u112 112),Z1935,Z1935⟩,⟨Z2677,Z6803,Z2677,Z2677⟩⟩,⟨⟨Z615,Z3645,Z615,Z615⟩,⟨Z1293,Z5082,Z1293,Z1293⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2788 117),Z7038,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z725,Z3801,Z725,Z725⟩,⟨Z1497,(R (R Z5399 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2236,Z6304,Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7261,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2953 57),Z7279,(R u1 Z7 1)⟩,⟨Z732,Z3809,Z732,Z732⟩,⟨Z1507,Z5406,Z1507,Z1507⟩,⟨Z2241,Z6318,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z176 1),Z3201,Z7588,(R u1 Z176 1)⟩,⟨Z914,(R (R Z4286 u48 48) u112 112),Z914,Z914⟩,⟨(R u65 Z1694 65),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6561,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z415 65),Z3465,Z7838,(R u65 Z415 65)⟩,⟨Z1123,(R (R Z4652 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1947,Z5837,Z1947,Z1947⟩,⟨Z2691,Z6827,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z626 78),Z3674,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1311 u28 28),Z5100,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨(R u53 Z2817 53),Z7051,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3001 57),Z7341,(R u65 Z29 65)⟩,⟨Z750,Z3866,Z750,Z750⟩,⟨(R u96 Z1541 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6368,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨(R Z249 u14 14),(R u64 Z3265 64),Z7671,(R Z249 u14 14)⟩,⟨(R u4 Z973 4),Z4356,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u100 100),(R (R Z5710 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6618,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),Z3501,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1175 87),Z4678,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨(R u53 Z2721 53),Z6907,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3712,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1353,(R (R Z5158 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2166,Z6132,Z2166,Z2166⟩,⟨(R u64 Z2876 64),Z7134,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 Z3039 121),Z7432,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z786 78),Z3891,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 Z1583 96),(R (R Z5535 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩⟩,⟨⟨Z316,Z3352,Z7748,Z316⟩,⟨Z1023,(R (R (R Z4488 u48 48) u102 102) u112 112),Z1023,Z1023⟩,⟨(R Z1814 u100 100),Z5762,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2607,Z6677,Z2607,Z2607⟩⟩,⟨⟨Z531,Z3574,Z531,Z531⟩,⟨(R u87 Z1212 87),(R (R Z4914 u48 48) u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2027,Z5962,Z2027,Z2027⟩,⟨(R u117 Z2741 117),Z6943,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3738,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1393,Z5192,Z1393,Z1393⟩,⟨Z2188,Z6193,Z2188,Z2188⟩,⟨(R u57 Z2918 57),Z7184,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3099 u128 128),Z7503,(R u4 Z155 4)⟩,⟨Z873,Z4150,Z873,Z873⟩,⟨(R u87 Z1599 87),Z5576,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6533,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3390,Z7784,(R u4 Z353 4)⟩,⟨Z1081,Z4566,Z1081,Z1081⟩,⟨(R u53 Z1885 53),(R (R Z5797 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z6746,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z574 68),Z3620,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1265 121),(R (R Z5036 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6014,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2758 53),Z7006,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z714,Z3786,Z714,Z714⟩,⟨Z1448,Z5372,Z1448,Z1448⟩,⟨Z2220,Z6262,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z7236,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2973 121),Z7284,(R u1 Z15 1)⟩,⟨Z737,Z3833,Z737,Z737⟩,⟨(R u96 Z1527 96),Z5414,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2264 u48 48),Z6330,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3208 u128 128),Z7599,(R u65 Z202 65)⟩,⟨(R Z938 u23 23),Z4298,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1712,(R (R (R Z5691 u48 48) u102 102) u112 112),Z1712,Z1712⟩,⟨Z2444,Z6581,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z424 65),Z3471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,(R (R Z4660 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1977,(R (R Z5841 u48 48) u112 112),Z1977,Z1977⟩,⟨Z2696,Z6845,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z631 78),Z3682,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u92 Z1316 92),Z5109,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2141,Z6086,Z2141,Z2141⟩,⟨(R u117 Z2834 117),Z7080,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3011 57),Z7367,(R u65 Z33 65)⟩,⟨Z754,Z3875,Z754,Z754⟩,⟨(R u78 Z1545 78),(R (R Z5489 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2306,Z6378,Z2306,Z2306⟩⟩,⟨⟨(R Z254 u14 14),(R u64 (R (R Z3287 u32 32) u48 48) 64),Z7683,(R Z254 u14 14)⟩,⟨(R u4 Z986 4),Z4382,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1773,(R (R Z5725 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6638,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z479 78),Z3527,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1179 87),Z4696,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z5859,Z2009,Z2009⟩,⟨(R u53 Z2726 53),Z6914,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3719,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1364 u28 28),(R (R Z5172 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2173,Z6146,Z2173,Z2173⟩,⟨Z2882,Z7143,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3052,Z7450,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4080,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5547,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2346,Z6453,Z2346,Z2346⟩⟩,⟨⟨(R u87 Z327 87),Z3359,Z7756,(R u87 Z327 87)⟩,⟨(R u53 Z1043 53),(R Z4511 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R (R Z5770 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,Z6692,Z2611,Z2611⟩⟩,⟨⟨Z540,Z3589,Z540,Z540⟩,⟨(R u96 Z1219 96),(R (R (R Z4995 u48 48) u102 102) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2033,Z5974,Z2033,Z2033⟩,⟨(R u117 Z2745 117),Z6956,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3750,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z5321,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z7192,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u57 (R u53 Z3122 53) 57),Z7523,(R u68 Z159 68)⟩,⟨Z885,(R (R Z4164 u48 48) u112 112),Z885,Z885⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2414,Z6541,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z367 68),Z3417,Z7789,(R u68 Z367 68)⟩,⟨Z1088,Z4578,Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R (R Z5801 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z583 68),Z3633,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1274 121),(R (R Z5040 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z6030,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2762 53),Z7020,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z718,Z3792,Z718,Z718⟩,⟨Z1470,Z5380,Z1470,Z1470⟩,⟨Z2224,Z6282,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7251,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2977 121),Z7297,(R u65 Z21 65)⟩,⟨Z741,Z3840,Z741,Z741⟩,⟨(R u78 Z1532 78),Z5421,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2271,Z6340,Z2271,Z2271⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3220 64),Z7646,(R u65 Z212 65)⟩,⟨(R Z943 u23 23),Z4312,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1729,(R Z5695 u102 102),Z1729,Z1729⟩,⟨(R Z2448 u112 112),Z6590,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3477,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1161 87),(R (R Z4664 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,(R (R Z5845 u48 48) u112 112),Z1984,Z1984⟩,⟨Z2705,Z6884,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z635 78),Z3689,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u92 Z1325 92),(R (R (R Z5131 u48 48) u102 102) u112 112),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2149,Z6102,Z2149,Z2149⟩,⟨(R u117 Z2844 117),Z7111,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z3015 57),Z7392,(R u4 (R u1 Z38 1) 4)⟩,⟨Z758,Z3879,Z758,Z758⟩,⟨Z1566,(R (R Z5493 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2318,Z6390,Z2318,Z2318⟩⟩,⟨⟨(R Z277 u102 102),Z3321,Z7736,(R Z277 u102 102)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4400,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1789,(R (R Z5735 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2581,Z6646,Z2581,Z2581⟩⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,⟨Z1195,Z4714,Z1195,Z1195⟩,⟨Z2014,Z5865,Z2014,Z2014⟩,⟨(R u53 Z2731 53),Z6923,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3726,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u92 Z1370 92),(R (R Z5176 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2178,Z6158,Z2178,Z2178⟩,⟨(R Z2906 u128 128),Z7161,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3076 u28 28),Z7459,(R u4 Z145 4)⟩,⟨(R u65 Z840 65),(R (R Z4094 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,Z5565,Z1591,Z1591⟩,⟨Z2354,Z6466,Z2354,Z2354⟩⟩,⟨⟨(R u4 Z339 4),Z3376,Z7763,(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),(R (R Z4526 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5777,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6717,Z2623,Z2623⟩⟩,⟨⟨Z545,Z3595,Z545,Z545⟩,⟨Z1224,Z5012,Z1224,Z1224⟩,⟨(R Z2056 u48 48),Z5990,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2750 117),Z6977,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z706,Z3763,Z706,Z706⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z5333 u48 48) u112 112),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2202,Z6222,Z2202,Z2202⟩,⟨(R u57 Z2929 57),Z7199,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 (R u117 Z3148 117) 121),Z7535,(R u68 Z164 68)⟩,⟨Z894,Z4182,Z894,Z894⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R (R Z5665 u48 48) u102 102) u112 112),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2418,Z6549,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z377 68),Z3424,Z7804,(R u68 Z377 68)⟩,⟨Z1101,Z4616,Z1101,Z1101⟩,⟨Z1929,(R (R Z5817 u48 48) u112 112),Z1929,Z1929⟩,⟨Z2669,Z6789,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z590 68),Z3641,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 Z1280 121),Z5046,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6044,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2783 117),Z7031,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z722,Z3797,Z722,Z722⟩,⟨Z1487,Z5396,Z1487,Z1487⟩,⟨Z2233,Z6296,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z7255,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2981 121),Z7305,(R u65 Z25 65)⟩,⟨Z746,Z3859,Z746,Z746⟩,⟨(R u96 Z1537 96),(R Z5453 u102 102),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6361,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3259 u128 128),Z7656,(R u65 Z219 65)⟩,⟨Z958,(R (R Z4342 u48 48) u112 112),Z958,Z958⟩,⟨Z1738,(R Z5702 u102 102),Z1738,Z1738⟩,⟨(R Z2452 u112 112),Z6610,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z456,Z3493,Z456,Z456⟩,⟨(R u87 Z1167 87),(R (R Z4671 u48 48) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1998,(R (R Z5849 u48 48) u112 112),Z1998,Z1998⟩,⟨(R Z2715 u100 100),Z6899,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z651,Z3694,Z651,Z651⟩,⟨(R u92 Z1330 92),Z5146,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2160,Z6118,Z2160,Z2160⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7116,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z3029 121),Z7424,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z3883,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R (R Z5525 u48 48) u102 102) u112 112),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2325,Z6409,Z2325,Z2325⟩⟩,⟨⟨(R Z304 u23 23),Z3331,Z7743,(R Z304 u23 23)⟩,⟨(R u68 Z1012 68),(R Z4472 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1803,Z5753,Z1803,Z1803⟩,⟨Z2600,Z6666,Z2600,Z2600⟩⟩,⟨⟨Z518,Z3563,Z518,Z518⟩,⟨(R (R Z1207 u23 23) u32 32),Z4728,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2023,Z5871,Z2023,Z2023⟩,⟨(R u117 Z2737 117),Z6936,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3732,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u92 Z1375 92),Z5186,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2184,Z6174,Z2184,Z2184⟩,⟨(R Z2910 u128 128),Z7173,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3092,Z7480,(R u4 Z151 4)⟩,⟨(R u65 Z851 65),Z4114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,(R (R Z5569 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2380,Z6478,Z2380,Z2380⟩⟩,⟨⟨(R u4 Z346 4),Z3384,Z7777,(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),Z4548,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),Z5788,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z6728,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z555 4),Z3603,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1239 57),Z5019,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6002,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u53 Z2754 53),Z6992,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z710,Z3780,Z710,Z710⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R (R Z5356 u48 48) u102 102) u112 112),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2212,Z6242,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7228,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u64 Z3170 64),Z7544,(R u68 Z169 68)⟩,⟨Z903,(R Z4266 u102 102),Z903,Z903⟩,⟨(R u1 Z1674 1),(R Z5676 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u48 48),Z6554,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z387,Z3430,Z7824,Z387⟩,⟨Z1114,Z4636,Z1114,Z1114⟩,⟨Z1937,(R (R Z5821 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2678,Z6820,Z2678,Z2678⟩⟩,⟨⟨Z618,Z3647,Z618,Z618⟩,⟨Z1294,Z5087,Z1294,Z1294⟩,⟨(R u121 Z2125 121),Z6061,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z7041,Z2806,Z2806⟩⟩,⟨⟨Z728,Z3803,Z728,Z728⟩,⟨Z1498,(R (R Z5400 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2237,Z6309,Z2237,Z2237⟩,⟨(R u57 Z2949 57),Z7262,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2954 57),Z7280,(R u1 Z8 1)⟩,⟨Z733,Z3823,Z733,Z733⟩,⟨Z1509,Z5407,Z1509,Z1509⟩,⟨Z2242,Z6320,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z180 1),(R Z3205 u128 128),Z7593,(R u1 Z180 1)⟩,⟨Z915,(R (R Z4288 u48 48) u112 112),Z915,Z915⟩,⟨(R u65 Z1698 65),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z6562,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z418 65),Z3467,Z7840,(R u65 Z418 65)⟩,⟨Z1124,(R (R Z4653 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1948,(R (R Z5838 u48 48) u112 112),Z1948,Z1948⟩,⟨Z2692,Z6839,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z627 78),Z3675,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1312 u28 28),Z5101,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2137,Z6078,Z2137,Z2137⟩,⟨(R u53 Z2818 53),Z7070,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3002 57),Z7358,(R u65 Z30 65)⟩,⟨Z751,Z3868,Z751,Z751⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5479,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩⟩,⟨⟨(R Z250 u14 14),(R u64 Z3266 64),Z7674,(R Z250 u14 14)⟩,⟨(R u4 Z976 4),Z4362,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5718 u48 48) u112 112),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6622,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z467 78),Z3503,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u87 Z1176 87),Z4686,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2005,Z5854,Z2005,Z2005⟩,⟨(R u53 Z2722 53),Z6908,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3713,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1358,(R (R Z5165 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2167,Z6138,Z2167,Z2167⟩,⟨(R u64 Z2877 64),Z7135,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 Z3040 121),Z7444,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),Z3954,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5536,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2342,Z6434,Z2342,Z2342⟩⟩,⟨⟨(R u87 Z317 87),Z3353,Z7750,(R u87 Z317 87)⟩,⟨(R u53 Z1030 53),(R Z4498 u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1815 u100 100),Z5764,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2608,Z6680,Z2608,Z2608⟩⟩,⟨⟨Z532,Z3575,Z532,Z532⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z4945 u48 48) u112 112),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨(R u117 Z2742 117),Z6944,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3739,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z5315 u102 102),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨(R u57 Z2919 57),Z7185,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3105,Z7504,(R u4 Z156 4)⟩,⟨Z877,(R (R Z4161 u48 48) u112 112),Z877,Z877⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5583,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2401,Z6537,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z361 68),Z3412,Z7785,(R u68 Z361 68)⟩,⟨Z1082,Z4568,Z1082,Z1082⟩,⟨(R u53 Z1891 53),(R (R Z5798 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,Z6750,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z577 68),Z3621,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1268 121),(R (R Z5037 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2759 53),Z7007,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z715,Z3787,Z715,Z715⟩,⟨Z1450,Z5374,Z1450,Z1450⟩,⟨Z2221,Z6266,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7248,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2974 121),Z7287,(R u1 Z16 1)⟩,⟨Z738,Z3835,Z738,Z738⟩,⟨(R u96 Z1528 96),Z5416,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2265 u48 48),Z6334,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3209,Z7603,(R u65 Z206 65)⟩,⟨(R Z940 u23 23),Z4306,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1720,(R (R (R Z5692 u48 48) u102 102) u112 112),Z1720,Z1720⟩,⟨Z2445,Z6582,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z427 65),Z3472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,(R (R Z4661 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1981,(R (R Z5842 u48 48) u112 112),Z1981,Z1981⟩,⟨Z2697,Z6852,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z632 78),Z3683,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u92 Z1317 92),Z5113,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2143,Z6090,Z2143,Z2143⟩,⟨(R u117 Z2835 117),Z7085,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3012 57),Z7368,(R u65 Z34 65)⟩,⟨Z755,Z3876,Z755,Z755⟩,⟨(R u78 Z1546 78),(R (R Z5490 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2310,Z6382,Z2310,Z2310⟩⟩,⟨⟨(R u78 Z256 78),(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7685,(R u78 Z256 78)⟩,⟨(R u4 Z989 4),(R (R Z4394 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z5730,Z1782,Z1782⟩,⟨Z2560,Z6640,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z485 78),Z3530,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u87 Z1180 87),Z4702,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2010,Z5861,Z2010,Z2010⟩,⟨(R u53 Z2727 53),Z6915,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3721,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1367,(R (R Z5173 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2175,Z6150,Z2175,Z2175⟩,⟨Z2891,Z7155,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3057 64),Z7451,(R u68 (R u65 Z117 65) 68)⟩,⟨Z811,Z4082,Z811,Z811⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5552 u48 48) u112 112),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2347,Z6454,Z2347,Z2347⟩⟩,⟨⟨Z329,Z3372,Z7757,Z329⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4512 u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1827 4),(R (R Z5771 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩⟩,⟨⟨Z541,Z3591,Z541,Z541⟩,⟨Z1221,(R Z5001 u102 102),Z1221,Z1221⟩,⟨Z2034,Z5978,Z2034,Z2034⟩,⟨(R u117 Z2747 117),Z6962,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z703 78),Z3753,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5325,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2195,Z6210,Z2195,Z2195⟩,⟨(R u57 Z2926 57),Z7193,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 (R u53 Z3123 53) 57),Z7527,(R u68 Z160 68)⟩,⟨Z887,Z4166,Z887,Z887⟩,⟨(R u96 Z1640 96),(R Z5659 u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2415,Z6542,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z371 68),Z3418,Z7791,(R u68 Z371 68)⟩,⟨Z1090,Z4586,Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z5802,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z6783,Z2666,Z2666⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z3635,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u121 Z1276 121),(R (R Z5041 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6034,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2763 53),Z7024,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z719,Z3793,Z719,Z719⟩,⟨Z1471,(R (R Z5383 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z7252,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2978 121),Z7298,(R u65 Z22 65)⟩,⟨Z742,Z3841,Z742,Z742⟩,⟨Z1533,(R (R Z5424 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2272,Z6342,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z213 65),(R u64 Z3221 64),Z7648,(R u65 Z213 65)⟩,⟨(R u87 Z948 87),(R Z4322 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1734,(R Z5698 u102 102),Z1734,Z1734⟩,⟨(R Z2449 u112 112),Z6594,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z436,Z3488,Z436,Z436⟩,⟨(R u87 Z1163 87),(R (R Z4666 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1985,(R (R Z5846 u48 48) u112 112),Z1985,Z1985⟩,⟨Z2707,Z6886,Z2707,Z2707⟩⟩,⟨⟨Z638,Z3690,Z638,Z638⟩,⟨(R u92 Z1326 92),(R Z5134 u102 102),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7112,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z3026 121),Z7395,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z779 u14 14) u32 32),Z3880,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1569,Z5494,Z1569,Z1569⟩,⟨Z2319,Z6392,Z2319,Z2319⟩⟩,⟨⟨Z281,Z3323,Z7737,Z281⟩,⟨(R u68 Z1006 68),Z4408,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,(R (R Z5736 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2582,Z6654,Z2582,Z2582⟩⟩,⟨⟨Z514,Z3547,Z514,Z514⟩,⟨Z1198,Z4716,Z1198,Z1198⟩,⟨Z2018,Z5867,Z2018,Z2018⟩,⟨(R u53 Z2732 53),Z6928,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3727,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u92 Z1372 92),(R (R Z5177 u48 48) u112 112),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2180,Z6160,Z2180,Z2180⟩,⟨(R Z2907 u128 128),Z7165,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3086,Z7471,(R u4 Z148 4)⟩,⟨(R u65 Z843 65),(R (R Z4096 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,(R (R Z5566 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2356,Z6470,Z2356,Z2356⟩⟩,⟨⟨(R u4 Z340 4),Z3378,Z7771,(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4528 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1834 4),Z5784,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6719,Z2634,Z2634⟩⟩,⟨⟨Z546,Z3596,Z546,Z546⟩,⟨(R u96 Z1226 96),Z5013,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2066,Z5994,Z2066,Z2066⟩,⟨(R u117 Z2751 117),Z6978,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z707,Z3775,Z707,Z707⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5334,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2206,Z6226,Z2206,Z2206⟩,⟨(R u121 Z2930 121),Z7200,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 (R u117 Z3149 117) 121),Z7536,(R u68 Z165 68)⟩,⟨Z895,Z4184,Z895,Z895⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5668 u102 102),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2419,Z6550,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z378 68),Z3425,Z7806,(R u68 Z378 68)⟩,⟨Z1105,(R (R Z4622 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1931,(R (R Z5818 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2671,Z6791,Z2671,Z2671⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z3642,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1282,(R Z5076 u102 102),Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2784 117),Z7032,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z723,Z3799,Z723,Z723⟩,⟨Z1495,(R (R Z5397 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2234,Z6298,Z2234,Z2234⟩,⟨Z2946,Z7258,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2982 121),Z7334,(R u65 Z26 65)⟩,⟨Z747,Z3860,Z747,Z747⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5457 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6362,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨Z225,(R Z3260 u128 128),Z7661,Z225⟩,⟨(R u87 Z961 87),(R (R Z4344 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1746,(R Z5704 u102 102),Z1746,Z1746⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6612,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3495,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1169 87),(R (R Z4672 u48 48) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2000,(R (R Z5850 u48 48) u112 112),Z2000,Z2000⟩,⟨(R Z2716 u100 100),Z6901,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u78 Z679 78),Z3696,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1339,Z5148,Z1339,Z1339⟩,⟨Z2161,Z6122,Z2161,Z2161⟩,⟨Z2859,Z7128,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 Z3036 121),Z7428,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z783 u32 32) u48 48),Z3884,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1580 96),(R Z5528 u102 102),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2328,Z6410,Z2328,Z2328⟩⟩,⟨⟨(R Z306 u23 23),Z3337,Z7744,(R Z306 u23 23)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R Z4474 u102 102),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1805,(R (R Z5754 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2601,Z6673,Z2601,Z2601⟩⟩,⟨⟨Z519,Z3566,Z519,Z519⟩,⟨(R Z1208 u32 32),Z4731,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2024,Z5914,Z2024,Z2024⟩,⟨(R u117 Z2738 117),Z6937,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3733,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u92 Z1376 92),Z5187,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨(R Z2911 u128 128),Z7176,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u92 Z3093 92),Z7481,(R u4 Z152 4)⟩,⟨(R u65 Z854 65),Z4126,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u87 Z1596 87),(R (R Z5570 u48 48) u112 112),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u78 Z2381 78),Z6482,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u4 Z347 4),Z3385,Z7779,(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),Z4558,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z5789 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2647,Z6733,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z557 4),Z3606,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1242 57),(R (R Z5022 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6006,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u53 Z2755 53),Z6997,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z711,Z3782,Z711,Z711⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5362 u102 102),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2215,Z6246,Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z7229,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u64 Z3171 64),Z7549,(R u68 Z171 68)⟩,⟨Z908,Z4274,Z908,Z908⟩,⟨Z1680,(R Z5679 u102 102),Z1680,Z1680⟩,⟨(R Z2426 u48 48),Z6557,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3441,Z7827,(R u1 Z389 1)⟩,⟨Z1116,Z4642,Z1116,Z1116⟩,⟨Z1939,(R (R Z5822 u48 48) u112 112),Z1939,Z1939⟩,⟨Z2680,Z6823,Z2680,Z2680⟩⟩,⟨⟨Z619,Z3649,Z619,Z619⟩,⟨Z1296,Z5092,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z7043,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z729,Z3805,Z729,Z729⟩,⟨Z1499,(R (R Z5401 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R u57 Z2950 57),Z7263,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2955 57),Z7281,(R u1 Z12 1)⟩,⟨Z735,Z3829,Z735,Z735⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨Z2245,Z6322,Z2245,Z2245⟩⟩,⟨⟨(R u1 Z181 1),(R Z3206 u128 128),Z7594,(R u1 Z181 1)⟩,⟨Z916,Z4290,Z916,Z916⟩,⟨(R u65 Z1700 65),(R (R (R Z5689 u48 48) u102 102) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2442,Z6570,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z421 65),Z3469,Z7843,(R u65 Z421 65)⟩,⟨Z1125,(R (R Z4656 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1949,(R (R Z5839 u48 48) u112 112),Z1949,Z1949⟩,⟨Z2693,Z6840,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z628 78),Z3677,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1313,Z5105,Z1313,Z1313⟩,⟨Z2138,Z6082,Z2138,Z2138⟩,⟨(R u53 Z2820 53),Z7077,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3003 57),Z7359,(R u65 Z31 65)⟩,⟨Z752,Z3873,Z752,Z752⟩,⟨(R u78 Z1543 78),(R (R Z5481 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2299,Z6372,Z2299,Z2299⟩⟩,⟨⟨Z251,(R u64 Z3269 64),Z7675,Z251⟩,⟨(R u4 Z980 4),Z4364,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6630,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),Z3505,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1177 87),Z4690,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨(R u53 Z2724 53),Z6912,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3716,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1359,Z5170,Z1359,Z1359⟩,⟨Z2169,Z6140,Z2169,Z2169⟩,⟨Z2878,Z7141,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 Z3041 121),Z7448,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z790 96),Z4052,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1585 96),(R (R Z5544 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2344,Z6438,Z2344,Z2344⟩⟩,⟨⟨(R u87 Z321 87),Z3355,Z7751,(R u87 Z321 87)⟩,⟨(R u53 Z1032 53),(R Z4506 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1816 u100 100),(R (R Z5768 u48 48) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2609,Z6682,Z2609,Z2609⟩⟩,⟨⟨Z535,Z3578,Z535,Z535⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z4959 u48 48) u112 112),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u117 Z2743 117),Z6947,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3741,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u92 Z1424 92),Z5317,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2190,Z6196,Z2190,Z2190⟩,⟨(R u57 Z2920 57),Z7186,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3110 53) 57),Z7509,(R u4 Z157 4)⟩,⟨Z879,(R (R Z4162 u48 48) u112 112),Z879,Z879⟩,⟨(R u96 Z1634 96),Z5585,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2412,Z6538,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z365 68),Z3413,Z7787,(R u68 Z365 68)⟩,⟨Z1084,Z4570,Z1084,Z1084⟩,⟨(R u117 Z1909 117),(R (R Z5799 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2661,Z6754,Z2661,Z2661⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z3629,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u121 Z1270 121),(R (R Z5038 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2760 53),Z7012,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z716,Z3789,Z716,Z716⟩,⟨Z1453,(R (R Z5375 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7249,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2975 121),Z7290,(R u1 Z18 1)⟩,⟨Z739,Z3837,Z739,Z739⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5417,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2267 u48 48),Z6336,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3211,Z7643,(R u65 Z207 65)⟩,⟨Z941,Z4308,Z941,Z941⟩,⟨Z1723,(R Z5693 u102 102),Z1723,Z1723⟩,⟨Z2446,Z6585,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z428 65),Z3473,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1158 87),(R (R Z4662 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1982,(R (R Z5843 u48 48) u112 112),Z1982,Z1982⟩,⟨Z2699,Z6853,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z633 78),Z3684,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1319,Z5114,Z1319,Z1319⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7086,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z3013 57),Z7386,(R u4 (R u1 Z36 1) 4)⟩,⟨Z756,Z3877,Z756,Z756⟩,⟨Z1553,(R (R Z5491 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2313,Z6384,Z2313,Z2313⟩⟩,⟨⟨(R u78 Z262 78),Z3317,Z7733,(R u78 Z262 78)⟩,⟨(R u68 Z999 68),(R (R Z4396 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R (R Z5732 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2573,Z6642,Z2573,Z2573⟩⟩,⟨⟨Z490,Z3531,Z490,Z490⟩,⟨(R u87 Z1181 87),Z4704,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2012,Z5862,Z2012,Z2012⟩,⟨(R u53 Z2728 53),Z6917,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3722,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u92 Z1368 92),(R (R Z5174 u48 48) u112 112),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨Z2897,Z7156,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3060,Z7457,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z814 1),Z4088,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1589 96),(R (R Z5559 u48 48) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2348,Z6458,Z2348,Z2348⟩⟩,⟨⟨Z334,Z3373,Z7759,Z334⟩,⟨(R u117 Z1056 117),Z4520,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R (R Z5772 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2621,Z6702,Z2621,Z2621⟩⟩,⟨⟨Z543,Z3593,Z543,Z543⟩,⟨(R u96 Z1222 96),(R (R Z5005 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2052 u48 48),Z5982,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2748 117),Z6972,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z704 78),Z3756,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u92 Z1429 92),(R Z5328 u102 102),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2196,Z6214,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7197,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z3136 117) 121),Z7528,(R u68 Z161 68)⟩,⟨Z888,Z4174,Z888,Z888⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5662 u102 102),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2416,Z6545,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z372 68),Z3420,Z7792,(R u68 Z372 68)⟩,⟨Z1093,(R (R Z4594 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z5811,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z6787,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z587 68),Z3637,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1277 121),Z5042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6038,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2780 117),Z7025,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z720,Z3794,Z720,Z720⟩,⟨Z1472,(R (R Z5390 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2228,Z6286,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z7253,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2979 121),Z7303,(R u65 Z23 65)⟩,⟨Z743,Z3854,Z743,Z743⟩,⟨(R u78 Z1534 78),(R (R (R Z5447 u48 48) u102 102) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2278,Z6350,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z214 65),Z3237,Z7649,(R u65 Z214 65)⟩,⟨(R u87 Z954 87),Z4330,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1735,(R Z5699 u102 102),Z1735,Z1735⟩,⟨(R Z2450 u112 112),Z6602,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨(R u87 Z1165 87),(R (R Z4668 u48 48) u112 112),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1986,(R (R Z5847 u48 48) u112 112),Z1986,Z1986⟩,⟨Z2710,Z6889,Z2710,Z2710⟩⟩,⟨⟨Z639,Z3691,Z639,Z639⟩,⟨(R u92 Z1328 92),(R Z5137 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R u117 Z2846 117),Z7113,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3027 121),Z7401,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z780 u14 14) u48 48),Z3881,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1572,Z5502,Z1572,Z1572⟩,⟨Z2320,Z6394,Z2320,Z2320⟩⟩,⟨⟨(R Z302 u23 23),Z3325,Z7738,(R Z302 u23 23)⟩,⟨(R u68 Z1008 68),Z4412,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1791,(R (R Z5737 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2585,Z6658,Z2585,Z2585⟩⟩,⟨⟨Z515,Z3548,Z515,Z515⟩,⟨(R (R Z1203 u23 23) u32 32),Z4722,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2020,Z5868,Z2020,Z2020⟩,⟨(R u53 Z2735 53),Z6929,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3729,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u92 Z1373 92),Z5182,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2182,Z6162,Z2182,Z2182⟩,⟨Z2908,Z7167,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u92 Z3087 92),Z7476,(R u4 Z149 4)⟩,⟨(R u65 Z845 65),Z4104,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1593 87),(R (R Z5567 u48 48) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2365,Z6474,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z341 4),Z3380,Z7772,(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4540,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1836 4),Z5785,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6721,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z548 4),Z3601,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1228 96),(R (R Z5014 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5998,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u117 Z2752 117),Z6979,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z708,Z3776,Z708,Z708⟩,⟨(R u92 Z1435 92),Z5339,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2207,Z6234,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7205,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3158,Z7537,(R u68 Z166 68)⟩,⟨Z897,Z4254,Z897,Z897⟩,⟨Z1659,(R Z5671 u102 102),Z1659,Z1659⟩,⟨Z2420,Z6552,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z379 68),Z3427,Z7812,(R u68 Z379 68)⟩,⟨Z1108,(R (R Z4623 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1933,(R (R Z5819 u48 48) u112 112),Z1933,Z1933⟩,⟨Z2673,Z6797,Z2673,Z2673⟩⟩,⟨⟨Z599,Z3644,Z599,Z599⟩,⟨Z1288,(R (R Z5081 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z7034,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z724,Z3800,Z724,Z724⟩,⟨Z1496,(R (R Z5398 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2235,Z6302,Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z7260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2999,Z7337,(R u65 Z27 65)⟩,⟨Z748,Z3861,Z748,Z748⟩,⟨(R u96 Z1539 96),(R (R Z5466 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2292 u100 100),Z6364,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨Z228,(R Z3261 u128 128),Z7665,Z228⟩,⟨Z967,Z4350,Z967,Z967⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5706 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6614,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3498,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1172 87),Z4674,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2001,(R (R Z5851 u48 48) u112 112),Z2001,Z2001⟩,⟨(R Z2717 u100 100),Z6902,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u78 Z680 78),Z3707,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1341,(R (R Z5150 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2163,Z6129,Z2163,Z2163⟩,⟨Z2865,Z7129,Z2865,Z2865⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z3037 121),Z7430,Z88⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3885,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5530 u102 102),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2330,Z6418,Z2330,Z2330⟩⟩,⟨⟨Z309,Z3341,Z7745,Z309⟩,⟨(R u68 Z1015 68),(R Z4482 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,Z5755,Z1808,Z1808⟩,⟨Z2602,Z6674,Z2602,Z2602⟩⟩,⟨⟨Z525,Z3568,Z525,Z525⟩,⟨(R u96 (R u87 Z1210 87) 96),Z4732,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2025,Z5954,Z2025,Z2025⟩,⟨(R u117 Z2739 117),Z6941,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3735,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u92 Z1377 92),Z5189,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2186,Z6182,Z2186,Z2186⟩,⟨(R u57 Z2916 57),Z7178,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u92 Z3094 92),Z7483,(R u4 Z153 4)⟩,⟨Z859,Z4134,Z859,Z859⟩,⟨(R u87 Z1597 87),(R (R Z5571 u48 48) u112 112),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u78 Z2384 78),Z6484,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z351 4),Z3386,Z7780,(R u4 Z351 4)⟩,⟨Z1076,(R (R Z4562 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z5794,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2648,Z6736,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z561 4),Z3609,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1244 57),Z5023,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6010,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u53 Z2756 53),Z6998,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z712,Z3783,Z712,Z712⟩,⟨(R u92 Z1444 92),(R (R Z5366 u48 48) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2216,Z6253,Z2216,Z2216⟩,⟨(R u121 Z2935 121),Z7232,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R u64 Z3174 64),Z7554,(R (R u68 Z174 68) u100 100)⟩,⟨Z911,Z4276,Z911,Z911⟩,⟨(R u65 Z1689 65),(R (R (R Z5680 u48 48) u102 102) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6558,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z392 1),Z3445,Z7834,(R u1 Z392 1)⟩,⟨Z1118,Z4646,Z1118,Z1118⟩,⟨Z1942,Z5823,Z1942,Z1942⟩,⟨Z2689,Z6825,Z2689,Z2689⟩⟩,⟨⟨(R Z620 u14 14),Z3651,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1305,(R (R Z5095 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z6066,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z7048,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z730,Z3806,Z730,Z730⟩,⟨Z1500,(R (R Z5402 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2239,Z6312,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z7268,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44618 ok44618)
