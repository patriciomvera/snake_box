import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33023 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424565) (lf 5534689832924518449166) (lf 90119)) (node (lf 8486322021408760414342) (lf 1035940073541779532) (lf 990888681219489840) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 7527091336166825705524) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 9150612001129799385178) (lf 909411) (lf 909411))) (node (node (lf 1384593) (lf 3391835) (lf 7305793436785970806798) (lf 1384593)) (node (lf 11879686313) (lf 1144034161180262490) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 9372062981116543303732) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 124804099932174) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 3473791) (lf 7305703369191469744150) (lf 10403094675)) (node (lf 100617327796375) (lf 8855274919476792344620) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 9298113878533520130106) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 1022418281489170468) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832279693) (lf 16644087928) (lf 101160975794208) (lf 14832279693)) (node (lf 1556664) (lf 12482887738) (lf 1556664) (lf 1556664)) (node (lf 107598678076773038304280644) (lf 1117009263874179150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140203773386943) (lf 124807858028614) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3473723) (lf 8117243010447808053262) (lf 1335431)) (node (lf 12416524455) (lf 119855693643854) (lf 8117450202418946539582) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 8855274923874838855732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 9372026978707803340900) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3408231) (lf 891794094777696276) (lf 11476787339)) (node (lf 12550856883) (lf 1144040758250029158) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206597) (lf 9298077847537477845046) (lf 134705007206597) (lf 134705007206597)) (node (lf 958515) (lf 124804502585364) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 837764092583575559) (lf 8117423158830949711894) (lf 12147925139)) (node (lf 12416639157) (lf 8855392013067104190508) (lf 12416639157) (lf 12416639157)) (node (lf 1810651) (lf 9150666026733141884986) (lf 1810651) (lf 1810651)) (node (lf 16577781975) (lf 1022431475763118118) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858209) (lf 1080962874132037637) (lf 891820483057057824) (lf 6375858209)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1117019159478976590) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 6789041407241773760524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3375437) (lf 828740400520101902) (lf 1351813)) (node (lf 837764100167843978) (lf 981901276059746388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 1116991671688085556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 124807858315334) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758734477) (lf 3285391) (lf 1044916484390453268) (lf 13758734477)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 9150566945342316298294) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 990874388038123542) (lf 2023603) (lf 2023603))) (node (node (lf 963853893275631750) (lf 12080701492) (lf 84666422132762) (lf 963853893275631750)) (node (lf 1531963) (lf 9298194935630231552044) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 8486457149184428113996) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 124806918504504) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11208532131) (lf 1035927978779656246) (lf 7010510435711887654948) (lf 11208532131)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 9298185950421209350228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 7010438364923710062604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3424597) (lf 8117360104038119899150) (lf 335889)) (node (lf 97318390243469) (lf 981902375571374166) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 8486484157588052852788) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735143) (lf 1022431474018287628) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 3449251) (lf 82467398877206) (lf 3288604689)) (node (lf 34638307680295) (lf 9150395803058917769260) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 8043699252721969889338) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 124805575901216) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 14362001413) (lf 828752495148040224) (lf 12416393367)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1818844) (lf 8486529206778466173004) (lf 1818844) (lf 1818844)) (node (lf 8389566557) (lf 120952923586620) (lf 8389566557) (lf 8389566557))) (node (node (lf 125906229502117) (lf 1026922978548154426) (lf 6789194543922755797030) (lf 125906229502117)) (node (lf 5436416069) (lf 126459138850916) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 9371927891819419615318) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 7674584201973245181964) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 8117234003248553295886) (lf 286731)) (node (lf 2751782949) (lf 1117004866700378188) (lf 882806687940509752) (lf 2751782949)) (node (lf 13758980235) (lf 8043600170231632674868) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 9298194960918998990938) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 3539291) (lf 8560181040999756775438) (lf 1646761)) (node (lf 132503030833297) (lf 1080989263955099748) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369429) (lf 7896044233139708969014) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 1022407285298987028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 3277185) (lf 8191183113528157863958) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 9298122885732774887482) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800663) (lf 1130511269615927332) (lf 8523800663) (lf 8523800663))) (node (node (lf 14765211788) (lf 16912539772) (lf 104457765879840) (lf 14765211788)) (node (lf 1597507) (lf 125356808634426) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 1080981565829988430) (lf 134705812644037) (lf 134705812644037)) (node (lf 1148555359906676926) (lf 124808529117264) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6493947546356924235790) (lf 1597579)) (node (lf 15637749925) (lf 125353386082382) (lf 990896377800884286) (lf 15637749925)) (node (lf 114912724082885) (lf 918833285265195060) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 9150666050922397696102) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 738671706776043540) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1144046255204073479) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 1026920777310126134) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 124804636344342) (lf 811091) (lf 811091))) (node (node (lf 14295441557) (lf 954857687928700972) (lf 891795195497594902) (lf 14295441557)) (node (lf 12416639145) (lf 8043744281021662281772) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 9372062984415078187066) (lf 14832804045) (lf 14832804045)) (node (lf 8121147497) (lf 96763667513392) (lf 8121147497) (lf 8121147497))) (node (node (lf 4228079631) (lf 1144013269854748679) (lf 1044942872669356064) (lf 4228079631)) (node (lf 97926681079912863791333380) (lf 14362001486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 1135039055815114830) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227913) (lf 7305550241306580729868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3359055) (lf 891790796242812942) (lf 188423)) (node (lf 24741897609229) (lf 1035944471454072916) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 8043735278220454035508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 1022401787203895308) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174434898054) (lf 3482023) (lf 6789095455934860443670) (lf 79174434898054)) (node (lf 134702591025317) (lf 131952938975276) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 9298185933928534933558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 124804904779802) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 12482723845) (lf 936833390257373210) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9372062976718496792620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604059) (lf 9371900864724097204300) (lf 8523604059) (lf 8523604059)) (node (lf 136905708339384) (lf 107758783856700) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013854883) (lf 1080963975187660854) (lf 8560081973902582349860) (lf 12013854883)) (node (lf 127008023060679) (lf 125358687682646) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 9298194957620464107604) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162391) (lf 747674506507845644) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3408215) (lf 882783596854083598) (lf 598057)) (node (lf 1062946280693907620) (lf 1080981567373705302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 9371927873127721943092) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1022401787338113038) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 3219847) (lf 936831191234117654) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 819749695416352812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495359512) (lf 9298077849736501100602) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114405) (lf 6644269088) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 14630821978) (lf 792724797103849504) (lf 6107389979)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 9371972922318135263308) (lf 1859683) (lf 1859683)) (node (lf 8389369917) (lf 1022424880303865918) (lf 8389369917) (lf 8389369917))) (node (node (lf 8412526040113556504708) (lf 1116994970222804997) (lf 1044926379994873894) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 139653278580836) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 9371972927815693402198) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 792710506137124876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3211577) (lf 6493929531958414721038) (lf 548899)) (node (lf 3288670245) (lf 1144026463994478597) (lf 936856480001851452) (lf 3288670245)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 9372026973210245202010) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3514795) (lf 8560289127390813863950) (lf 1812045835)) (node (lf 1466419) (lf 1135032459483644004) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9297996782744185028662) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 1022418280415428628) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 136348502523909) (lf 936831191234347030) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 9150566947541339553850) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986667575) (lf 1044959919126413348) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 819754097288069172) (lf 120952453562400) (lf 2214813711)) (node (lf 14161584323) (lf 138550948364346) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 1080983764853276750) (lf 134705543946405) (lf 134705543946405)) (node (lf 8523817073) (lf 124809468690520) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7231817309306648477710) (lf 7158066364012550996100)) (node (lf 1400875) (lf 131950455947342) (lf 1044942872669519940) (lf 1400875)) (node (lf 114912724033677) (lf 8486421107193269551156) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 9372063008604333998182) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 990873288056471572) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 1144052852273938439) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653250196) (lf 8412670160794827784246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023669) (lf 82470016352278) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1116987274514333740) (lf 990874387568328726) (lf 1237015)) (node (lf 136901614297241) (lf 9371909854331165917228) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 1035940071326990412) (lf 1810637) (lf 1810637)) (node (lf 8121131065) (lf 1022431476434206768) (lf 8121131065) (lf 8121131065))) (node (node (lf 6375530511) (lf 100064484245558) (lf 1044943972181000224) (lf 6375530511)) (node (lf 125907840311491) (lf 16643981390) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 8855401042256591503444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 666609712812425228) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3490127) (lf 999877188910317582) (lf 1237127)) (node (lf 33538393350157) (lf 1117009263874179077) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 9298113875234985246772) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 1022413881831981068) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 3424627) (lf 7305604289999667413014) (lf 1187857)) (node (lf 1098979476296319140) (lf 6715425585324827770924) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 9371981917422762115126) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 84669039607834) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 13691297868) (lf 828746997858500634) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 112162266251316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604047) (lf 9150548943038434689100) (lf 8523604047) (lf 8523604047)) (node (lf 1040507) (lf 124807857881148) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 1135007170716205110) (lf 882795691481989156) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 138552827412566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 9372026969911710318676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211553) (lf 855760899175350284) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253511) (lf 3539287) (lf 999877188910546958) (lf 1253511)) (node (lf 1062946280693858444) (lf 1026940568519524357) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 9298185932829023305780) (lf 6107619411) (lf 6107619411)) (node (lf 7584211049) (lf 1022413881966198798) (lf 7584211049) (lf 7584211049))) (node (node (lf 14027202705) (lf 3441021) (lf 1044917583901622294) (lf 14027202705)) (node (lf 101717107957927) (lf 8486322023603420708908) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1080966172667134010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549845) (lf 124807857881120) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698111123) (lf 15301927012) (lf 91265370996768) (lf 14698111123)) (node (lf 8523341879) (lf 119858981978166) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 9150666036628746534988) (lf 811043) (lf 811043)) (node (lf 139105000128732) (lf 1044959920871243838) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10846928731713944436742) (lf 112159246368844) (lf 8560118009296671146032) (lf 10846928731713944436742)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 9371981935014948159574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440941) (lf 76971720015884) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 7231799294908138962958) (lf 1335429)) (node (lf 7046832169) (lf 116557158711374) (lf 1044949469739221052) (lf 7046832169)) (node (lf 51132727140365) (lf 7822257255745224917044) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 9150621013826612281444) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3457381) (lf 675621313871790100) (lf 10403029131)) (node (lf 12282405043) (lf 1117019160485757030) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 8043699250522946633782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085497268139327664) (lf 1022421578950361108) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10182836929063844724740) (lf 810742499852582956) (lf 1044917583901851670) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1080958476085739564) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1567320846287667276) (lf 9150611983537613340730) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 16712130743) (lf 124805710315558) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128791) (lf 954862086109429812) (lf 891817184522125344) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 117661435084876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1080989262411497550) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 211114689233008) (lf 5534662810227242549260) (lf 211114689233008) (lf 211114689233008)))) (node (node (node (lf 303109) (lf 3211591) (lf 8117261024846317568014) (lf 303109)) (node (lf 12550774955) (lf 138547525812302) (lf 1044949469739286608) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 9371864822732938641460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 9372081028500401651824) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 3441003) (lf 7674728321559367811092) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 102266124582956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 8486466144289054965814) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 1022425977131155478) (lf 2007219) (lf 2007219))) (node (node (lf 118207768879251) (lf 1144008872278605868) (lf 8560280124589605617686) (lf 118207768879251)) (node (lf 136901614280857) (lf 9298140892434703007788) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353237) (lf 1144026463994495052) (lf 16980353237) (lf 16980353237)) (node (lf 8120901689) (lf 124806918275128) (lf 8120901689) (lf 8120901689))) (node (node (lf 2617548835) (lf 981884783251111990) (lf 122052099637280) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 119860995244116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 9298140914424935563348) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 6124994649384040972300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204805) (lf 3260753) (lf 747675607495917582) (lf 204805)) (node (lf 90673421238057828838834188) (lf 1135023663390621780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226405969936) (lf 9150548929844295155764) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1022421578413490188) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 3252619) (lf 8191048005539336503318) (lf 5435957263)) (node (lf 1098979476296204436) (lf 7896017206044386557996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108007568553951382) (lf 9372080996614564446262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 1022431474957811738) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825475609) (lf 1105998) (lf 7305766421785276301338) (lf 3825475609)) (node (lf 1126004372998013082) (lf 119858847760436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790294) (lf 8855419052257054507084) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089211) (lf 138002668585020) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 102263507501114) (lf 8117450188125295378468) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 131956025983066) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 8412697199984778100822) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359011) (lf 990868890009731084) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1253509) (lf 3277145) (lf 7674701296663068655630) (lf 1253509)) (node (lf 1369155862660481064) (lf 1117012562409111557) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14295916691) (lf 9298194940028278063156) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 1022421578547707918) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812111379) (lf 3359103) (lf 738672808166719510) (lf 1812111379)) (node (lf 135802505339063) (lf 7822257251347178405932) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 8043735281518988918842) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443416757) (lf 124809468690464) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983751221386) (lf 16107044869) (lf 936845484885409824) (lf 981886983751221386)) (node (lf 140200551866551) (lf 136351656640566) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 9372062994310682837068) (lf 1859747) (lf 1859747)) (node (lf 8523735103) (lf 990899678416175172) (lf 8523735103) (lf 8523735103))) (node (node (lf 10847144912192639614982) (lf 981896877879017548) (lf 1044931877553012784) (lf 10847144912192639614982)) (node (lf 1044949476249747652) (lf 138555109113976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 893027) (lf 9298276023513268551766) (lf 893027) (lf 893027)) (node (lf 3260721) (lf 8560181039900245147660) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 5682263785514463297550) (lf 155655)) (node (lf 1035927981128999046) (lf 1080976069681348684) (lf 101160975827000) (lf 1035927981128999046)) (node (lf 6107521035) (lf 819754093462863924) (lf 6107521035) (lf 6107521035)) (node (lf 1007727) (lf 9371972930014716657754) (lf 1007727) (lf 1007727))) (node (node (lf 1646737) (lf 3440987) (lf 8117450176030667472910) (lf 1646737)) (node (lf 132503030833321) (lf 1035953267681312868) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 9372080995515052818484) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 1044959917650018318) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 3506559) (lf 792716003695263766) (lf 12013707411)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 9371900854828492554298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147479) (lf 90166597746724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10335977612) (lf 16644104312) (lf 990893079265738784) (lf 10335977612)) (node (lf 1556656) (lf 116560715481146) (lf 1556656) (lf 1556656)) (node (lf 107598678076773038304280612) (lf 1135023662652096590) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1148555360443678942) (lf 1022438074980466758) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8191029986742780477454) (lf 1597575)) (node (lf 15637749927) (lf 119855827861582) (lf 8191246185913173721150) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 9150422829054728552500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 9298276031209849946212) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 3424615) (lf 936830091722489876) (lf 13624270987)) (node (lf 12282388643) (lf 1117024657037197317) (lf 12282388643) (lf 12282388643)) (node (lf 134705007206549) (lf 9371864823832450269238) (lf 134705007206549) (lf 134705007206549)) (node (lf 974947) (lf 1022438071625023508) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 837764097751072812) (lf 8191210135125922136086) (lf 14295408787)) (node (lf 101717107974313) (lf 9150539918246993887276) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832853205) (lf 9298239979323086733370) (lf 14832853205) (lf 14832853205)) (node (lf 16577781943) (lf 124805710544934) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127759) (lf 1116991671687872517) (lf 936856480001851424) (lf 1812127759)) (node (lf 55531042054213) (lf 138552156323916) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1135033558256894030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 639588116927201292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3440973) (lf 78069352366094) (lf 1613957)) (node (lf 1417261) (lf 1026937269984591877) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 1135006070466002996) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 1022395190134030348) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 8560280123490093989908) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 119858310889516) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9298140897932261146678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1022438071759241238) (lf 2056419) (lf 2056419))) (node (node (lf 7896026202252887867526) (lf 12214255621) (lf 855768595756744730) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 9371981911925203976236) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 8855392030659290234956) (lf 6376087639) (lf 6376087639)) (node (lf 136905708437736) (lf 1044959920468590648) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11476967587) (lf 1035927978913873974) (lf 6789194542823244169252) (lf 11476967587)) (node (lf 56630687899719) (lf 138552693194836) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 9371972926716181774420) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 7231799293808627335180) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3473749) (lf 828740400788733966) (lf 598033)) (node (lf 130304007577765) (lf 1026938369496236037) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 8855419039062914973748) (lf 16174948553) (lf 16174948553)) (node (lf 7449927759) (lf 124803965714444) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 3473785) (lf 855766396733489174) (lf 5436088337)) (node (lf 30239992635415) (lf 9371756731943835041836) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 8412634134196832010298) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564533) (lf 124805710135328) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 14362386518) (lf 90163980304416) (lf 12416393365)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899970256) (lf 8855464088253328293964) (lf 14899970256) (lf 14899970256)) (node (lf 8389566525) (lf 122052435230780) (lf 8389566525) (lf 8389566525))) (node (node (lf 6641602578041397330052) (lf 1026922978682372154) (lf 8560081975002093977638) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 131956697071716) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 8486529212276024311894) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 738667310608580620) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 5682272792713718054926) (lf 548875)) (node (lf 3288670247) (lf 1117004866834595916) (lf 8117450199120411656248) (lf 3288670247)) (node (lf 14698504387) (lf 8412535051706494795828) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 9371981937213971415130) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 3244381) (lf 999877188910776334) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 1117018059967332357) (lf 16174686377) (lf 16174686377)) (node (lf 51132995625029) (lf 8043618185729653817398) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057660081) (lf 1130493676355878932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 3309953) (lf 855766396733718550) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 9371909862027747311674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 1022425978070679588) (lf 8523800631) (lf 8523800631))) (node (node (lf 120956615032972) (lf 17046683653) (lf 107756703416352) (lf 120956615032972)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 1117010363385823310) (lf 134705812644005) (lf 134705812644005)) (node (lf 9408965512754617893054) (lf 1044959922079203408) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3547567) (lf 6789095451536813932558) (lf 1335443)) (node (lf 12416589993) (lf 126452763508814) (lf 7674737355146901635140) (lf 12416589993)) (node (lf 114912724082829) (lf 7896125296833490157620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 9298240003512342544486) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3211625) (lf 7231862348601457147924) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1144046255808168048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 1116992771199713334) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811059) (lf 1022407285433204758) (lf 811059) (lf 811059))) (node (node (lf 117110136316053) (lf 954857688062918700) (lf 8191246163922941165590) (lf 117110136316053)) (node (lf 12416639129) (lf 8486466138791496826924) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 9372080998813587701818) (lf 16980353237) (lf 16980353237)) (node (lf 8121147481) (lf 124806381404208) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375563279) (lf 1144013270459334708) (lf 936857579513495584) (lf 6375563279)) (node (lf 97926681115941660810297348) (lf 14630469710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1144046255204073550) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260681) (lf 7674485122781442850828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3408207) (lf 936826793187606542) (lf 319495)) (node (lf 33538124898317) (lf 1035944471588290644) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 8412670159695316156468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 124803965255692) (lf 16175177901) (lf 16175177901))) (node (node (lf 79174434898054) (lf 3506545) (lf 693636810013884438) (lf 79174434898054)) (node (lf 134702591025301) (lf 136350985551916) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 9371972910223507357750) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 1022408385213284378) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 12483338298) (lf 84668301180954) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 9372080991117006307372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 8043744298613848326220) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905574121656) (lf 124807723647036) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12013887651) (lf 1116992772072472630) (lf 828752495416639524) (lf 12013887651)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 9371981933915436531796) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211543) (lf 792710503452639244) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 891790796243042318) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 1117010364392734806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 8486529193584326639668) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 124804099473422) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 3375485) (lf 82469277925398) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 7822239236948668891180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601361141784) (lf 9371864826031473524794) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712114389) (lf 15234203680) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738707987) (lf 14630838362) (lf 828753594659684384) (lf 50031738707987)) (node (lf 4228341815) (lf 12214452278) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 8855473095452583051340) (lf 827491) (lf 827491)) (node (lf 114852565098911132447113276) (lf 1022431477373730878) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855876) (lf 1116994971095728186) (lf 7305766428382346068006) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 131956831289446) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 8855473100950141190230) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 7231952416195958210572) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 6789077437138304417806) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144026464464650316) (lf 107758045659196) (lf 3825541157)) (node (lf 51132458688581) (lf 9371765743541136310324) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 9298276025712291807322) (lf 1941731) (lf 1941731))) (node (node (lf 2885787659) (lf 3375461) (lf 5682272796012252938260) (lf 2885787659)) (node (lf 3691421747) (lf 1144039658604183652) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9371783759039157452854) (lf 51132995510293) (lf 51132995510293)) (node (lf 8892402629997261095088) (lf 81370504724500) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 139647037456389) (lf 82469278154774) (lf 1220629)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 9298140900131284402234) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114800375) (lf 1022413883576811558) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128795) (lf 837768495797583924) (lf 122052099407904) (lf 4228128795)) (node (lf 13624729795) (lf 139650460008506) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1117012562409111630) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8389599345) (lf 127558583386200) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1089541) (lf 3293509) (lf 7305604285601620901902) (lf 1089541)) (node (lf 3020251171) (lf 136348368306254) (lf 8560280149878373056580) (lf 3020251171)) (node (lf 130306155323533) (lf 8855355988668131672116) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 9372081023002843512934) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 7231979442191768993812) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 1144052852877934716) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 9150539923744552026166) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 124804636573718) (lf 2056437) (lf 2056437))) (node (node (lf 3691175955) (lf 1116987274648551468) (lf 999881586957287446) (lf 3691175955)) (node (lf 12416622761) (lf 8412697176895033917484) (lf 12416622761) (lf 12416622761)) (node (lf 2072797) (lf 1080976068271784012) (lf 2072797) (lf 2072797)) (node (lf 66528305946681) (lf 124806381633584) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551960982613441822734) (lf 100064618463286) (lf 114355115524128) (lf 10551960982613441822734)) (node (lf 125907840344261) (lf 16912449614) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 9298122900026426048596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 7231790286609372577804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3178833) (lf 1044913185855111182) (lf 1368199)) (node (lf 33538124849165) (lf 1117009264746889300) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396576851988690042896) (lf 9371900851529957670964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 1022418279878557708) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 3473779) (lf 7674539171474529533974) (lf 1140973581)) (node (lf 1098979476296319124) (lf 6862999537914772619308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 9372026953419035902006) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 124804905009178) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 13691314252) (lf 855768595756974106) (lf 2214797333)) (node (lf 105015911211163) (lf 12080234548) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 9298122895628379537484) (lf 14967070935) (lf 14967070935)) (node (lf 1007707) (lf 138001997414460) (lf 1007707) (lf 1007707))) (node (node (lf 55528894341157) (lf 1144014369836744758) (lf 90165859549220) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 139652339056726) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404901) (lf 9298276022413756923988) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244321) (lf 882782497342226444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384583) (lf 3178841) (lf 1044913185855340558) (lf 1384583)) (node (lf 1450033) (lf 1026940570868416602) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9371972909123995729972) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 78071969841166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845489248256140) (lf 3473789) (lf 6789140491931134230550) (lf 936845489248256140)) (node (lf 101717107957911) (lf 9150404810258172526636) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1116994970222968890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 124808529051680) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627467) (lf 15435874309) (lf 990883183660941344) (lf 12550627467)) (node (lf 12819325111) (lf 125356540198966) (lf 12819325111) (lf 12819325111)) (node (lf 1876195) (lf 9298239989218691383372) (lf 1876195) (lf 1876195)) (node (lf 139105000063196) (lf 1022425980218163268) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10847144904496058220550) (lf 954875280114745420) (lf 936845484885508144) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 136355548954736) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 9150666042126304673878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457325) (lf 8560172032700990390284) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 7305586271203111387150) (lf 1597573)) (node (lf 7046897705) (lf 116557292929102) (lf 120952453791804) (lf 7046897705)) (node (lf 51132458639373) (lf 7896044232040197341236) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 9298194966416557129828) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3506533) (lf 8117243013746342936596) (lf 11476770955)) (node (lf 12550840499) (lf 1135033558861054054) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400518164) (lf 8486421108292781178934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974965) (lf 1022424877485293588) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 810742499986800684) (lf 7231979443291280621590) (lf 10182981044251920580612)) (node (lf 94300641405253634983526424) (lf 1116987273641574444) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853205) (lf 9298185936127558189114) (lf 14832853205) (lf 14832853205)) (node (lf 17114783975) (lf 137999849848870) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612439) (lf 1026919677798285317) (lf 936853181466918944) (lf 6375612439)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1117018059967332430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 639588115048153100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3260743) (lf 8191048001141289992206) (lf 565253)) (node (lf 11611234443) (lf 139647037456462) (lf 1044956066809086040) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 954862082686828596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 9372081032898448162936) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472331) (lf 3457387) (lf 8117450179329202356244) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65427317923927) (lf 9298122883533751631926) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056439) (lf 1022431474689376278) (lf 2056439) (lf 2056439))) (node (node (lf 118209782161559) (lf 1144008872412823596) (lf 8560289131788860375062) (lf 118209782161559)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 7896161338824648720460) (lf 16980353229) (lf 16980353229)) (node (lf 66527500640313) (lf 138001057808440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885984291) (lf 981884783385329718) (lf 999920069864292384) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 125358553464916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 8486529211176512684116) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326221) (lf 6493929530858903093260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335877) (lf 3342673) (lf 7010510423617259749390) (lf 335877)) (node (lf 90673421238059478307602444) (lf 1144030862511161428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 9298122882434240004148) (lf 14027432137) (lf 14027432137)) (node (lf 7584211047) (lf 1022424876948422668) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 3375481) (lf 738672804677025814) (lf 2214731789)) (node (lf 1499191) (lf 8043591158634331406380) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 918836583800078394) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 124804905238554) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 14227767301) (lf 891797394520850458) (lf 5972959257)) (node (lf 1126002723126591642) (lf 125356405981236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967087313) (lf 9150566957436944203852) (lf 14967087313) (lf 14967087313)) (node (lf 2056411) (lf 6644498492) (lf 2056411) (lf 2056411))) (node (node (lf 99517413499043) (lf 102263641718842) (lf 8560172045895129923620) (lf 99517413499043)) (node (lf 5436416071) (lf 136354072559706) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 8855419057754612645974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 1044912086343483404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3293529) (lf 8117423154432903200782) (lf 1384581)) (node (lf 1369155862660481040) (lf 1117012563415990362) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14698602707) (lf 9371981916323250487348) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 1022424877082640398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 3383707) (lf 747680005542428694) (lf 3422724115)) (node (lf 101717107859607) (lf 7896044227642150830124) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 8412670162993851039802) (lf 122610379350171) (lf 122610379350171)) (node (lf 9298276040562678857908) (lf 127558583386144) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10403094669) (lf 16107217008) (lf 990888681219162144) (lf 10403094669)) (node (lf 139650796044470) (lf 138550679928886) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 9372081008709192351820) (lf 1876069) (lf 1876069)) (node (lf 8523604031) (lf 1022439174357893188) (lf 8523604031) (lf 8523604031))) (node (node (lf 127005875298467) (lf 981896878013235276) (lf 8117450194722365145136) (lf 127005875298467)) (node (lf 1663051) (lf 139654620758136) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 9372062999808240975958) (lf 1007725) (lf 1007725)) (node (lf 3309873) (lf 990868890010189836) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 666610812324053006) (lf 548871)) (node (lf 1035927981061849222) (lf 1080976069815566412) (lf 990893079265771576) (lf 1035927981061849222)) (node (lf 13758980291) (lf 7822239241346715402292) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 8855473103149164445786) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3473755) (lf 8560172033800502018062) (lf 1384601)) (node (lf 11879686289) (lf 1080989262411497477) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 7527109351664846848054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 1022399588717477908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 3539327) (lf 8117360108436166410262) (lf 14161191059)) (node (lf 135801968320663) (lf 9371783753541599313964) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 8855401027962940342330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147447) (lf 124805576097828) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956615032972) (lf 16912449541) (lf 999900278654697504) (lf 120956615032972)) (node (lf 12752191664) (lf 117660227125306) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076771388835266596) (lf 1144030862041055310) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1148555360443678910) (lf 1022439174492110918) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8559964868217642598414) (lf 1204363)) (node (lf 11879653541) (lf 125351037091845) (lf 8191291221909447508030) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 9297996781644673400884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 9372063007504822370404) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 3457383) (lf 81369766297620) (lf 11476885643)) (node (lf 12282388627) (lf 1117024657037197319) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 954863182198456374) (lf 134704470204565) (lf 134704470204565)) (node (lf 974931) (lf 1044959918052671508) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 918828890909671468) (lf 882787996242837526) (lf 117110136283283)) (node (lf 101717107974297) (lf 9298113870836938735660) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 9372026955618059157562) (lf 14832853197) (lf 14832853197)) (node (lf 16577650871) (lf 1022438072832983078) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228079639) (lf 1116991672695062580) (lf 107758045659168) (lf 4228079639)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1144040757645852750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 7010402336126691033100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3457357) (lf 855761998686978062) (lf 1105927)) (node (lf 33538393350187) (lf 1026937272199315540) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523106831) (lf 1144013269854961716) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 1022398488668962828) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3408241) (lf 693636808134836246) (lf 1171471)) (node (lf 99517816152213) (lf 125355869110316) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 9371927874227233570870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 1022439171270885398) (lf 2056403) (lf 2056403))) (node (node (lf 963870386017198214) (lf 12214902838) (lf 882790193923620890) (lf 963870386017198214)) (node (lf 33539064487979) (lf 9372026947921477763116) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825364451407) (lf 9150539935839179931724) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933496) (lf 104460248924220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013838499) (lf 1080963973643681797) (lf 792723698397610020) (lf 12013838499)) (node (lf 56630687948871) (lf 139652204838996) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 8855473099850629562452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293461) (lf 675616915825278988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3490133) (lf 8191183109130111352846) (lf 335897)) (node (lf 130304007577741) (lf 1026938371845161046) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948497) (lf 9150566944242804670516) (lf 16174948497) (lf 16174948497)) (node (lf 8523735119) (lf 1044959917515800588) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 3506553) (lf 882787994900365334) (lf 5436219409)) (node (lf 65425170161703) (lf 6863008545114027376684) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691760790363645214744) (lf 8855355991966666555450) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852433461) (lf 124806381305888) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640532) (lf 14362402902) (lf 882795691481792544) (lf 101165338640532)) (node (lf 68723570810925) (lf 139650057355316) (lf 68723570810925) (lf 68723570810925)) (node (lf 1818832) (lf 9150611993433217990732) (lf 1818832) (lf 1818832)) (node (lf 8389501021) (lf 127550328954940) (lf 8389501021) (lf 8389501021))) (node (node (lf 8412490009117514285188) (lf 1080966174076698682) (lf 8560118003799113007142) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 136354743648356) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 9150611998930776129622) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 747674509863337996) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 675618011578810382) (lf 286739)) (node (lf 3825541159) (lf 1135019265209892940) (lf 999900278654959672) (lf 3825541159)) (node (lf 14698504331) (lf 8486322028001467220020) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 9150666044325327929434) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3342685) (lf 8191345238716696985614) (lf 1138699)) (node (lf 16174686353) (lf 1117018060974129252) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076869) (lf 8412553067204515938358) (lf 51133264076869) (lf 51133264076869)) (node (lf 132506789224625) (lf 1022408384810631188) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 3342721) (lf 882787994900594710) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8486421102795223040044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 8412697184591615311930) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 1022431475628900388) (lf 7986798679) (lf 7986798679))) (node (node (lf 14765162636) (lf 17046741118) (lf 114354578489376) (lf 14765162636)) (node (lf 13356277955) (lf 131953878499386) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1135024762163740750) (lf 128108474179749) (lf 128108474179749)) (node (lf 8523849849) (lf 120952923586648) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1597587) (lf 3195205) (lf 693632411967373326) (lf 1597587)) (node (lf 15637815465) (lf 126452897726542) (lf 8560181070686570725444) (lf 15637815465)) (node (lf 121510062301381) (lf 8043699249423435006004) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 9372026979807314968678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217707533) (lf 3228009) (lf 882786895388966932) (lf 42334217707533)) (node (lf 1482805) (lf 1144050653854679160) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 1135007169977630774) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 679987) (lf 1022408384944848918) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 1026915281966759980) (lf 8560181045397803286550) (lf 14295670933)) (node (lf 16711622839) (lf 9150548925446248644652) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 954875276826361932) (lf 1810645) (lf 1810645)) (node (lf 66528440295481) (lf 1022424879364341808) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6375858203) (lf 918834388467810358) (lf 108857557303328) (lf 6375858203)) (node (lf 97926681115943860034904068) (lf 15435874382) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288199) (lf 1144050653250650190) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293449) (lf 639588118806249484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3440975) (lf 78071231414286) (lf 581639)) (node (lf 33538393350181) (lf 1080980467727859796) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 8855392017465150701620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 1022407284762116108) (lf 16980484325) (lf 16980484325))) (node (node (lf 9664848006) (lf 3359091) (lf 7010456384819777716246) (lf 9664848006)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 9150620988537844842550) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1022413882771505178) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 12483354682) (lf 990876586591125530) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 100067638165556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054863) (lf 8486466156383682871372) (lf 6376054863) (lf 6376054863)) (node (lf 2056315) (lf 138001863180348) (lf 2056315) (lf 2056315))) (node (node (lf 8338730055520019054755) (lf 1116992772206690358) (lf 828752497295687716) (lf 8338730055520019054755)) (node (lf 963880284776317062) (lf 131955757547606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 9150666041026793046100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 828739301008474124) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1106053) (lf 3473751) (lf 78071231643662) (lf 1106053)) (node (lf 1062946280693907596) (lf 1135024762902249558) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 8855464075059188760628) (lf 6107603027) (lf 6107603027)) (node (lf 139654084813030) (lf 1022407284896333838) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 11879456909) (lf 3391869) (lf 990874387567869974) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 7896026213243641315372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 954865381221711930) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 124807320944672) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707979) (lf 15301640197) (lf 91263491948576) (lf 50031738707979)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 9150621000632472748108) (lf 843875) (lf 843875)) (node (lf 1139548161054703836) (lf 124807321157694) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 1135009369605242938) (lf 7674701309857208188966) (lf 1368103)) (node (lf 13490512069) (lf 136354877866086) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 9150621006130030886998) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326247) (lf 828739303156154380) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 675618013457858574) (lf 1138821)) (node (lf 7046766629) (lf 1144026463994478599) (lf 990899676335603772) (lf 7046766629)) (node (lf 51132727140421) (lf 7527109350565335220276) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 9372063002007264231514) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 3391845) (lf 675621310113693716) (lf 1812062219)) (node (lf 3959857203) (lf 1144039658738401380) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 918834384776822838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 124804502355988) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801122323) (lf 11543814188) (lf 990874387568099350) (lf 46732801122323)) (node (lf 66524279136309) (lf 954857684640317484) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 9371927876426256826426) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712130791) (lf 1022418281623388198) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612443) (lf 98965106835508) (lf 127550328635424) (lf 6375612443)) (node (lf 14161600707) (lf 13690847308) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1135026961187029070) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1729451534465302640) (lf 1044959922884509788) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 106501) (lf 3342661) (lf 7674539167076483022862) (lf 106501)) (node (lf 3959791659) (lf 136348502523982) (lf 1044943972181147718) (lf 3959791659)) (node (lf 121509793800333) (lf 9150503893848021368884) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 9298276037806919712880) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 855765298966937620) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 9298113876334496874550) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 137998776107030) (lf 2007267) (lf 2007267))) (node (node (lf 5838921751) (lf 1135001673023848492) (lf 1044917583902081046) (lf 5838921751)) (node (lf 12416622745) (lf 8855419034664868462636) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717709) (lf 1117004865827618892) (lf 139103053717709) (lf 139103053717709)) (node (lf 8121032793) (lf 1044959919931719728) (lf 8121032793) (lf 8121032793))) (node (node (lf 158331889188880) (lf 954863185486839862) (lf 999913472794427424) (lf 158331889188880)) (node (lf 125908377247941) (lf 17046683726) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 9371909876321398472788) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3211601) (lf 6789140487533087719438) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 1117009264881107028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553901283135817486237712) (lf 8043744285419708792884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 76972458213388) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 3506547) (lf 693636811892932630) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 810742496161595436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 9298276005921082507318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 1022421579353014298) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 638981) (lf 84668301410330) (lf 3825410069)) (node (lf 1126004372998078634) (lf 116560312827956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587355) (lf 8412697194487219961932) (lf 17114587355) (lf 17114587355)) (node (lf 1007675) (lf 114355853721660) (lf 1007675) (lf 1007675))) (node (node (lf 88253503491431971867082756) (lf 1144014369970962486) (lf 990882084149493796) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 125358956118106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835916005) (lf 9372062998708729348180) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277089) (lf 936825693675978764) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646727) (lf 3211609) (lf 7231979438893234110478) (lf 1646727)) (node (lf 62125695672361) (lf 1035947770123173978) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8855473082258443518004) (lf 14698586323) (lf 14698586323)) (node (lf 7584194609) (lf 124804099702798) (lf 7584194609) (lf 7584194609))) (node (node (lf 1204243) (lf 3506557) (lf 738672806287671318) (lf 1204243)) (node (lf 105015777091751) (lf 9297978762848117375020) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357895706) (lf 1135009369000886330) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547861) (lf 15234433056) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111115) (lf 15436128358) (lf 1044926379994693664) (lf 14698111115)) (node (lf 17114325179) (lf 126456051843126) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 9372026965513663807564) (lf 1892579) (lf 1892579)) (node (lf 1139548161054703836) (lf 1022431477776384068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811120682653817520134) (lf 954875280248963148) (lf 96762929315888) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 138554572243056) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 9298239994716249522262) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522861) (lf 7674737324360576057356) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7674521152677973508110) (lf 1138823)) (node (lf 11342766245) (lf 117656670355534) (lf 127550328864828) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 8043618184630142189620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 9371981942711529554020) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3539301) (lf 693635708623208468) (lf 13624254603)) (node (lf 12148170915) (lf 1135033558995271782) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785989) (lf 8855355989767643299894) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 1130511268542185492) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 819749699241558060) (lf 7305766419586253045782) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 1144008871808450604) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853197) (lf 9371972912422530613306) (lf 14832853197) (lf 14832853197)) (node (lf 17114783959) (lf 1022424878693253158) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128783) (lf 1026919680013271092) (lf 990896377800671264) (lf 4228128783)) (node (lf 55530236715075) (lf 126457528238156) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1135032458745249870) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 6124958620587021942796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3293511) (lf 747675606019473422) (lf 1155205)) (node (lf 12550758563) (lf 963886877550231636) (lf 1044957166320730200) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1035926877187457076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 16845135932) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611021453) (lf 3506539) (lf 8560172037099036901396) (lf 11611021453)) (node (lf 93091568007182266614972436) (lf 11543363628) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775720983) (lf 8412697182392592056374) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 82470016581654) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 12080021509) (lf 792718200034033690) (lf 118209782145171)) (node (lf 16711622809) (lf 9371972904725949218860) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 8043735291414593568844) (lf 1826911) (lf 1826911)) (node (lf 113643491687329514818043960) (lf 1022424879901212728) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3422855203) (lf 1026920777309929477) (lf 1044957166320730144) (lf 3422855203)) (node (lf 8412670172895966150788) (lf 126458065109076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 8855464092651374805076) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162383) (lf 6789077436038792790028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598021) (lf 3375445) (lf 792711603769704462) (lf 598021)) (node (lf 97318390292645) (lf 1144030862041055239) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 9371909858729212428340) (lf 16174948557) (lf 16174948557)) (node (lf 8523751535) (lf 1130511268005314572) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 3408249) (lf 792716001010778134) (lf 3288473613)) (node (lf 65425170178103) (lf 8412526040109193527340) (lf 65425170178103) (lf 65425170178103)) (node (lf 1108007568553853078) (lf 7822338323837052616762) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 137999044771866) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155865) (lf 14228168788) (lf 747687700647411744) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 126455917625396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14899970256) (lf 9298140910026889052236) (lf 14899970256) (lf 14899970256)) (node (lf 2056379) (lf 15234433084) (lf 2056379) (lf 2056379))) (node (node (lf 125905692565667) (lf 954865384510095418) (lf 7674737337554715590692) (lf 125905692565667)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 9150566962934502342742) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 738667308729532428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3342681) (lf 8191210130727875624974) (lf 1646725)) (node (lf 1369155862660448272) (lf 1135026961791287386) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134467) (lf 9150666023434607001652) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 1022425976594284558) (lf 7583965233) (lf 7583965233))) (node (node (lf 5570207763) (lf 3408255) (lf 8117315072439892623382) (lf 5570207763)) (node (lf 135802102669463) (lf 8043618180232095678508) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 8855392020763685584954) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023543) (lf 1022408385884373028) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 16107233392) (lf 101159096746016) (lf 14832328853)) (node (lf 12819308721) (lf 139650191573046) (lf 12819308721) (lf 12819308721)) (node (lf 59930430971941) (lf 963886874261880910) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457101795695841518534718) (lf 1044959921273897028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 819747502366670982) (lf 1026932874287022156) (lf 7674737344151785357360) (lf 819747502366670982)) (node (lf 5302231115) (lf 139654889193596) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 9372081014206750490710) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 1044912086343942156) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3408183) (lf 7231790287708884205582) (lf 155659)) (node (lf 1384489) (lf 1117004865827602437) (lf 1044936275599523896) (lf 1384489)) (node (lf 14698520779) (lf 7896026217641687826484) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 9150621008329054142554) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3490139) (lf 8191246159524894654478) (lf 1646745)) (node (lf 16174686381) (lf 1080989262411497479) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 837769591484006454) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 124804502126612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 3244417) (lf 828744798835245078) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 9150548933142830039098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800679) (lf 1022424878559035428) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765211796) (lf 16912523388) (lf 1044936275599491104) (lf 14765211796)) (node (lf 1507504) (lf 119859250413626) (lf 1507504) (lf 1507504)) (node (lf 130307766132933) (lf 1035945568885194830) (lf 130307766132933) (lf 130307766132933)) (node (lf 1148555360443547838) (lf 1044959921408114758) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1335435) (lf 3195197) (lf 693632410088325134) (lf 1335435)) (node (lf 12416524453) (lf 125353251864654) (lf 8560226103384309628990) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 9371783757939645825076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056395) (lf 9372081021903331885156) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 3506535) (lf 990873288056242196) (lf 13624369291)) (node (lf 12550824099) (lf 1135039056553410672) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364932) (lf 963870381587415094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974899) (lf 1022401787874983958) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 94566926106668) (lf 8560172038198548529174) (lf 12147957909)) (node (lf 136901614297269) (lf 9371900847131911159852) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 9298276008120105762874) (lf 16980353243) (lf 16980353243)) (node (lf 2039929) (lf 1044959919260631078) (lf 2039929) (lf 2039929))) (node (node (lf 6375563287) (lf 1144013269854748677) (lf 990899676335603744) (lf 6375563287)) (node (lf 97926090784102505085681668) (lf 14227767374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1117024657037197390) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 7231763265011608305676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3490125) (lf 882783596853854222) (lf 122887)) (node (lf 33538124898341) (lf 1026937272333533268) (lf 33538124898341) (lf 33538124898341)) (node (lf 61029271347279) (lf 7896161325630509187124) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980517101) (lf 1022399588180606988) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593089371192508422) (lf 3441009) (lf 6493947550754970746902) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 126455380754476) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 9150611981338590085174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 1044959918186889238) (lf 2056371) (lf 2056371))) (node (node (lf 963870385950048390) (lf 12214919222) (lf 891797393312579610) (lf 963870385950048390)) (node (lf 33539064422427) (lf 9298276000423524368428) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087631) (lf 9298113888429124780108) (lf 6376087631) (lf 6376087631)) (node (lf 136905708437688) (lf 124807320944700) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11476983971) (lf 1080963975053443126) (lf 792723700276658212) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 119861129461846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 9150621005030519259220) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 8117243009348296425484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3359063) (lf 855761998687207438) (lf 598041)) (node (lf 792728653582860428) (lf 1035945571099918422) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823225868432) (lf 9298140896832749518900) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194343) (lf 1022399588314824718) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 3187075) (lf 891795194289324054) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 9150503897146556252218) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980582645) (lf 124806918242336) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 14630469637) (lf 990882084149297184) (lf 1269787)) (node (lf 1423205656064114732) (lf 102266795671606) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1802448) (lf 9298185946023162839116) (lf 1802448) (lf 1802448)) (node (lf 8389500989) (lf 127558583386172) (lf 8389500989) (lf 8389500989))) (node (node (lf 8412526037914533249156) (lf 1080966174210916410) (lf 91265371176998) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 138553766936676) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 9298185951520720978006) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 7674638245168773726220) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 6124994650483552600078) (lf 548883)) (node (lf 7046766631) (lf 1135019265344110668) (lf 8560289150480558047288) (lf 7046766631)) (node (lf 981896882577490058) (lf 9150404814656219037748) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133264657432618) (lf 9298239996915272777818) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3318163) (lf 8560280120191559106574) (lf 1006739467)) (node (lf 1080961228892078224) (lf 1135032459349426276) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076821) (lf 8486340043499488362550) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587536) (lf 1022413882368851988) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 1105925) (lf 891795194289553430) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294605) (lf 8855419042361449857082) (lf 51133398294605) (lf 51133398294605)) (node (lf 7986798647) (lf 124805576327204) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 17046757502) (lf 5906071584) (lf 2214813719)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1144031961552699470) (lf 130307497435301) (lf 130307497435301)) (node (lf 8523849841) (lf 124809334456408) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597603) (lf 3227973) (lf 7010456380421731205134) (lf 1597603)) (node (lf 15637881001) (lf 131950321729614) (lf 990899676335767620) (lf 15637881001)) (node (lf 130306155323589) (lf 8412634130898297126964) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9298276032309361573990) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 81369766526996) (lf 9887652990688889487364)) (node (lf 33538661834789) (lf 1144052852743716988) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 7896161326730020814902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395718072385586) (lf 1022413882503069718) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 1116987273641295877) (lf 936831191771381782) (lf 7822230218758660702340)) (node (lf 136901614297257) (lf 9298122878036193493036) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353229) (lf 981896874993238092) (lf 16980353229) (lf 16980353229)) (node (lf 8121131097) (lf 1022425978875985968) (lf 8121131097) (lf 8121131097))) (node (node (lf 4228046863) (lf 918834388602028086) (lf 999907975236206624) (lf 4228046863)) (node (lf 117111747289283) (lf 16107044942) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1144052852273938510) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 8117206980551277395980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3457359) (lf 990869989521358862) (lf 1171591)) (node (lf 26941055082509) (lf 1080980467862077524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9150539922645040398388) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1022408384273760268) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597698182) (lf 3391859) (lf 7231817313704694988822) (lf 9597698182)) (node (lf 828761849185206420) (lf 139649520484396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 9298194941127789690934) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 1130504671874973722) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 13690830853) (lf 999883785980084250) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 102266661453876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604055) (lf 8855401037858544992332) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 108858295500860) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1135007170581987382) (lf 8560118002699601379364) (lf 1351717)) (node (lf 1035937878814244998) (lf 136353804124246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487591464) (lf 9298239993616737894484) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178785) (lf 76969840738316) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187975) (lf 3490135) (lf 990869989521588238) (lf 1187975)) (node (lf 1062944631225090188) (lf 1144031962157006934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 9150611980239078457396) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 1022408384407977998) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 3416479) (lf 999881586956828694) (lf 14026940557)) (node (lf 105015777091763) (lf 8043600165833586163756) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398278171) (lf 963872580610670650) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549861) (lf 124807723647008) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 15301910628) (lf 882796790993436704) (lf 12550627475)) (node (lf 8523341883) (lf 117659958689846) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 9371981929517390020684) (lf 811075) (lf 811075)) (node (lf 139105000128748) (lf 990896378270679102) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 56628540153895) (lf 112159112151116) (lf 990883183661350950) (lf 56628540153895)) (node (lf 14027399367) (lf 138553901154406) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 9298194958719975735382) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375405) (lf 8117396131735627300876) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 7010438366023221690382) (lf 1204357)) (node (lf 3825606697) (lf 1144026464598868044) (lf 1044942872669356092) (lf 3825606697)) (node (lf 44535388872717) (lf 837768491972378676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 9372081016405773746266) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3424613) (lf 675621311992741908) (lf 9597722763)) (node (lf 3959873587) (lf 1080990363466727526) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 7896125297933001785398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367650955440) (lf 137998641889300) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801155093) (lf 11543830572) (lf 999881586957058070) (lf 46732801155093)) (node (lf 66524279136297) (lf 1035922479140945964) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287716428) (lf 8855464078357723643962) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 16712130775) (lf 91266109374502) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780943) (lf 954862085975212084) (lf 882809985133166624) (lf 2214780943)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 1144034160575987790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 211114689265776) (lf 1044959923018727518) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 172037) (lf 3162439) (lf 693632413846421518) (lf 172037)) (node (lf 11611234467) (lf 138547391594574) (lf 8560280150977884684358) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 9298077846437966217268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 9372063014101892137072) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 8117423157731438084116) (lf 9887797121270329483268)) (node (lf 33538661720085) (lf 100067101294636) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 9371900852629469298742) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007251) (lf 1022424877619511318) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 1135001672419213319) (lf 8191345243114743496726) (lf 84023517546404981246148614)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1135019264605536332) (lf 14832804045) (lf 14832804045)) (node (lf 8121032761) (lf 101161714024504) (lf 8121032761) (lf 8121032761))) (node (node (lf 1335331) (lf 963870384875814966) (lf 120952453791776) (lf 1335331)) (node (lf 7822338331541218279556) (lf 117661971955796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 9150566961834990714964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260685) (lf 675616912067182604) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335879) (lf 3244369) (lf 738668408241160206) (lf 335879)) (node (lf 90673421238059478307651620) (lf 1135023663256404052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540187664) (lf 8855401024664405458996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906480301) (lf 124803965485068) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 3539315) (lf 8117261029244364079126) (lf 3288473615)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917328870719638) (lf 9372062982216054931510) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131093) (lf 1022424877887946778) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972893717) (lf 1089614) (lf 999883785980313626) (lf 5972893717)) (node (lf 1126004372998078618) (lf 117659824472116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587351) (lf 8486484170782192386124) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 124808529051708) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 7674728330355460833316) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 9372081013107238862932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326241) (lf 76971719786508) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187973) (lf 3227993) (lf 7305766415188206534670) (lf 1187973)) (node (lf 1369121227708629008) (lf 1080983766396960858) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14295916739) (lf 9150620987438333214772) (lf 14295916739) (lf 14295916739)) (node (lf 7584161873) (lf 137998239236110) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675923) (lf 3539325) (lf 7010501420816051503126) (lf 1543675923)) (node (lf 105015777091735) (lf 9371765739143089799212) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 7896161328929044070458) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 124809334456352) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 15436144742) (lf 96761050169376) (lf 14698373275)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 9298276018015710412876) (lf 1859779) (lf 1859779)) (node (lf 2089087) (lf 124807723810884) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912192706764806) (lf 963882479503720524) (lf 990888681219260464) (lf 10847144912192706764806)) (node (lf 15638077641) (lf 139654083887216) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 9372026971011221946454) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211569) (lf 891789697939456012) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 675618015336906766) (lf 1204359)) (node (lf 11879653543) (lf 117656804573262) (lf 882809986475393086) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 8412553066105004310580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 9298240002412830916708) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3359079) (lf 882786895388737556) (lf 10403045515)) (node (lf 12148170899) (lf 1144040758115811430) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 9150503894947532996662) (lf 117112149942421) (lf 117112149942421)) (node (lf 958547) (lf 1022425976996937748) (lf 958547) (lf 958547))) (node (node (lf 10182981059645284720644) (lf 837764097616855084) (lf 7674701301061115166742) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 7896161321232462676012) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 8855473085556978401338) (lf 16980353243) (lf 16980353243)) (node (lf 17114783927) (lf 1022425978204897318) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612431) (lf 1026919680147488820) (lf 999903577189629984) (lf 6375612431)) (node (lf 55531042021443) (lf 131955086458956) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427989127207) (lf 1144039658134208590) (lf 65427989127207) (lf 65427989127207)) (node (lf 3416479) (lf 6493893502061884063756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3342663) (lf 792711602964267022) (lf 1220741)) (node (lf 12550758539) (lf 981901275925528660) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1080962874132250676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 124807724097604) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758505101) (lf 3539307) (lf 990873288056700948) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 116559775957036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 8855419040162426601526) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 124804636803094) (lf 2023635) (lf 2023635))) (node (node (lf 819738705199775878) (lf 12080685108) (lf 828746997589868570) (lf 819738705199775878)) (node (lf 9150418326558640242840) (lf 9150620983040286703660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909938767) (lf 8412670172889455689804) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905775456441) (lf 1022431476971077688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87650737709102135901454371) (lf 1026920779659116598) (lf 747687702123823140) (lf 87650737709102135901454371)) (node (lf 8412670172896167501956) (lf 131955623329876) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 9150611997831264501844) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178773) (lf 675616913946230796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3391829) (lf 7674638246268285353998) (lf 204817)) (node (lf 97318390292621) (lf 1144030862645379156) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 8412697181293080428596) (lf 14027432081) (lf 14027432081)) (node (lf 7584211023) (lf 1022425976460066828) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 3424633) (lf 828744798566613014) (lf 5435957261)) (node (lf 31339772698647) (lf 8855247897879028072492) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 7896125300132025040954) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 1044959918455324698) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 14228185172) (lf 792723697592205344) (lf 10268893333)) (node (lf 33539064504365) (lf 131953475846196) (lf 33539064504365) (lf 33539064504365)) (node (lf 14899970256) (lf 9371927886321861476428) (lf 14899970256) (lf 14899970256)) (node (lf 2072701) (lf 16845045820) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 1026922976333217797) (lf 990882084149723172) (lf 99517413531813)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 9298140915524447191126) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 7231862344203410636812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3359067) (lf 8560145012202737745934) (lf 1253521)) (node (lf 11216124826914660876304) (lf 1135026961925505114) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 9372026952319524274228) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 1022431474152505358) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10134659219) (lf 3441023) (lf 792716001816215574) (lf 10134659219)) (node (lf 105015642841239) (lf 8412553061706957799468) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 9150539925943575281722) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 1022413883442593828) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328845) (lf 16643981317) (lf 882806686598234144) (lf 14832328845)) (node (lf 12752191664) (lf 112162668904506) (lf 12752191664) (lf 12752191664)) (node (lf 57731139018789) (lf 1080980466318344270) (lf 57731139018789) (lf 57731139018789)) (node (lf 140204310257855) (lf 1022431477910601798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1035920284480454790) (lf 1035940073407561804) (lf 8117459201921619902512) (lf 1035920284480454790)) (node (lf 6107537483) (lf 6863008549512073887796) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 8855464095949909688410) (lf 892971) (lf 892971)) (node (lf 3391797) (lf 8560280119092047478796) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p33023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248e2ac85649237187448d869485c7198c38792f711420b8c467c8ef119e1aba48dc04f00aa014c02885eb0af61b1c35d891b061a248c7ac8f3b1cee3c6c7a98eb505be11144d9492380421b1c3ae86b3050e0794168892292371b1402880550d76136c19b828712ca4d0c48d8f5f1ea612fc75a53438eba25324c9c99f264a2b742f5857b13c61aec314875d0d661a343a38465268e008419b81e704d24d0c491c91b12460d944c9491b86c20d8c48d53438d8a014435d805509b63d7c7a993431d694d1e35d86b3268b49c43a35343897e25929a0c0e103694cfe01d84912672046c943c8750f8323a43e0487790ee236499447b38f664a1c13f533d95c64cee1b08b04a6730f8c27553379e9a1e9a994c7d303694c9635d86b30e8e4ca44f19325131249c2992c61d264920264708808a66b1b8c999c8e111a21aba3ffc8ef0ffd4cc646c88768f7b239c3de532993c61aec3598747067a262498953278e1a130c95b85a2a647143c6bd531590aa3d3647487b29d2f3a5c2a093149d2f377c2a58d9495ff0db45bd4add8d761acc3a14a8f929629161b183611231267e4f186c30d7618743599329133e1784348868f0b261d142ca822b01e2010c045802104560cdc14381e2933f278c30e9327133e08ac2f5869093c71aec35985e90e85267e9949323264e4ca4314861d0eba1a545478a45133e03bc136833713c62bfc60f49e386c22b724cfc337133e49c44f083611339267e4f18361133d291623289711ebe1b1435992712536010c74b8f4d095a12445224a8f951e2a4498b532fa6260e1a996c287070d2b764cf8c71133a0d8c045931315ba4cae05e826c95ff0d9457f5329867a4c9e35d86b30e8d4c962328694a64725c44b79312a64313ac3d5c06b0f5621e298dd31b0f514c7e1f3815b09d64c7622c88772637236442b53198512022a3efc8d90fbd4c5e232808aa62b15146c65313851a0a2c0455311869a209427c530f86220c240838161028112c610881d4895312a435b84b0a61b0e541c684a6a6170aa41538404a6131d4c14b8169249e13cc412c82510562222983c7590e3619ac3c252f98e224be2295c7570a554b9e973878490d7238443548b78cbe114430788b7089121464488850a60b20ac41248a591922292957c75506da4aba981c755052e0dac1a453018ad6224c420858504a6109a97fd26311d5212647d8848a57315b495c52fd81d2032a97dc6230d92142297cc13505d94bde1e285a2a5eb191c3b752f38eba0a841b9835ca58f0fd404545ef8eba17bc1ad923f054e0aa4963525f8eba1dc43b986b924bd4bc63d5806a8bdf1d74315823d047e17ba977c7d31027236440948b7916e23bc42552ed90f6205e4478816a5d711c426252e98c921a3a96bc75d0cd24b5a973c6c106a94b961438382a5c722ec30752e18cd21e0a96fc51f0ee21adc28152c58eba1b3415382a9258a142a476c6dd189d1e7e3cf88eca5bb1ae436684aaa5b3195c96c52db84724b66060826c90ff23ec43f52d786ea1e2229cc6f10a721dc296ac6690f114b4e083814689bb11dc23c803089af137435f84d68b4f15b42d352d18e3a1e0a967c5750af207fa966c32b070122d643f88b509e21aa430747a38f4622d430748878ed6183c47588fb11691e863d08886a597030413752c991de2202963c40d258b102c01844058812101401852c388a2108a930d26111014b062bb8579006121164648844a4a714bc92952bf88da143c27852bd8ae6194494752bb91c2228a923d2470c1d4ae61e285a6a56f2294464886ca56b183c44288c911754ace310861d06e60d52958c28704d14abe14b83488eeb11ac261452b8a561dd2956c87f11f62102955c87f11f623aa954c0ff025d4a9e02981fca54b0c7403588150f5723043d552a3871a0f3a2d5c0530b5607fa16cc041043a07040f342cf859e1ae416c410580a6087c0fe4103820a040c36752a185360d5294fc13f0e4a050294ec299061546b61f78466a35746ac8d683db236546ae1ee83e723554a6e01f816301154a660e081e503c61bdc16952978382079294ac2290be5162616986f90b120eea948c05525214a4e2b98577077146a6947862d0eb605e28d0d1a123620f648d451a187be0f948d0529187260f32947c75d047218b28aec20b04224572946c0530442022a945c21706314a26280862ca50f23a43fb528580aa0fc404552838aea1d6438d86ce8fbb23a43ee5281843a014c0e08200a4ff014c10f8202906f239c41b527d88b6022a93dc74f24ee13d41a5887f0d4249e63d188eb0ed549de3a7881b10461e8c3d088eb110e13cc27a869f0bfa1daa93ac7570c9a1bbc3b752738eae14cc3738770a4e30cec19e808aa4df1d4438583710ef949b61fb808aa4d749a43b588eb0f46206c46683490c161aba934c5f90bfe1abc1a4926791a2238440f5265908e183c3d088bca4c723ec40d52618f3e23f2240c4810a1549262b586e30c7a492292fc61906a9497614d82d6a4b715cc2c952598e4a1b3a92bc27304ad49560968186a4a7194c3b95251866e0b4a927c16906a149362b983b50b35492e47e881d91de2072924c1d30b09491e47788b6a48b1d4c236851109e1490e3a981690699490647d88f88eeb1bc43ba523f8a121b341ad45ef8a1212062408483006117b62f680890bdd) (ReplayFast.packedGroup 6 0x8121e8c05507a10f5602a83d4879f01541e743cd80aa0f321e9c05507a51e1e3ac87868f0b1d643c247898eb21e223c1c7590f051e2e3ac878a8407014c10141e580820792283c75b0a0d14163ad850486bb1d741ae450b8eb6142a281c75b0a0514263ad85088ee31d5c3b841cd8af207321ccc5770731033e02780ce8b6f15d42db414180a205020a1c0510285051e0288146828b01440a240cd809e0332065c04f0195030e01e80c2825f00fc097413f80a204fa2cac5730b2916662b985988b6b15d42da45b38aea16ca2d8c5750b61078e02081e283d701040f541e78082079a0f4c04103d10ee602183b8876f010c1db43bd80860ef21ddc04307750efe02183be86ab1d741aa43578eba0d5a1acc75d06b10d6e3ae835a8b2f15cc2cb459b8ae6166a3b9c7570ee51dbe3ab876e8edb1d5c3b652578e9e495a8ccc74f2331234602088d08b2719142c952cf8eb64bea949c053259d490e02192928f370d8c0b49277248503263cd80128147032405080a30c594d161e88577072a1b3a9a1c625047e08f4367933f88fa11fc01853258c4a4c9299bc157267d4c9631180a925814c6e0c681870132030a93cc393079d499e35a86bd0e85495e3a987551a2548962a8854f1b19488e37485e10e85470631e81d304ad46663a987511c2d453602a84d69bdf1c1c3848dee865f0cc41975145866204ec18650f78dd21d0a850c717151f1bac3a349ff8cc22fba3a5c6eb09591d263a486b10e9524b60b08746865f0cbc04549298e3217ac197874491ef428c802844521412346039802103cd22ee83e9225088a488a451d199208a11148cd489980a2014c188481ba08e43940d191448917453487681a3209d07f6375874280db00fc0208a13127e010c2c9896f130e189c44c8a8f11a201b432086df1eb2074c40d8293129626341b6870b03fa122c18982b89037189c4c38899151e234403681d31eb225144a5898d065a0a541b781fd929608d4320874f0692206c47d83850fde495a036c0430b2601b44ff892c80db1b7c7ac88990e9e00f40368019008201ec2b5863911ee0b6c14981fd15ba24544a5898d12ea0a1c451826b06da19842dc82310c420d2434a881b104223ec464889311d622ec22e85810ed6183c209895091ef24544a28287065a0e12468c93f0086164c4b789870c4e2264547892911ee190414986df00da01ec00c82db03fa2b741b4874f007e010c2b581d3129625d411a83490e1e206c40f88fb11c223ac8e588d10ed62574357850d0dd611a42574a8f807a010453e8a8e9253226447b893f125225127afc155254924a6021859312de1c6436f864106d21d3c0e9894b052a08d41a4881b11f6472c98d86eb12b923e601f8043095123de01e804114fa245244cce5d00da01ec00c8929008200f47af80430b2623e47ac894524ce24544c6893f12de1c2c320806d00f600640fe8079002e074c09f837105261b7c02091c121ee0b7c15c848b8ad61d3c01f804310062014464882b113223dc46b85850ed61abc28684690916257437584ae91f301b403d80191252010401e8f5f128a23e4933c91506ca24fa47cc0430b2625bc03d801900da01e44948041007a3d7c0fe8add06ea263400b813f122a24fc0e9897505261c2c1b480410cc223e438b8963026a43d247cc6db0c7215ac3a79279263623ec46688f90d5e1df4234853d0a9e499a98dc56b11261ff42c182b90b720c4c3a252798db615ac3a786b70dd625748e588fb119a23e4357877d08d614f4933c4d912c5472e36d86390ad61d3c44987fd11d6161415f84930ed52b762ba8adc9ebf0a1c11c826a92531c6419682a1125207fc2eb87489eb31c4c48c4f53a39643d416f91be9e77200c3f9c8c90fe53c2601e804308ba110274ec4012489397601f80410dda497256ec5d70e2a221a54dc6670d21213e464884e89f700fc01e8017002a06340c184fb02f129f6143827094af00fc0208a1294930ae451fc8991192200a509c337059d283644b88e10fe127fe1438041007a09c24fcc6210d2927ce29684a893df499c35749dd83a63c124ebc2091e4d267e0359337016d24a619683730611249622e868e923319a43c248a3807a0104348862104d5221e33385b28e9b11d429184ae8d8f1c5c3a146bb865a1c643a245938ae6164a314c8a311c221322c9c6e90bc2164a313c6bb007a010456e899f0c52189c346826b08ba00fc02185d70ad61d6c3ac874d0d8a1d7435988870c761b1c53e8aaf13da2a6c49a83ff046a198430788bb119222142568a3714ae151495f46c78c7600fc02185b90ad61d6c3ac874d0d8a1d7435986db0d8e24a245ac8c91131221e01f80430ad6284c4ff89d7141a24944fc8661046a18e436d8363095a27bc44385450802144493c88b48c4f1aec01f803d00862b742eb85b9133e15ac3ad87590e9a1b14313861d0eba1acc34a843b130e18e436d8287123224a6256888793ba24a44f98a5b149228fc1b182350cc20ffc289888692332544363c6db0c7200fc01e8041008615ac3a686c70d660e9428a85811cba3a74784889711c223c43b58253056e0b5c48c4f1b8cc2168a3d4c8d90f5201aa73bc45713c74c6c0354993912e2384478491b82c2022a35dc99f15ba4c944c9891b0c3a1a544f186bb0d660a349a249b38662022a3e4c8e70f91)) (q (ReplayFast.packedGroup 6 0x18249ca926ea82b1c2c44187a12666240c300926ea8271c842d954118c124912a07c3650ed550362b6870f2665502e3ae87170dda0cdc14d934305a605f41ad540985360d5aa03c36b1a49501620083ff1a654c0e11a836326054fde0b4829727ed500e0a392d302120d5aa00c6d30dba37329ffc29725f14ff60f692f8a47f1d4c5df8beb0dba11b42b6870f247d4fee1498c20a7f304d497553f7921613cc3059392a4a31bb492853f58c5609b29f9c47108da36c29f8c1350e224baa9f7c29706954fb61b58b8ca7d7088410153e98c22186446f53e78d621ae49f2c78527c718841aa53e18df204b425553df8dea0fb41dc53dd895612a437a83b8a2670a6c169508ba266065c845539f88d64e7a9edc1e127b319442cd53d788d612529eac23906a94f4e20385250a11278e14d86ce88ab278c22a53d1818210fa9e7c0a1019d4f3611c92a0a6a7101c9a953cb8a5a15829e4c391076d4f1e38d866b0f054f1632b80c108794f0e3729332a78322d42c044c38782130a9dfc5b90e854ef61d2863b0dc211ac24a886310ba22d44338581098616e41e085b0a77714b42b353b988ea129a9dbc1770bdd4ed6203851d02ee14229d9c38d07994ec61d28495083a211443153af8db618e444288b50b06073c16753ad90de22f29d5c6d508e2138498753a9825206329d3c473094d4e9611192a68abb14842ae53a38a6615729d0c3a7106a01aa9cfc4e109851bbe32686ef0ed94e761f88742a737179c87b43b38c9e0ecc92d53998a4e1dc29cbc75106de0a543be9395919e23f29c9c7a111794c3e1d2930ea723041c9c7c161027d4e3611785f0a71708e41ad48a7845e17d2428c8971105113620084711142229c964885110de13e422681a309914e2629684aaa70f11c42709245270b130c9c1c86b11054e063fd87a6a6ff4aac27a537d813e033a9bdc3b50a6e129a9bcc7a70ff609f291ec63b257d483e39c8735241d483691e920ca61f143c98788aca6ef0784168537591fa4b2445653738a52159a955d2ab0ed54dc62988566a5971c5c042874925961d1a9b7c5330ee14db604f92daa6d7027c06553698de21dc2469c70d1202229446985b90e914d9e14a8350a6cb16049b1c49526c3219444d535f8c9e1bd41da925aa6bb03ac06645358ca614d43b6523d8e6e48f29adc6530ee54d66329853b0ed94d5e238851326ab0ffc27853538a3a140a9a8c61f0f054d3e11281eaa69b1b9c3a2534b845a17c2993c46d263f10042785311850a0a04045530f892a4c264308882a60300b409f52f7820e04fa973c7a70ff609fa23fc4d709aa11fc09f52e38aa611ec28152df845a4b2e37485f0a57f0e942c052998c721daa935c22d0be949a607480cca49f0e341e8523fa666220c27948ad87fe22b2171c56d05c5267e01a899ea28b1d549884f1b8c7a4c0245bc3fd116d1626021858894fb1d3c935479b846a1e6a051c04f014524362b6932692170dac98448fb91324c3a240c75b090123be02092988bf717ec93448e981c64c7a473c70d25ed23863ad92de91bf1d6497348d98eba48fa46bc755249d235638b914491a715b478d48cd8c9629f2460c71709b512c601c84b0915f195c96548ad8ea64afa1a6c755069916062b58580823300dc08c45a38ada168a0ebc03903ad076601c81d883ab00e40ea43a980760ea21d3c03b074d0eae01d83aa816700d405940b5806a02d2057c035015d02c601a80b0816f00d405b4137809204da08ec0370239031e02380c683e7012c0f941f5809607d20f8c04b03e107e602581f8823f00dc08f43ad80760eb20fbc04b03ed046e01b811a878f01341e345a58ada169242fc8ef10bd225647788948fb323ec3ec41bf91f606fa44fc8fb113d219e47d88669063230441847e191821f823dbc8c10f6d224646088ae8ff323043fc48599182216241dc8c11075004e46c8012905f2364456482b91b220ba3f4c8d90fd1203e415880e900b20ac40247f590561fd23e6c82b0f9921be448886e90cb224443248479122211a464c8c925c5225e47088de90032384400486191c22182446c8e1112d20a6414888c906b20a441a48b3905222ca43ec82910f9216e414885a916320a4486483f905220fa447c88f11611fee44787fa8fd7223c3f547e3911e1f8a45fc88f121520b6474882c904f23a441340c991ce03223f2c8e70fc91abe46b86ae917b235435748b991a61aba3ecc8cd0d5d183e45f860e8f5f22f430747ad9172183a0dfc7d9037d01ae3d7806a8f4f1eb403547a58f4e01aa3cec7a500d5004e3ce8012a6930e9431d86e1084a02ac13781cf0b094d1e482877ca5fb15241b7816906961ab43a8834d0c1a1a9c303877d110323f4477888109f10d263aa834886a31d541a8434b8eaa0d2a1a7c755069d1dae3a7876a8efb1d443be44f58ea613d227cc75309f113c63a984f089e71d4c27944f78ea613da2c1c56b0b0516162b58584a4f3015493c4f598eb23d6248cc75912314b6e02792fc910f15d44434f098cae4b6a3abc6491e11189e3ab8626a5ab1d6496a52f58eae4bd2970c75925c14b463ac92d0a53f014494f45ab843e16aa97dc21d254d4ace15092b28a731d5c29c52a9807e4aa2951c05525454b4e02892d2a4a71d5c92952a18eba4a8294bc21d252d07fe02981fe8403014c100420580a6) (ReplayFast.packedGroup 6 0x1b3aa57c7df0f6a02baa56c0af28de046aa55c0f9023552a626783cca94f1f0408d54a58772528e1e785d308cd52860ec81f50fca1f6a3e2c7e30f89527e04b80e70195527636586bd0619526e11281e6a9331be409682d305ae089c0f254978e320c22963c043258d3a2e01b80391d1552561f380e31ced524e2c683bea923025c06148e590de2392a47c6e10dc61b54627548d8e0a1c0c65d548b852e29f2a44c0d701aa45e2a43c0e301b240fa855c037007600e48555007806e00ec8035485841607da22ac20908a9520e7c08f230b423e4aa40c48f023551fe17b8144a8fb51ec64086e51ba951ee36b86d918a5493e1f6924ea8f3225c47f547783720752130c26103c951d675282b71e210bb629082eca4b31d741509258a86f1ae41ad4e5d888a132268fc46b0fb10bb672e82ed1c2214cc7078d1f06e60e041969436a08b068c822546390020aea95cc6f305361dbc1aec61906b50bb62998e5d0aaa155c6c88e0f0a1a0dd417682a128760d749ea8c6311422cd43cf8d2091f70a4ca06435d9bb60a8438f837906ba518c98388fb0cb238140f6870d2571509e36e942686af0a841b9835686b30dd41ac547388d650921aec2a106f20d74a31435986ae0d6436086210f0951c631d940ea8df1edc3e1546d87fe1092a2bc71928ad51ae06f8459262a02caa34c1070281519e14982e8a8cb04d417454638e3e0de43c2435d8c420d72a30c6550edd515e37694569cbb14cc72e545f85420dcc1aa544f82ce08c41ad53fd83a61b8c2c152bf85264cca72ed2bf1cba1434296944e9cbb13b472e837305421434296835702ce4ff2a26c37328b91a9e353877ca8770dcca15c32107014afe2768e5d28561564a2f8bf50a1a14b429892bf272a2fda95fc7250f4223d44449305110a22d419694390e8e1d24a1d86e90b724afc0b4944b28994afe67e8ce51a2e18fc95f545f89da3974150837327aa1e8447a850d07020cb41908ac917ea348463f878d18f951761968380a88b16e42c1542ba88a0b6c276853328554fa61ba93e727d21dbaa22d4450a662fd2a2dc70126655166379876e85470a8c0ff54458a5a5112a2bc3270e8d51363b5944d0c7e0a546195455865a4282a28c299064e0b42a22d44528a1514e0b4834ea8a314345bb8377289e1e8447a8381065a0c84a00853128961dac31f8b9ea89f4ff40b48cfd264e33c2a26c76b0bfe18fc1a78ce4a8972e341b08b5ea893074c15c544596ee4f961bc82a10e3e4f92a19c6eb065a1d1aa18c46d09e550663898742a81f0e942c2540583c20b5a9fec4f309ea11b42008d7ea6ef0a5c1b594189cbb347c5fa46af901e1aba68fcd1f17b138de37b93769a3f397468f8b770eee1d3c71b53f7866e4fce1bd83809cbb14b468f8e5d272b1e345f94e5d9a3e1ddc3a7850d16ee3974298939528624fca72ec50d05361bb419b8e5d05a60b440be838706b6089411c828f00de502c9f993fd11fa4b24a0253e38dee496a91fc60909e1348636f8641281d347e5fb942b1a424f8c2868b77278e14b49fd943b1a3e05a491f4d1f9a3e33f4387846d28914f8ea1583750f131e1c3c486c127c546b638987869a4350aca148d209c53025c0184d2196ee4f1ca238e29235a14b43a7850d28024fcc9fb8d051a4233f42709445115a14c467251ada88e4f1c3ac850d16ee4b4438e861b286614a437c84730d9e135426c829f027e01fc8d68564a86738a4a00943328931d3c9fb8b8c9c531c3c3828e28a88f0dd43c4862125415016278853128095116441886b27f22f32a21c7150b6d5106330940d287f23fc937542b85da50ac2ac543b8dbe1b746265395a87613c41ff8d43272a30caa1dcb5f052650eaa1ec715284150ee36f9414a85750ac5ec54398e2e5082a1bc78d1c1950ae176850d16ee50ac71c8da91bea23f496493270a5a373a71bc50d0a5a14c4a028e37286e33c46bf82970dba11b4a0a9244a86f37d447e92c9264e13d40b48cfc9c6f34946e88d7506d605a436e846d0c7e4fdc93d86fd1c6e0d84a1ad42118fd50ae17691990a1a2ddc2968531286250ac5fb8df511fa4b24993878d1b9950c6a028b770e2e5084a188dab187e4e546bf5431a86250ce2368bbea8632ddc27887a1120637d45fb542f81c606d2a15cdab0f1a369a71bc70b0e0a38da9fecbaf1beb199493742ed8a1a2ddc2ab93fd1c1e37d46d481350e2211c420084f11106202443584c907820f14715871b260e19ac2db836906ea07b4691829705d94ff69fe8bd8a8531c4ca1054278c7e1daa9fec50d0a5a14c49f9940509e2220c435880927e61d3c2868b7728564ff4a1394012851509609a941f89c213129fec7132842507c5e681350e2213241e093fb260e19ac2db836927f94fee14b93faa83f1d3ca1286df283d50ae43588610a1a2ddc1ba93e707020e0c983822b2856507c19b829b254250041ab8619047208f40be828f05ae020c0f288a724b60e6c5df8bf3179a50b62708494a8571d3c14986df281a2faaa14d3f71a4233f4682813509c24baaa13c7110e0a37caa12cdeb27ee33c4682941d1a3d508e31f92aaa8431bb419b8746a83f37ac61f8c5718ea507609a83c5099137ae38787111bd5506e0af813ea83322243d093051206235c303926ea72b11b438582930dca50549ca84f0a82f07842ca53958c0a))) (q (q (ReplayFast.packedGroup 6 0x57c60dc81f0abdf1cec27555ed8e6a13a2af5c107030557a62d081f6abcf0244ae855e588c20ee2a5ac025019509c62d683ce84cf099c30c82708b130fc4012801f002e00ac01694b90b1a13740f3829f0df21624367873f2969539e0f394b729cd578e2c685f2906320c427255e18b5e0802aefc3ef079957762d783f1079d576e1fa83baabb30fc41e655d782c257562598144a94f139ca538874aba70e341f683b6aba3037c20b80b0ab9f024405855cd845e022aae5c71f0f095726a218140ab8f1f440da42f981fe0502177c2f905de1b3aa60c04d2981571600b801f01150aae0e282aa8593005400e808a85830b2416086cea95b3d34a5655c3871e0ee2ae0c7170e2a0f42004c069049e00240eb87df0fc21ed43e180af000e046aadfc2c103cd56f611785f2858704bc16182cb0d9d02760a994aa8137026c04e862cab7700dc0da87d10fa61f043d48003023556e62c683b8a9730fd4a5c45198ed21462921c64b24854c8e9918e16a5db017c0308739063a4bb499c425b81f20ad408c425584aa17fc12d458b8b160b62adbc04b07be16843d387eb03e956d6017802b0776021c09755b381f2055c247928782364a1c27255b18996042c0a055af845e089c2ca55ad88e61d2aad5c0a1019556a61f693b2a4db03c493655a780760f8c97855a58caa568e35a876eab4312fc7634895912a2282acfc09f258156663129598ab3b0c9caa8559b80a2014ca4e4e9185623c0479c82b71d2139fe06a8e7eab3309bc6f9826cab2f19ec779558d9d0e055c77a4dbb8b8236eaab9c5752b1a55cc1d28d712b2b16ec6b6558d8b8616f46b583a51b8956262b9857518d631bc2e08c6c9f1756247be83e11f15275eac689d71e2151de15b9476ab27056c0a98ea0ab23010401e826eab1f036ca61c091015d37ce2b98579293537962b985751be6530c6f24c7d98fa31da158d58f1d2a0ac4744558f85660ad4782558d842a083c77e558b807600e4783558987d20f947ba4e6181b6038c73055878f521e943da94ad8f8252b2ac2c2c72aa1560e02580471cdd560604b80caa5cf19ec973557faafe3cd41058f26aaff08641078f12aafb1a349c6557b81f24cdaabcc66f271955de4648821069d55d674c84911ed155ce2b985751b9a371e6df85bb1b8d34fe6a28d410b7a34fa63ec5bb18f955462b985792aa13cfe93187fc9ca73cfc79e84171ca555c62bf8eeeaadf01340248eb8aadb1af436485750aee0f3c26d5569aad255ae39a87371e8155a67a187391f25559e30684f6aacb15cc2bc822903cd4d9631d83a526c9558e77784911de9490e14486948a6b15cc2bb83bb0a6a490aab0c42d2abf0fcc1dc555d850608bc348554d807e5532aadc5730aea01d403985f0aab33e2c33e8f34aaaf11ac9cb55558bd21a3aaa9c6bd0d6a0fdc3a1539d8d7a1ad49ce5551844e079a7c2c6e30afe0ae2762cf851f2212fc762554f843e07faaa6c10101324b02aa5c5730aea552604380850be1551e35a876c82eb2224982834a82e305d40b88030a82f1bdca0b47ab8f561392aa2c31d25da139aaa1c7a7102e4a2aa9ec2d92a7a194492d5541871a0eea418c83110f1134e26684d30d9d54fe1108200a553057c954553d8382078a29ac6f10a6954ee36f86db16b554e6153823d06a954de2db93a50b6154d62cd822924b554ce32783b10b3554c632b826ea9c71b54a71552f8e26546aa96c0f107051a2e0bb85250bdd1a1634586850c594b16203851d0a0d120636692c4847f18ac11e823f090154ae23884f8aa530e94a7e5527827e135aa92c22703d5548e01581e6a88b1a5c0e79444a89f513c4645423a6ae144ca1154198dd6506234cd3130d2f1a643088696924b192449248e78ada239aa90c6e725e9547e0d79042aa3b19dc224551b86ea1e12a8cc2930e221f62a8bc161028954562aa91aca58b142c20692c4aa2711ec26a53298f524ca2a88c39b0b01493637a924caa1f154c9a9550d81ba09dc0578f4d0fed542e14f810305ad542620e844f0d1d541e2e986670d1d541633492d0aa071cd424a5501919222e2a7fc8b5110953f62c0841d29f7211c44d54f9877e0fd43a154f78aaa1e0aa7ac22903d553ce1fa83bea9e30a4c3ec54ef909e1122350c6a10d361b4440482e906261d1aa76c2990d9d232e42388caa9d708d41a454e98d7e5082a73c58d095953960f0865104d1538e2e18580a9c3225446e54df853e048416954178ca2505aa6ec5eb00da022aa21c10b02121b3a21dc6110c3e10ea220c5f1288617da21cc4410c2e10e2a6dc2a7047a0d6aa6cc5a103e5535e01a80df0f39161e2c3842f077153562d483ce8d031a1c340862c875b3d3441680b3075a090c2bd81eaa9a701a4032806110ee1392a68c2c7025d52ee1fa86492975533e32285f2a9231bdc2cd47dba9221f6aa66c3a7106a1eeaa65c3f107a5532635886bf0955531e308861f087953167a680b4a98716ec6f654c187be1ea2a4bc299292d10ce38f878688571bcc3b6430f885610cc3164307861e1b0418354bf8046022aa5ec8a5117152ee2c383b8a9231f940f940e781ce5242a5cc58d0775043608686cea96f162c0f354b380c601a41eb94b2a95b046400380ae8013019c0318009001a52b2a5ac5ad0be552ce1dd83b70af610440eb87df0f6a02daa58c2fd05e6) (ReplayFast.packedGroup 6 0x1212b22c59b2a6a078ab21c2870c961a52b20c36b196d02869be80cf01420d6ab1fd47f028a057c169563d852e05a423889ef27dd58ee0e796398c721b6c2c14407880e030432b843eac6f00c402a9064872b00bc1ca9064ac6b076c0e656338aea292c96056318d9218b2b17c29b271549f622f927cac5b192c11c8268ac57191c48c86b10edd55de3aa9576ac53191c32a8b20ac4f1c4c3c256258a424edaa87c47b2a1d526e32b9531293609b29bfc3ff0a264dfab11c7730ee218443588784ac43147c2aa88e18ee6185c470531788c64c5aa75c29506be53aaaf4c6e31042207c45a88010b061cdc15c4dbb8b8636eaa55c22d2955539e11794e6ab77054cadd554582ba5512a6ec5e929b94dee37a937aa4db010c93653df88e64f7a418c3e31061529e0ab94a6ab6f083cadb42c382c60b0aa4ac15b292911362a3844ca70f1c0c9c354258e225092a0ac751282951063a89440a6871d749a1534580aa4d1245bc635116d443e1f5910ea7af1b749eb5473841e57a2987c71128e5483e370930ea41b483c90652cb810e4b2a477c21d11dd586614b9618a0cb19ac83243a787d60e9a87dc15521f5096e0aa825aa8ef0824a3b555d8c965572a6cc20f29b10bb629e82eca6ef15249bb54338e3250ca0dfc571037d129611484a4a76708a49d9458787ee161aa6ac3f129a952de11494b6ab7f089cadf42f982be0be2adcc3f52b71578611195e0a9c718c4a7155998c265662a68c16329a1525e193949691cf198c47355078c8a541aa54c3ef295109861128260a9130364a44548781ca521aa3fc16128fd37d62a88df4aa830fb4aa053db8dee4f6ab0fc3ef24f1189e30a8626a5f7070497d52a387da4a8a94bc041252d586611a836d0691419638d95368b1f065c0cd9064853f0a7c2c7530b880a4c2c0b7835aa50f055c94355f98e264b82a99c6f703c222bca99823b046e00c414f812105ad57de29386eeabdf574c2d855e38472571e1ba88deab8320941a755ab85320c8471b54bf8bc21ba435d47238e4616daa59c3e701ca1e72a55d3130be912961fa95e2893f127c25286cea94b01240a887a8a7c7078c9f181e4a94706e40eb549381d64daaa40c3f529254ece2c681e6a4db117423294bf076d444607c81572901443e10d815d0f5144362469338874f0574af74005807620ac3d48005074d0026004910d07c6444a87dc2b5023d0026004910f07ba444a84bc06303693ad67a695c68b131844310826884e31fe43ea400987ae0e342c48009090e0edc218842d1f7e445475a90cb04e2425c24791129d6b0f5c2c48009090e059c1c683b7085a10c40c4400980125862092c0ef2bed00261eb838d0b1200247df80ef08625292004c3d7071a0024865812521ea018c0488eb5082202c43da87e9254616bc87d81b922213ad60048eb5219549ae116926c9d6b0e341eb83b90b12528c07581cba1c2064480a40098b120e3402a804307ae3ad4759961f1f7e002484b810122260fac88c94d50b0e09c4ae9849f039600c427ec0a7014a18b20e5c38d07ae0ee4ae986f50b12444c1f591190b0e535475a8eb3004e13f436781cb0c5a4ecc207850109b109c61eb838d0b123acc75a812522260fac88c858729aa040487a8055008610a431680a5006206dc0e582370b5a43fc127926b094a127c13886cea4d70e3409294b321e9019e37a95f880135864b0f81130b120024033842d031916b6078822d0d1a0a3a033c0671d6a0f5c1c6858929aa3acc2c3862d008601540528031047a072cae983b90dea13f4367847502f113f61eb827080cf16241c683d70852029cae993b3081e11cc27e93de80130f5c1c6858929aa587c7df80431d6a3acc01580090822019c214842f0c59019e02a806729561f0c3db95f3202a03acad54009ac3e3efc2c4812521ea0e34033806307ae3ad475995d3077215ec37a810d0b5a5704935800921fd49ae346926aac3f1624092838d07ae026407784310186574c1dc86510dea528c2ca561ba22e067c80a511180d20f5c0f9859d079d163e14e8030824b04942c4d61f222104961c6812529725862162c0f1051d0496b0d83d725460b141c6858f1d6a3acc21483b52c320e3402a8043045216a431681c30062079c0928588858b0f5c1c6858f1d6a3acc01392a3058a08ec88983eb2c36446421485a90c59163e217858f07710b1616283d7276611ccb0d842d076a12ac37c81e8858b0f5c9d992a30e4211cc75a8eb3094a444c36783eb2c360b1488c83b529e9587e1f39112a95752ac08d90cb01ea0294018561d81de0632b0dc3d7071a56e4b0cd11307d644629efd4c9095612a49ef84daac2f18fc1ff8513083910561f0848d082a20c641883a6ac2b1c7448c49e38eba278a303c60d0c0e213c45284490cee168a215c53b08554a3e9c5928f2c2705cc0b792c0814703a405153d78a2a4f5ab08c3fd08394d663739358ac1f1adc35f8746ac1b15dc2ba86c90d7a1354b05c3ef079d3786b058d8f0a8e3782b05c54d0a86365ab04c6470a55581e3b886e70de62d82b02c5d70e91580e150837327a958062bb857307754a76190929c921b0f142de890ca53f4a7cad886ceabff058417b813eabfb4bc4afdc87909d157e63228594abef10c4061410d821e0432afac4192be7023caf9524d8c9e4932af9c0d30161)) (q (ReplayFast.packedGroup 6 0x13842a193f88bdf05dcb6985ef2e9e062400e806f2c5e030aba7c1772da6061c2f79693803e5d3aab3c2970ea605a4b9996932acd118614392d90c421182bb0c64b0d215d7e97f8348aebb19946fa973912015d6e1b1930325ff4bfc3b5570f8cce5c3ab57d7332d5d5d662a1973488c3192c14386912c860fdc2308386aeaf1adc30b8508aeab15ac4674483828e4b4c241575390020ae2ba8c527276d5a2e36b968aae9f01c4097574d82ee0d62ba5c22b25355d2603f828e88c30cd419993130116118434a56e18c8a174cb705463a8c623c2ba3d65729c55d160558422ae87094ca3657418a4e5c6aaaec2270b125572b70d6e10b695cfe2a7930eae7b1ac497a523f91e223ac999887f247d5ceea218146ae1f1914b875567aace0d42b9cc755046a59961fe9664ae6f1524b9ac36b052e1d5423681692e6613e44f7c60d0c1227bc46b573386d60a5c0b49686ae6317042d1572fa52e0c32b96ca0d23815cae14a82beae5309cc1898384ae4f074c9fe8a3f057d3cfe14a823503a60d3c79f82beae4b0dbca75572386e6497ab90c63d2e3d13c6999888309e1125e24b930909e1503e31d940f247a073c2dc85890d215c7e14a835f29d6074caf45503874a540c91e571d8c8e5162b8dc6470ee55c661a79717a4c6224ab8ac29906420c22b89c6f30ee15c4695a9682ae1f174c348570d8c4209b2b85c64524b55b5e14896d6ae13192c136569b8ada5a6aaa1c17706ad149610b9542880f1494203545ba8b6220aa29d26328a55c1e0c3818d013205e2b82c6b50ae64a5c16855918e3e0ddc48c535182ee4e2a205c62b08161034ac880308a0f191c3b645058a0a141c35f9350ae070ba44078870ae030a5cb7fd30f08d61aac43456fd8a4e1dc435b86b902ee149c1ad96fb8c561422b7cc041007e0b5aaf7c6672bdd214642888acabdf174caf7925aaa1318ec1d283ff0cd2191c970853d115a221445a8845247a16e4a8456f78a8a4c9ab7ad2c9247d1aae3aa881d0d555bce930931e89b3118494640b3811e034c059447d89b2135c23e83cea51f13f40bc442b8ca610aa355c6ab119d467683d9121032e46720edc29b04724a3c45781db26155bc61f983beaddf044c0b38186addb05a4b2c56ebad0210faa78c70529e10c9614c8127064a0b4ab74c66b0b6149969329610ad2311b4b4856e782d2594a9e9c71d09a9483e236920e8907120c9e9568b88d65a2ab72c163025d5b8e2b6866308022322a2dc56d28b54d0e3929342a67f015499f84d302215b86ae9925aadbf14542888d5eadbb10f4b3cd679087d5b6e31186ce94fb0a5c36e8a7cadb31b743a7846b2d1d1aae30586ab069129f62358a7cadaf04c40f68310adab14fc74e56d3807a00fc0c256d18a2250c2b26c5112c9939763749644836704d43888e5d03655b3e14d835aad9b16ec89656cb874a5842a32c71128c955d6aba8f6cad930f8cafe56c78e2a16c2b55c3a52d555b161fe88c8ad871fa40fa56c18fbe1ed4a614a7d8e2229f2b5fc05300aa16daa45c70529155af628896b8ad77059c27956b98a8e4c9ab41c46d2d055ade1ff8422a62b4c5422956b5acb2065445656b3838207fab58c65b0b821c042d2485781f20462415c037007612621d4c85710560ea2b57c1692cb95a3e2b6968ead5b1144b085361a6c21612b55c49928da044c05581828ce70e94370856b07fe143c31a88b5108a232491e8673083951463769450ad5312448db54fba9f651b2b53c3252d4b049c09d8164ad47125443288bcad43103c316569f8ada198c464569d88f61b3aa89c5532a255a6e33187a2a8db143ca3655af8dee4f6ca0b81e1280a38dcad783f504ce02f494d542d88d650b2a71c3a529c55a6604380850bed5a5e055811303155a56ae09658ad27207c27b860926655a46b439658ad1f1c3499954c78a620304b4294c6ac6b0a74b1a568d8cd61c6c2d9568b89c2125ab44c101025d5a1e3aa888311124ccc982860b06a159662879658889b0f1422688e6ad0b049cb305683880213dab33c7552a6305a428783ff2ccd531e32b8621298e54c4ac881df24f946f68de9053036243c2b1ac2372c695a0630b862b04dd59fea4f8188ac8f591c0bc567d808200f4133567b82f204040c652c58aaa4b12b3ac3912ce9507e381941eacf3116c1dd5677a7b6505cb3ac3f5076d59ce0168178ace304340bc54058dee5012b2ac50f2ca94afe38292beacdf1c84443566da2f641840cb9104acd70ff4212566981da030ab33d2b52cb1599632188c8acc7076c137561ba1d606c482651bba08643840d89192a30b041caff5109a09e43b40d891baa0e3586c0cd819720e1163e2c7918521be06c4820458f8b1e44240cf9012acc314c4b2fc0c10319597623685471c6b100427c44818a8e22b211fc23f09020d6a715ce351c3e16f4715565b8b8638ba85ac4932169595637083a52caa59662369658a69322d44229348acb30ffc27b56538a1e594ab2bc7d911255956a7f8584871f0e3c1de56538dc218c42e1846d074a0ffc2c094ff09ed41be0c680ed263516668379191032e44522cac5950b320fb41c6864f076d594611081feac6358c4281564f8b823872b26c46d09ed0e5e1cb84849bf738546d6853f1bf5592ea9a85f524b5592621c843d008610122d3c663078a11342d356478052) (q (ReplayFast.packedGroup 6 0x494c5b143178a7a5cd20f9c4610a1a07cc28887930ed20c5c44585610a7a155497ccbc71d7b0dac36b87052e01222ea878517aa0a2f6218bc6d705ce1c1414b97b32a1e5dec29e869d1bee0dacb7f41f388c210ac28684110dae1c1414b87551d7a3e34bd6856108d614f42aa97350a2e5cdc445836b261e1fa44348871119e203c2b6857125f20ba418b81f29f1b1b5c382950f2f3a5abc5d94ebd88561b5c1738705052e1d5416d88bd2f52543c241977b2f5a14f423584e1026a4c3c4348ebd119d22f617384fb8dae1c14b578dae88c313ec230846b0dae1c1445e8f8d2e0619a422e976b2c861554bca975b15b55c0e29888bd08c23e343c984fb08d61b5c382979518c654ce2aa85609f1b22f429884fb08c211ac25986d70e0a0b6c92981352f2a319c2aa8483226e153462148bd89f60b9c5b244fb88c20d0429888bd1f1a158427d853d0aaa1a743c986d72f5e5d6ca994f8d917a14c4215846109c211ac25986d70e0a0a5c3aa85610a7a1554bd79737283e21a47c688cea84b5c0ca0f46af8d5e0ba245ec53108c25ec434e84b308d650943c985310dae0b9c38282970eaa0b6c45e8e10af635ebc23054258a6210ac23584b30dae0b9c38282970eaa0b6cbd78e17117b120c09a8ec1117a21bcbbd853d28495ebe23586d70e0a5e52230c46116ae1b5c38297b10f26543cbd7950518c65abc61f57afaa1e1b5c17387052f5e31a2bd8d7b72a1e5ec2bdbc2e724a6320a230c6d705ce1c1429884612f5a1e4c5e985610a7a155434e8ddbae6a376abd6c42b0a621b5c17387051bfa5eb42b044618a621184bdac5570ac15d6e320975aaf631b5c38297af2f391186a87853105ce5ec43c9846108da5ece34e8e1088c314c42b097b10f26543c36b82e70e0a0d0427d836b2ace522c5408e1106c6118459d57b18856543c36b82e70e0a385cbd7c46d2f294d4e2aa9352af5b1554bd5575586be2d2aa99c46b0dae1c1414b875514ee2cd4987953310d25d546ff57ab9bbe5abc6c657a98a1a5c4c70b57a78aaa5deabcfc0872f3d165697d8594af4b19a4b2157a3844a0e1a261c71b278e5ba429e84c2af435e2c1af9792a4cb0ff4932579f80fe119ab50c75920ca16dc0178027038e5a82bcec55725a21844bcd8bdcaebb383cb1186ef0ee21dcc1b486f30caa5d72bcdc5330ee55e6620e9797889e1592bcac36b2acd5e4e5a28b3d2e8e2c4abc8c6ef05ce380c59d93750ee21bcc634578ba73214cc3778c7f18e65d1c9298c38aa0b155ca8256af88da5ababc4c5650e3a135c1f7847caeef182427c575d9bfe2cd49ba8c62ade70e341dc48d7903a4b2446b56658cca5992a88c5b92a2149562969254adc300b4b8356d383824ecab62c63f2d8957a630f843ea6eb1b5414b831503a653ac1af9753103d2b263aa82350c6e232246bc4f90c1a235a173c78d0f222b245fa82e7163314c434ec45d0acd0b9e564878d0f220b9c5fa440da6ea1df21a8d7850a8a5bca173c77706820b6cbb882db06821ddc9f9831306a21a7439382e70a5a4f2c2ac84fb2f1e5dbc98d8129081a0a2c19f4adf825a5c1a206c3412eed0b9e564878d0e0a2c6456f82e686a31ddc1a082db2ee20b6c1a087770e4e4fcc1898ac909da5b4c290869d0f1a1c14173847506a2059c0c481870a1204b4206976f01850d461b6829706a208d45664b25826a2cba173c36d052e57a46a38d83164a23fcbae94eb101215ac2b68c5105ce37046e481ed0dee199cb705737826a377a56fc6d72e6d1a76bc49305120a2b243c6836d0e0a5e2c56f8b192bd21a74b9b5789a60a2414564878d06da1c141a084ed2da657a4bc4978caf0f1524b8fd37709e9586619a931696332b243c683412da636e256fcac90f1a0db4382881f260a241456f8db92f0a360a56fcac90e0a0a5c3aa83410dae5b4c236933295934e6429987730caa5c6c58c879115be0d7c5644adf8a661dcc32a971b24a61e446198adf24ea31b42b5975d187d2c6658c93998de64dba58cc5331b322c643c887730caa2b226ccc5332e352c6658c853924a649d43c8836d0e0a0a5c3aa9619103e2004299971b0ee61dc431786d127325c7c62683151b320ae2b8fc46d266615ac7b0850f1ac54e666ff971f18c52c6693a836d0e0a0a5c293974127321dcc35b86170caa142428181670a7a0d2c98289052f0e1df43328b18af0f1e44382851f11c25c6c2a9978691c3147c470578f8a5a11cc9f0578daef21df2bc5d305120a5e2cbc4877caf171e34bbc57898a5a14f42b055e99bea360a3edc1b90fb607626ccc79103a636f258cc791052e2c64af48d98af0f315cbc18c3eabd357a4b0c53c191721cd49e055e983a618f4af457858cca15143be57838cca152c3be5781ac861a442ed9316ada71e34b69576f810201fc19f56d3aede5b4c5e8576faefa5dbabbfc25d04c618b2bbec5532ef714842b054e1a47a538439e57798cca2ecabbbc37b07050dfe1bd837eaeeb04141c3577388ba1a5abb8c37b25c95dbe3c68bdcada70db414b87770e0a0b6c09a973f27e621c418996d2aedb17643908667079216c2bb5c53108ba158abb4c6652e715d9e1898273070d5a8e2b583a52d455d961e08448aec7049c0b2574f8176102421e414382be050aa33c31528cd5d1e36b856b2e8d5b4e40782e8aa071b5ca8153f98e0a) (ReplayFast.packedGroup 6 0x212637686f317f221245524c2d81e2119a552c6f90dda2f02551c54326ad212655197030dda212428a8c2d1ab52126b818aa515462eec31c86ed1ae2364c6ad865f08a20ff41d2961110862104446884918be16e42dd8e07278e5ba429e97649ae330b4b814aa595465c0c3768c2d1c192a8e5dd86392e061bb415686d108da1444b9b8aa3154a35c41d28da7110a220c3d088b5108a218447a8c6118be585ca368499092a1dac1f5821501be055c12995869b4f5af46d3573797761bb4b9b8885116a2114b708ba0ae6f2eec35886ed2d7a34d4b9a88ad0a7a1e1c1ba8cf2ae6b05a4b82d659110a22d442296e0ae071bb45fd57018a2a317c4c9876aad5711b4b5556e1874a317c33b9616ac330e1c160858897771bb437b8be52c321be437b8bba83b7195c0ed54c78d1218b20edd4c703b54a3ea63928ead7719a4a7b56198dee5b84b0c8be8985b1adc3588555185a53dab0cc6b10dee58643c98be32b225aeab70c78d2c315aee5b98be303e624641ba8b88ad230dd41bb96909c3f1e4470f56af86ee1e1ab50c37527cd5a4666481f31a3559c696496baac331bdc3798be69b9b332c0f98d1c9b8f197c5da4dc59b7a37342de8dc49b7736ec6e355cdae6613e2adfc5c10b76388aaaec5572f1154d61c3832d06f5522e334871329ed51c614385e10d2d09261248424a84b1c4c911541f915a53fc63053fd850e5c22995c64b26554fce27e9670a783027c0bc53af825212a29c3c6f5076a10e4a9a927ca6eb0fdcae6530f8dce1dba97cc5270ee5323e23a851b0a05225e19687190e8d071e10f81c7254d130e643846b0a221e3464984e10da61c0c74e8401110a220c9c388b510c221ac44b83c52d16323c08984c30b72174c39e8c8d062658e49d782b517fd49b60a2813f0e2e510a91fc6470dce1db291ecc5f074a53ea7c6c4912f313dbe690836503a65d4c4784ebd88e214fc98f4de98c925aba6edc3ff11910a0e141955c8fb708243ed4dd98d965c12697c7092f053186370947098bf1b8491e4b338c7a4ff2594c1c52b7d292631e93fd03a6292253ec5bd1c411abe5e88bef078a2eca326c5550c22185c27dd4f70d7e140a0f9c4fb2f4e07ca18bc387050e4c6a0f9c4fb062e1b5c59995050c9a317c357836b03e6145453e975b165107ce27d8b332a0a19340f986af8c9a2ccc27d83170dae1c1414b87551bb61abc29e836925a9317e326831709f62ccca8292e506d21abc0f9851514fa2f1a0f9c1f31a5e352c2a68de88d5f1b5c23685112915193618b83630d5e19345614c55870e1a5419996188d5f0c5c1b084fb166619a4a8281f306820b6c32582872c861a441c3846308ca08bc32686af0aea1c6c9e396a12d7e156c1e6929b2dc11abe1898b3309f619a4143864b0d2208bcb21846325ca0da4a8286d7090e1c1439385f318be3154630856d0d5d317e231833524da4f6a599c3170f261b5c382886f17b122f628885151ab113ee18b81f305ce13ec28a8ba489f70b9c16d8341062e2ccc1b588bd06f64b9429081f30dae1c1462f863f2efa13ec7b7836327e62cc418986ae9aab154c2b044fb852e5d7c53e84fa98bf5d6c5894b33862e1b5c382886f283d22f618b82e70f262fda326c8bd062f2cccbd383170c9a2f72616c5210c3e140a599c64d05ce2ff2357c2970eaa11ac09a86ae8c9b0c5c32681f30e0a0a5c3aa9275273214cc4068d991bbe5884b11979d0a7a5d741b48c2d18be35545998dd906be3af26aac705052e1d54ba3937508d62ca262fcc5f1f1a3152616cd5516164dd46164de983e63af46a5464da4ea07cc1738705052e1d546cc93990a665e6c40686170c9a2384971853d06d637a423597a11d7937a61738de916624dd462e4f8d88d65d1a326c36b2f2113ee11a8b30862f193418b82e71f1a13ea445c6d711153e366cc864c862f0c5c23686d70e0a54147c6850f2f293e360f986d70e0a5d646a943178dae1c1429985070d620c5c970488b8ad65a8c1d2863b2781193623686d70e0a0a5c1b5973502d25e5429e96910a1a19344458ddfaf3618443b886b10f05193617381f30e0a1b5c1b5829702d25a443268d7a911707cc5d1464d88da07cc17387050e4e0a5c3aa82db2f364e64299864d0caa5e2cbc9888b06d20e041c1822b067e01e40b1906e91170d7c23681f30dae0b9c38282970eaa53ac9ba881f1ad24ccc2878f60901b19543b941f39bbe07cc1b0880d0dae1c1414b875511165414bb5853d0aaa4be46edc46d0a2248fc3b585f90bfa4ccc44192449117377c298879303e60d8440686d70e0a21bc44585610a7a3af42aa8dda9bbf494c7c6880d03e60c543828297261e14c41b585610a7a15546ef973708d650927c6d25309da203436b87051f1a5d64bd5528f8a62030432b96610312040494756e98e365ba2406cb191019507e1738bde901b507c406879303e60d841738e112a1e37dc6d5854d1d79507e40688bd8dae1c14437c46d0a225e52406c1f3062a0b9c14b88bd24a6385c1b587052a1e37f423581351b5e0ba42a6880d10de507a45ed25311795bfe1b58a7cad5f117434a530faa1e2f72230c88311124ccc982860b069d07ce23081f3261e14443c987692d5e222c5ab8ebd0a7a1534bb58c3ead5f4c3c173846103e614443b4879318d231fca87976b18ba14f475e530f83e6))))) (q (q (q (ReplayFast.packedGroup 6 0xab436886b50d661ac416593650932138c39c920b058248548ec82530fb203ec08c87c30f6e1f840de80af0962023404791fb25b6420a165c247055a1b4423782cb09361cf40aa81190f821f440da91a68597091c39c848924160b2c85d508fa46655041de83bf246e00a404184450196423a6e7cdb70d6219ac6e78247255e4994a7b8ce103e63c6c64c5265848e4abc9328dcf0f264f1c983853d16fe17be1b48511048e07cc3cd837716ee17bc57352af8df22e5a932cdcf048e1bcc37c8d4719d207cc6508f1b86ee4c1a6e7c9331b6f0d1c5d2493386ea4c1a1a3c2470f1a0d1c2a886f31765158e5e3854b1755095e12c80dd04ad0d1e12386f3068e1e445fa83470de624cc2b18b909aab22b490788850e6a2c4645a8c5e8ac70d1c2b186f30d6e50ecbbc8d71120223f46aa92c9115a2c445ee4d71a4de2dea6aac6f3068e2ecc2f786f3068e5de4a1d82470ac61d445dd856b0d722b345d18b7b0c7a49bc47f88fd10d64b24b9f8bd12a1e2f74200944f2cb92c6e1be8696962314840bb96fb2d9d2a962278566939f05640da92ef063124ce49983410eee0b361c382cd070524ce1238563139e1384499834705ce1d445dd856b0de60a2c552863d046a2c644c48b1b16f6261c5e883212d4a4c5c2b3852117ba5de4a984aa592660a1c37983471599273e4998b19048e1bcc1a3836f0dfe5e3449989cf050e1bcc5dd83470ad62404bbc8b1b159a5ce45d949cf848e24cc5dd834706de1b444e78de90cce2c446aa8aa4939f273c6aac313070d273e123856312661bcc5dd834706de0b9c37f86d10d622a9458886672d7e273c1c34cb38cce192cb3e9780939f0c841998335139e328498b86970b72538258dc6f317452c4612382e70de621246674aa58dfe16f4330873d28f21df2499c247068e1e443798bf492631bcc37c8bc290930c841c346ed8f22373a2b1c6f90de62f0c1a3c78d048f1bb41238cb317f509262a39702848f5d6455283470492208444288f3048e1bb442485ef126624c458896250ac62c0a588c6ed109217bcbb28d708bdf1bdc37686b70d6a1acc358864b050e59f41c382c106660cd43538589262e118c34896bf0be5158e35b86ed109232cc35a86b30d62158c58d8a35146658622b1c5210682158c1b78d2f1aaa2cb22b1c28725ca0e1c166c32106f5091e6b88bbb0c72212437b86ed0df21b442b1844f08c611941df8db7048e2c4428896f72ea634d2123cd71177618e437686f90da23c6c3b586f90dda35c478d8243177618e43a7856b0a4217bc6738cf313d60e94332931b24ca0b3412391d89e37143428a85ef19cd36de1218363046a4abc3b5850d0a2a282c5048c9f26360c84093932e8ac735c45dd86390dda1be43688f1b0ed61434ba385151ab6158c2f7855319ce36dc69a4f1b9ae21bb437c83631e361434ba3851519ce17bc6ad4f1b8aca5dac5888cc18a42159a588c6ed1b263444a1d8df51981092645a8bbb1ae218e43a7856b0dda2c4478d83a518c258441248bb0ac231b445dd8849116a503c3768aca849321141fe82492cc9503e3258287281d511630682489e371bb45d04db79aa20dbc6974b119ae21bb45884347977635c431c88490dda1be4368890111fa490445a88450f3e5114227845d068e1dac5e08b118a2a2e821a3d2c9177635c431c874f0ad61bb437c876916223514b9b8d8107fa36dc332854509ea491c0b38231068e5b3c67f4b11977635c431c88490dda1b445888d35074a318478d8427039e2c6c05588cc962335c44248bbb0dda1b4435b86b50d661ac4b7b8b11074a282c5048d5b2c4a339c1b1975c962318e42c29611039e282c5048d5b2c4a339c1b18b11050e162462a5445aeb21bb437c944517815d4e2a488aca88b35c448088fd2ea61da496488b5177618e442486d1288a159c29097690ac95dae29e86ed2ed55da629e8d7117761bb4bb4976badee22b469a5769916a1d3c2b58b371ab6318412396651b255d4e3cf881d116a2eec6b886390e9e21242b586ed0da21adc3b5850d2ea65d64bb48515141628246ad94452c4a2c4469a8ce70cca08d41b7834d248e059c1fd8508aed322d45dd8d710c7221242b586ed0df21b4452a8a531a8a36dca22962516463604bb48cfeaecb2c6c59b85451d39511614394450d4d5a5e0b39696aebb2c44b0cc2872c323152baccb1910915cde42486ed0df2294c52a8d710d6e1ad435986b12c4a33fc1b18b23050e5864b9b57539ae21bb437c851117815d1e28885131a8931563258c54ae6f192c52a8a5318ab0a1c62a57039d3a14449554cb390921ac4b5e86b1109219a4a7b86ed17b62124ac888492a0a1bb45e786d10df21bb442495050d625c0c20092e10a7a24641b484712e6e33fc6598169052e1c44b4384f8ae6f1bb45c786d12b0e2de2b81cd811b1633ccac38caaad7b0dd448c55878e225d62a7dc70b0ef9232623683a50a1e1262353c64b0b121a521a4c7510cca0ff4464882112021a9c1a45353874a53ec630528f889e1572424c8490dda35c4703c78f17e521263768bb110925c0c37696a1171d21265dd8d710c72212437686d10d6a1acc1a08aa51c0e13b428896bd0f4223d43b5836313064a3c5654e0790925c0c37686b71c0d38362dd88e69c0f4d4c5ed4da786ee50aa6b8c6ed0de62fe2226c70d0899) (ReplayFast.packedGroup 6 0x4bb4952532f8c26568a977cf571eba1d3c2b38eeb0a1a038c0ad876b2bfa23c425a968ea5d7088c94952e98ae615d4971c083010217c2967c57525c505c60b892cea5c74b8c2e185bb1c614b8e2b985752c9e3892957c22503c94a7677d95971dc94a3e0e98b44a4cb0a54371823503a6470479d82b8a48f537c05c92c0a4271af435a8746a41755a45f95209820e567a8fdc21f07094736312945ea2cf1a54640c3f7121931ee6408c730b7a31ea885c6190c421a4287fcc8321771e4c6404e078f1a381a376c6ed1ba51cae2b686630e5542c68b3917b049e3f620fdc02f03f60f3a857d4630ed5423e2f485eb0115420e4738b8aa0c70f145c5505d8cd61c6cb5f4feb8bae5b1a7c6c221254d047608e800d03b1137e028805509bd28c65188a2f00613de62a785511b1138d62a68daa9c1750e49ca42eb8dd217541754e0985be07d2702c0ff283537c61b88b789b9f48548588491243536de115828e8cab195411c94370ed91e1e2ab87869b530dac9ff4da5aede0e126d1c4711c69365e58889009b1f0fbc1e84d31852a1b7cbaf4c558e12153c3be450b8eb65b6c2854bbb86be581a54fc7070ef9296e35f84ff0f0524c623693c2884f151c27a441f884e17f420f490d8aea15cc2f948db8c7e144cb5b48bf91e622d459948878b6e16cc1c995d890e308bc19f486784520792425c8bf0f4d203e8339189032e442a3d6d0ff032e4172379d063032e441a352c87f248213d427986050d4a1df22cac6692b8d130e04c8030884b1d6cb4e43478cc60f142b687ad248e4aec425951d11cd0b560de8041007e0b52175c71b0cd65ba42ca85b285830ddc21942478ca256ba0dec4250de60bac2618d950d6206f426182eb068e091c37982c119ea07cc4338cac85d7130c17546f9a15e124c90945efa09a06bc87542eb848e0d1c37c84e108d606f45dd86f30d620bac407854d0bdd203e40788678aaa5aba407cf1b1c111096261842505d517be331890c884b06f435883470df211ac123870309c22eec37982c12b220ddcb8a929d1e361e1c3c281ed026214f432c92eb10da21a445292c90bde10044868425171517be6d496b11b45130e17581bd0d62091c37c8703068e13843c984c3058256441bb929d0f0e04c429e92eb10d24b24b6a96d102d233c2261c3470df211ac12384e1037a2eec358959106ee3c6c3c387850a7a155432c8d91121a3812175c247110e1e4c26182eb05820d1c12381f3171a06f43588347048e07ccb5d8b8685d7221c1a38511048e130c0f9879317761be409a854327f23554436886910e2219c45a92c910be203c46d96d52d16044c2f782eb058233c22f7c3130e6e58ec16742eb8d6206f448c83690cd2091c37c8703068e13845dd86d105d61cf40f685b90b7a24942d98d308987091c4438793037a1ac45bb96bd037a1ac412388870f262ddcb5d8b71037a1ac412388870f262ddc970853d17761be41a38d5509860d1c28881bd0d622ddc970853d12320da4334879b0bde37a41438ab691c71c043828cce8df31be41a381bd048e1bcc35888e3110e1e4ca82855716ee511c0f98b8c91c72f443c98bcd16de07ccb5e8b84911707cc5c347298e5232ea443c347037a091c3798b7b03e65a845c8472983e6342237cc1bd06ee1be40de82470d621e1c2ab89190f262f3237cc1bd0d621e1c2ab86f317a11bde1d185c90b011a6633492e88b63195cb75446f88e210960b484f8868f1be45d381bd0d620d1cb5d86f9177210040de86b1068e4b8429e95912a0a0b0412386f90da22e0c5db8b6d02d21c0c23895cc868f24c412386f90f262efa160d6a1037b0d1c37c8bc50da2091c5dd8699074a11bc28a81bd18be226c432942d108e16c41608639068e363c37b84251b2d1bde2a992e307f64a3c20e46998d322c646db469988de091c3c9834717ed172e0f9836315ed16c629085310a1a091c2378bbb0c7206f41a386d1174a2f7c212c46d18be0ffc6aa9365113614f442388651f1a23221e4c6672a6d0e3e1b4975e837b238c7bc846f0b720d1c1238bbb0dee1be415686d10d620e3c2128667110e5afc2d88dcf2a8206f452d87370e6a0f2419a8c55252e48242bf91cc8793296c27685cb0d320f2449145cb88c61194989928d070d06f61d2846d0a2618e43a785cb0e521cd4445849510c6217443088b5108a21fc4788c612c2e51b4b2c876b037a037c12996c103a9109631c85bd1ade372c287846d074a1cd424a886310c222d442288f118c2503c841946c871f2eec12385bd068e3fac6d2846f1776091c2de83471ef23fac6b786f91b9614541d28aa1153e382c31c85b90dee1b441fe87370e6a14841c792e31be24f5c4318861116a21144788c61281e1094841c76b04a62d0a1c7c6170c3e0e3c34786912416118c19a93129fd73fac841834717bd420e2378f791b9e14545dd83a50dee1be435886670b7216c4aa082470e6a14849174feb868e1be45e24f7991c62eec12385bd068e3de43338bf09ef3238c2dc892491c70d1c1238bbb0b862fda395c4012e21138e381939e896334ac0f98cd88937151c70b44898a424b8a237c6f3068e2ff2165c7371fd50b063688bbb048e0b04352872b26c90b065dd83a50dee104437c86b70c76317c44d88472d96423ca798f7907fa109406f88b511c6219444982470ad6)) (q (ReplayFast.packedGroup 6 0x1d0c189861b0c4a1b2c2b986130af215dc347869125ea09cc145837d050e03c41aa81e5095a249423183bd259e0b5c4898f7d1c823e4a489c3090ae615d45a18ab318f637344899265239912b636581ef0c26186c348828705161ad435e874306121b242b9857928aa12b40b19499067d51560f786130c361a3c34880f105161b2435a83f325de12ac967c98f25354a3e9478ef094fb4b3c2b9857517e629f4716542d8456188c36486130d6a10f425580ed25354e761ef83dd1f254c66127899ea5df15cc2bb9560a51f3b8c2d08efa9eff0f941f58f769e8f15d42bc953e9d1f15d42bb83ce9b9b37347124e45879e3dca6e1ce5b1cc612447224ab38ae615d45598dc29c833d9c36586b505ae51d4752849118a53876ab18e86999712447524aa199a62fcc69281f31ba129bea168efa92273d747a584911d2912de370945485c73a3cabd8ecc83df07bca9883372aca15cc2ba82e3271a0fdcaad86250c261ad43b78269096e244c7958f571e0a19f44e7ce21251e31fa489c5731ee24cf47868eff0cfa38e225bc07d05c31894365931883df0b8caad92e9045e552c9639531066e5594ac585730aea4e349ce83f707ae1c9c18485790402189436586130d6a0df41aa876f096e07bc7918f211e3e3bf47718f19009a056c0718b6517fa0d8468e81d1265107be35a86130ede1b2c3128355061215cc2ba804b03de332c6688cd91826324c31886db052a0d847828f5104124bba0f7c6b50c261dbc2b98575122638747138c7303de18cc36f82e092271ad4309876f12261b8c36d8c82922718c448381ef05c1241e2ba8bf085c3012c35a86130ede2ff41708f7f1f02273c77842e18d9618941aa82e10f2b2e4c1b08b6485c3012c7a382e125dd12de35a86130ede0c242b985751c5a2aa47108cd318fe4fec71c8d250dc60d8431c8f191ea207bc97742e3aa621c9c2ba83090af208bc10085b90c261ad433795712ad60b8c19e828d2a810b8e18486bd0d9215cc2ba8051009e015448989d5152a2a8426d8a3b14de0f147208f7f1e3e39f47c08eb907ce07bc06c84b7294a0b8c48386db0f2955c64c79531067a186c309869508ca1ad4aa0556b8ae615d41fb957caa9b0584ae295feaa831dbca6e45cb96922c142e58b26aa6315d42b985ed045e320418485f3010e0cfcb8e94630af2186c31286cb0c261ad4b21869510ce0df416b83550aca159c29e85310a5a14840c095312a8a55045fe5545994635246bc81f319d55506a3c8363172554c62b98b49167a2c4c5938d55167554763fa8258a92b2cccb8b94eaa67708bc64052b1845a24325a1c5730aea2d0c59e52138ae615e495750bb9e1a393420b8f0686134cbc18449cf81c6056c9944309939e0c2411790bb0cde18942b98575065a0c842f98c8128c6554404183f12b164ac4a2f9213267a3c147ab8f5d1ea201349758f191dd60824a4a8445019a39d2909c9cf0642320caa890bb0c4a15cc958945f24250c264e78309267654c4190951d1ecd54c64e783090c4a54c41908f6728be4cf2a98c9cf217618943098321050e5544134533b939e0c2485d86250d9615cc7b395312aa23c4499d817b06b64ac47b8d33d1ee2320a99ed54126794ac63128613256155061b28363184d4cee18489cf2aa23c447b386250c263994137825316962b8ca2f933aaa630c844e7551daaa251d464154e18302159aa4ec1811f29518e2b98575045e518aa3cce571e96105c7ab546387ea17caa2ac6392e01513e4c6898f2c250cc619894dc9d4f392c772824f1dc139a67538e69032e3b22a23c22303fd4e7e10f9292a54b1ce49525319ac260d6a909d39f1a55459e10982171dfd38c62ba8579051607fa4e7d0bb070e0a1c56786cb21760e1ca1b862528be1ad471882d12b360b6c4e78e91007e4aa417c815f090e12cc98983d722ce0d948e6c35f1a55459e7828f391eba084c39c9544939f1ad471886cb05a20c2485d82db1906309c1b18f671e0a3bac79c868d04263d5c07189ce9c6342ec2b985791c62089414381e4884f10042134e31a42642ec30d8613239a08a48b349b3842e038413f43098d7a1ad42dc89b30e8a0c224eec431077124a62b985790082089498c81e4861315cc1848e25136655aa184c9b30b7215d418495691c610c2649489b3288e16f485d86bd0d9615cc2ba85790d6a0a2c14381e525262d0c18483731a520b441b189dd18f5511e2dc90bb239b186c3098690936716e485d861b0c2626cc3484b43969216f45a14a93808615cc2bb83f32bca0cba4d9c313125216e485d86bd0c361b2c2b986130aea09cc11589b306420cac143837d18f61a3c8e6889924ca2a4c98b5265a88e16f45c592651685511e5a48d2924cb0d949324dcb8a520ee2559cdcb0b7a37524d9c5b90d6a1aea494c5b921761af430d85730c2615d435a8e2715662abc71985bd1c761a3c34889290e8a554c07889b2a86f15d42bc954f293950b6ab88ee0a73f3dc45a5835f1e0942ee99790bb17f93dc671381d316953b7e7b386250c265694134826f156634ac1be954d1ee20d0c76f50bb97ee18942b98575273e0cb419085ed259e42eca2f8f6706c2506e3c98d28a81f515417c53ff9d6a02c29ebc03904264ca29e1cec71dbe063c77d539fa4264e565fb92ed8f262fea0b8c5790aee05c2952c15d07c6) (q (ReplayFast.packedGroup 6 0x3b5c777827d83224d7473d40fd8122037405740fb9dde03ec06a94931cf503ee0088f3d02aa06d40088f3d02aa044c01b8e3f0ad215cc2ba87d10fa61f0440980fb1e0e3734796821701fa0ab408c831f00061c9c39b87a91efa0f5c94a40fd80223cf40898dcd1e5a085c0aa80370ae615d42bc85772aca079c7be80892982391207dc7d310261f443ee87c102aa00dc10982b521f6046418f83190006003407e80fb0e0a1b5c3d481d503b21f6431e88930ded004601b83430fee0f0c0088f2d1dde054c07093410fa624a47be822f19020cb419e84ad25ee3c7413e820b265131ee31d94fc9253004479682191dde03840a987f7006e3dfc3d44839811e02ba008c3c300221f042b985791072396c01e809904c23c1c7a582b71dde054c08c80f501ee4b040288eb6907331ec0088f4d107239ec04780af0486484c66b8f06907331ec494801110723c1c7778153295a335e1298f4a98f70d0c07883c301a64dac73d4929855a554478382b71e950f0e7778ed702a60f0c7a547f7809639047a38f1c878703e400887c102320ab415b95511e0d0d0e01b83c31e3a012c3e587f71e5a082c77781531eea19f41a193788fef3bbc3fb8e7b033a3da471881911d6e461476b47f780221f2c3e0804f10723c1c77781530fee00f404b92c101ea3d2c15b81188fef0f0c78e80110fba1f2c41c8f071cb61fdc7a54839809e08ac0088f4d0ae615e4020955103ca098415682431cb652b4a61814b1dae482475b47f784a651da3e5cf750f17038c777401180220f0e110929284fb0f5c35e86cb0d8615d435a878b1eed004678e80111d6e052c70f804b006e0f0c13e478b87ba55b463d43c381a21e941a180eb1d490d0e0f88f7484fb00447598eb6802300447b4827d06fa3cb213ec27d01a2037406b8cd684fb3c7410580111ed2012c01b827d07860d0c3d243c387ae3dfc7be822f2a9909f678e820b0fee00dc13e8f7d1efe0d0c738427da5d219bc13e41f187ce3dda008cf1d0fee0f0c796820b00223dd4072867d04f9004678e83c31e5a082c30d836902c207c43fb86bd0ae615d43c281ef0ef63dec9ae80111cf63df406b83f72af209f2008cf7f0fce20e42bb94a91ee61684a6c80112baa0f1a1e1c3690d7a186c1e1878503dd0f0e1b48f1d0fce1f4431286cb0aea15dc3bd8f7b1dde0d540a98e1f0f1655aca5483c31ef91e2ea178f7487873dcc2d081f706da2e2a0f8cf1d0d7a186c1e182f71ed21e2c0f8834382a63bba0f8c2f71ed20b6c3f380370ae615e470f87cb1efa3dfc73881f103723c1c0209551044e07949e68f4b068639ec06b80d31dbd0d0e02885750aee482476b8343171616847b984cf07a91f2e494816100a20b6c02587e70f9608bc2b98579008256740458c8107ae3dd43d280df01ca3b7e72d82611e59387e0308e1e9253058402885730aea020c76f82090416083c7838f2d1efa24a49c64edf81a2020c16d804b0fce15cc2ba87a51efe3df4ade959d0f9757c478343c385b63c7402587e70f9600dc35e86cb0d8615d435a8eb7029603dc09b84b31c623cb41058eb3010603449a287a51ee60f0ca424eb39d663a967528e7a9d673bbc0c7936b1dad38c67188ea5832e3bba738c04b041e1e92720c04b00923c7417d8eb69c6349a473d4e1f8fa206d47774df3812e03440654dcd8d961ad41698df299af39ecac08e5a98f74d147b9478b9ef61e2c3bd81ee968703540708e7095ef186c3098e3125d61a42559ce071c3e388a256c32d1e8d0c262de85bb17e50ac6559818f0322399a0f7c2b103de0e1a158c2b103de1af435a874706121ad4309876f19b215cc0f786cb0af2335c2568b43050e0a2c57b81e506ca0b446094b438612335c3c98cd2840315d42bc821f04012ace75481a31cd529f6a0d8d24813f00fc2bc8577013e04040184907846a5d7a1bfc5750af2088c10042b1920e0dfc0f783090d961ad453e8eb30562381416942b185622d9253ec2b103de3ce418486bd0d9615cc2ba85790d6a0b7c78c82012502088c1688f670e8a31ea158c3090aea15e415882051e310ac60f78f39055a0c242b9857905be3acc53e813f010a057c0f382b094fb0ab40f78f390ae615d42bc857701fe0ac4ab281e71ece02242d083cf1ea10dfe1bf932f0c4a1b2c5fe8b6506c22e4ca27835a89634cf4695975519050dfe4c7837f03de1b2c16a82e117250dfe35a81ef0d960b44258921306120d041bf44b183de189430984b104da1b2c16a86b5248d12c6ad281ef0d7a1ad41438bfd17ee1e4c3a38bfa895b3ce439c8f5c858b12c46eb41ef83de1af430986b50e860b142568bfb0f2614ac5fe44ad895a2fda162c2c503de1ad435e8743095a29f40f786250d96184c7b38355131e0df479a8ab32aa23c44134824d159d2ace36586b52df20b82162c1ef0d6a1af43a184ad14fa15cc2bb82c51efa58041de83f326e10b160f786b50d7a1d0c2568a7d1f26184c16295512b0a516475284911227375c6e887931ba90b160f786b50d7a1d0c2568a7d1f2618943098f671c820b141378edf0ed25272162c6b50d7a07bc3a184ad14fa3d9c309876f1e2215cc16283331ee1172e5be836b17250b1635a86bd03de1d0c2568a7d1e220c247c986130ede3d9c72085cb049a094c79a8e65058a53822e5c5cb169512b635a86bd03de) (ReplayFast.packedGroup 6 0x58042558129024631d409f82db0aee15e40288031011a15cc1dc8411018e15d404f806502b62774731958505f64a8c0588f0f1e46520c3da81b92d85027e00180430ace0f0c36486b507e65804255812318ea31f42bb857900a200c40468573077210442438c81013e3a0c7408e4305f20fac05884b30f6e1392640c003008601441e1935d264931f6001856707e6580436486b50956048c2bb8579008631d40288573077210449f084870786031c2ba80c5264a56640f482f909661e2c63e92a31b1d31f63fb80d5008e31f4af987b50f52056c4ee9185033a3db263ec7f71cca398c726815b190131d6001856707e6580436493e10ae615dc1dc83c30c4a15e463a8c7d293607a263ec0c701aa15d400183f32ada493c6c78cd72ade580424383c30fee31f47328e631c8e397c72684bf190308543d54c7d80060f0c3fb80c701aa15cc2bb83f307721044af987b50f161ea263ac5750006159c1f9956d249e580436486b50956048c09493e1090e0f0c06385730af231f404f8c752b3207a263ec0c700060f0c1f99601090e1b2435a84ab0aea55b49278d8f18fa010c2b98c8118ea23449924c81818e036c01a857500060fccab6924f2ade15cc2bb83b908220f0c0218579009e03ac018808b011a081c6404c7d9c86391c04f8c7c9b97038406d8e509903335c6404d8fa73a3e041f58f8699af056c0a68ebe99031e947a680b11c8e31f60c78e4898eb1fdcab78e831d0239b47218e671cfa0fac0ad821501b6310e25f87aa95ab01340258f1e8ad315a47c14aa5811201cc1d349dd82b620a60ac8f408fef00e401a8e4c8f17081c94989d68a6b038c73f45199f2656847c343a780861b242b986130aee1ad4b0083b909565d3c09192c084fb15d4ac4878b0612170c63a40c7818e000c36485730aee1ad4735827d07e64bbc1e196010772392c24384110a323bec41487f704863bd4255809f2b0a3b2477380910a6a0e9a3dbc7b710f11fde77d86bd0c3615cc30985790d6a079490982271dca1a4477387450cf21fda414cee104fa146477d85730aee0fcc1dc84112c02121c1e18e4b25de03ac02780430d9215d435a8ef50956499c39a809f1d92117404892a317e64f8409486790f16022c772821f04564a3c7738e19074e074c29ad4c510e914661e18e4b0ae615dc1f983b90822580424392ef1dee1b2435a87bd1dca037429a84ab013e3b24a6187bb105214647754929845e4a6a29ac5730af2090c4338ea684fb14d413e47f78e6e2fca29ac5730aee0fd41dc841107a21c9caed84870a6a3bcc02786bd0c36184c2ba86b51dea1d1c1f3938d0cde1a54074942d29ba10d40a48e4b09d6037c98e47cb8cee55623c5c57518fa5622273c5730aea2acc7038e971f223e5c39a83091c5d031e00184e7018d1bde10582512a19139e2ba92a31de2111477985730aee0fcc1dc84110786392caf987b52c024bbc36486b509564cc41e18e4b01a600d41f99601090e4bbc02185730af204b477a83dd0dee3aa425f94a502a2081c27381e70e4e3b8448682151df51bde096812302521fa472580d3006a03142b9857900a24c94acc92f703d21e2c16d8ee11df61ef49758ee51dc60844af840c780061bdc06347c98d921ad49c447bd8ae615d43e440c78ae615dc77983f307860ee47258411011e034c05887b10f7a031a3e4c68d26951efe17d8f468f170f7c3f480470d921ad488784ab1dce56147708215294a3aa470282db05f651cc77146f78006113c25e8ef704fa15cc2bb83f51b96576a2b4cf8f097e3b0a261c3630ed5130660b8c4306c62b5225ec50d154912e634a85ec801b1b2435e84db1f0600347c743d18c3615cc30985750bda4ac434a43c38ae615dc1f989dc86873b141a184b9097a3ae21a1cf8109823afa18fc051020e0f0a13ecefb1dea3bcc35e861b0c261ad41a1400d9f2a3b0c39a84bf1bc9000e77780031dae09f418f40039eee3bbc0ad80031d36027c0bd8e7b1e96396c06a800d011e3ad4057431f863e159a1a1c7430d1e1cd433b8bf2863f3bbc18f815b1eed0c7e0018e9b1dde060472d817d1dae3d2c006958f1e9a1f4406d81b485671af4364825b80a2015426d41f1809e38a209bc0ff258103ee3099546813f013c04f40118aea15dc6c7400d8486094c1288f0724263cb2001c00300223cf4089821704263cb46e68f06800703ec0088f3d02aa000c75b80f7026e04643e5800c826f00441598f3c801b03dc0248f7500223cf40aa80370aea15dc3df87c30f924bc41eb8f8b07b63dcc1e884b3026e0b6c16f837f1e39000e07d8f7500223cf40aa803700a207c418f87c30f16000c73d80470f4a1f741a18f07056a096c08c8ed701ea00340ea83c319ae396a1e1c5790aee00f4261434381f63dd43c581f10022000c73d81130d961ad416980110226373479680471e7a055401b85730af255940f48f7d04864b9a001c31f0f8601440088f3d02aa000c783804124123b5c07c811905670acc7a54003863e1f0c1a18f2d01f63dd43c581f100a2004479e8155006e0ad412d81191dae000c00692090f4a00f43ee8e5b049e07521a1c0111e7a044c6e68f0704b64db476b431f81f61f2c07d8f7503e2004479e8155006e4bc40258f1d063e0224949431f806e03ec7ba81f100223cf40aa92f1009a3a3c7b940fb81f6)))) (q (q (ReplayFast.packedGroup 6 0x391c4c3803d0082233448a80430b2625bc020807b00324a9c0e991bf009600f47ee804323a200fc85486df052601e403b8033002e0054065813f20ae3d4c87a80d30626052c524916307ca083c9944a4580f601e47389591067e00fc01e8017002a29141c0818306ea05e2738c60f131939be38f83770f09391637194489c7f08d448a4e318a7a2c464568743110a16e45884aa5a78e2a4e2ab83cc94a7143ca844a4d8c7a2a4a307c60f1413391c4c34a038fee0a3a307c78f0c1d265e1d2896e8c1f39bc3078aa51499183e737878d0c1e23e601f804312ba2604a74874a8c1f1e3447c8e6f007e010c4cb860f141224fc48a898106ca1bacad6874d1405282601e80411199183e737895c8827104c20d951d0c1d265e36d86df132d280e4b18e4512d126763338fea91f339bc4ce8a4d140614a447c499d8ebe39c43c68a531c7e28224cbc9971c622672737ce6f14ae25ec73780430b2625bc7378e7b127e1d7c036864b1cc6245273dce6f0ebe39c6036864912a139be3c68980948b00fc01e85210319284e01f804114262912736c03f008206f492e4e6b8526387a733c5110dba18fc95588ac9cc70e9428a8e5e9cc31ba42cdc0410086193c2cd4c7d8082010c63e4e5f9a42264c9244e5b8e2a39262eb87429c8f14cc01f803d03190b5614c82d48e9b00fc021874c9c8b1504a114e438a5a0632720cf85249138fe29487569c63010402186f51c5319142cd4e1f8ad64cd270cc471275a4fc26f9c63f26fd06ae0d581a321dd379682881a72019378e8a1904521c505d60ba84f29b97469cb5490a699031b9c3b84c7d8dd24f62135c65704d531d6238836b0e0a1d5436995670ed258f2635d14b092242723bac3c50ee9241e32089069687074c28783a523b12a9629688f8952715ac3d187ef23812776370936493672ccc1af972c86970a5437285150c7e0d2a212c725037a0a6421248e9874a49221a5c36125fe0d2a16ac32105a91fde299880c8f7b153c2a88a1e83ff57742d7802f03fd1db6af98445262914d611183f10b5e17c21f6c3ed2de514be1bb8786895f18eca94405f80be0f0c06884af1de60364ac08e6a895f0f0c02f84af0a5e05ec76482b10af215cc1308003073610f453786cb02f618941ad8eeb0c261ad40c0876d0aea4e7c0f88455251e04845c58c6b06c2386a297c05f078614d2257c05f0786000c1cd86c90d6a1ef40bf8e871dee12bc249852f0a6b3b9406b949f1cd514be1e18eeb1d0e017c001839b0d9615cc2bc86b504c214bc77082d70a6a39aa3dec05f07861b24365811103e20ac47644535856e03646258ef3087a29ba297c05f01a21b2436581f126d604420f8c03d0af215dc0f8451d89224a1a26cc6bd0d92136426d405f8a6a037c1e186bd0d92017c26d84551de5017e29a80dd07861ef43fb851d1dea017c754451d80060e6c35e861b0c46184c21f845d0a5e156c28e8ee50f0610f40f7926709cd017e06e83c300be018c00185730aea3b94778843d273e0e2c25f928f078e35346f18837074a21cc27247f78a6a037c1e18ef28f7f106c2468d3a8f7b15d42bb83d48a6b0f0c72544d987de55b21e1c3c301b60354721935d1cc10f0e1e18df30a690f0e2bc83c30aea553c06a8df31d02115473e8003078610f474185790ae60984736857f0d7a15d435a8e6f0b4213643a18e1889b310f439a8e8288ab15d42bb960a887b0fdc3de43c39686527c6e543a781b60274a3795ce86ff0f6c978427f8ae615e4abf826113ad019656a87bf2add000e03280030ae615dc2968531077909c610c8211042e3c44ac28f42826f08bc96340c78ae615d42e185c11505027e0288136811b1b8cb934065818e000c02186c90ae615d42bb86b500ca0fd4aed83b9090e12ac9f081290822559404683c302f602fc55283a7121a17c49428051009e011402987270cde335c29a809f1f123c3c7c08e811e460f6c01c844508a9027e4748ed9031e3aea046c0650d9215dc00185732bb64f84ab286b50956048c09483f50772031c3118613087a1fdc3de8dcb013e09fc7998eff02b602341bf827104123c4a046c00307ea184c2b985770772188c21e8575011a11749c6427187ea1ef479985770ae6576c243857506fe04fc789956d1d5e012c92782711e5d023600183f50c2615cc2bb83b90c4610f43de80c71b96576c0918411008615e4acd8031011a4ffa13fc09f018e019400183f50c2615cc2bb83b90c4610f43de8dcb0d92576c35a84ab0246104409480430af209fc028813f006202340588f4d0fa213644ee81b489b30fd42b98575271a2a4ca31427f8006010c03283f50ae615dc1dc86c90d6a576c255812927c255943098623087a136404f80c70f7a372c3fb8411090e15d4ab68cd7249e31d475f8f0f049e02dc3dc87fb04fe3d044d9866f032e063c9748e8126d63b6a13fc5730aea4e34337827e89b31ef42b98575040e459c108820b0be23c0426c8efc98eb55bc3db824f1d5609c478547b79d6a02da04fc06500060fd430985730aee0ee4311843d0d92576c9f0809f1cc509c61ee8c42813f000c1fa87bd1ca2559472682110fee027a0dcc1b504e209da04fc0c702b6000c1fa87bd1b9615d49518e5f009a0f749944065818e000c2b383c318fa019406d935d1c85019600180430ace0f0c36486b507e6) (ReplayFast.packedGroup 6 0x256c34e8531121e25e45038a8f0e261e3c4c54a5185260af2503c33d067627a66e385669057144441549a3866e0e1a497c039006e0d84b954911a4e624449298a06922349cc93a8a8b122200dc5288a790a3e5c4c40689a3125e3964ba089e906122eec73d4a51a4ea2a2c01a8039138214e45284e7b852a0232738c03900761b8c2c2482b88da20aa736c2bf1e7609624c9c993013d1f8601a803b2cd5027e01c803b0db61612002d477056e1f843e18004802b005404f42e1802a0b820b8c01502e1398600a908e9cbb00549c341db802a076a18bc015062d08fe00a823e9cb30054ba84e47802a4d0a71fc015267d377e00a906e9b8f005493e4d31802a58ca659c0152c6d31f600a96249887005498b4b95802a4c2a14fc015053d2abe00a94aa954b00549db468b802a1a2a54dc01524d529b600a940a94af005498d4a53802a4c42197c015065d292600a9312880b005420244dd802a1372522c015258128de00a928c946700549424031802a00c2045c015011528be00a9270945705446214a27973a2e542268b9a94431b043a34a1d94fe29b451c844d15392866128824d1fc1029e053840e94271b6c94c4a0984064fac111874893db1b2435f86c50d6e5cea4f5c287196527963708a5286ff01341bf49318ea624c213bc0d704ed1bb670386ec93c70d8469849e18c765b2a124c6dd049127662ff944493a71b7c7b749cb8dba5c0a437c6dd10dd023631e808c80f7114403d452f8e3a14ba4d9c23513651f2e22787ca8987190426148878c3e221a464c6e111911136331844c938f18ec91e49c18c764d4a4dcc54327e126d62998dde92a30d7c4a849b18c765952002c14b00091d360d0874c8f0f1c743c349ad8cba371a192c1bd0649265e0de9132931b06f44f14987837a537a16bc1bd05ad0b4e0de82d28df706f437d475788e61d5a4c0c1bd296d25ee0b1874892eb0a1cb1641b38a9a06ca4b7c7552c7925a637096a292c706f4b1f495d8e9e5b124abc6e3149125463718f3e8817185c205494b8c8a57ba4a2c6d929e124fe36c92be8ce71d4c33949398eb658c208cd5730005005e0de950a801718d4b56400581ee0462000c417000a1ed405880010016005a49ac58b124f16bc9a2458b837a162a1bfc0e306fd0b3e20b82ce91b305dc46c491f8322408248dc47305a124560ce81af21d123e6105938104ed23b635886b709b511ee02a805108f623023abc05500a223023a6c04f00a206740cc90228c53015402791b520a211148d7460f915a53fc62f44a3837a128c95445db82c256c4a58813f028a1344a21459b8006396420b8f6a8b2f176c54d40fd84a203f22c9c01526e90c660aa82b50631135611382c72a46534221dc3e10076038c0ac87a4881311cc38b84d4871f168c314844885470c1c151830a85ab1b4c36f88ec85a31bac25542cf81b6573a03ec3e107d248b203dc3fd0cbe112203cc71703f901de0de82d080db005493e93c480870054028891a80831b7428892ab2c9900f601484092cf25d3a019c1bd06fa0b3c1698225038a079200dc5d90d1d006600a906f0705005e01d841707c24e8200ac01505aa251401980171412006436d975b0036282401e80410f262454466897a807f1844310826e8037006c4c0403394121da4286801505aa006c50480190db618e40de860f007e274c4e580330f2627044e385bd0eae26b4b808513136a1d344dc403f8036260400b8a0903e61e4c2868a09002a06f44ae897b0eae1d344a8851312d1005e00b894a8033005c00a8019007e295c4f5403f802e0064021801513c20104a48864513ca1e4c504401b94ae005200cca09002a06f43078041008626344b782d52922166c9ed89450c2218bc3228951122a38fc14b897b06c61e4c4c088f92c4e1b7428a838e802f39b400ac0191c8e00fc4c389511272005403b8e70802b005401f8e471272261a00ac43b1ce20ddc03c8017027e00fc019806d00fa006c1e78019002a01ec4ab895112ea258c73083c5026a25bc2f896cc887739c41bb894480ef00f402191ad2c4e184430f843b0ab610fa01fc01512f5006603b8015145e391c51b8e71006600fc00c87931465006649f8e47146e005473880330b26249c1b28a2b0ada1b7c3a7801900861c4c72e806d0c2228743c2951b29ee1c341b4837713b22884b1e89b0807f01dc5158015145e391c51b863f127e1b7c738803f0082010c03d807d0be2289c2dd87931466506450c83a52e02476c15b90bc8b270104021807b00fa31f432885f50b2d01de03b807d002a10442338e711c8e00f400d804100f6261c4bd84510b260a3c48a8793130201b401983cd12c625d41e28ff523ba093c8fe459380ee01f400a841108ce25ec22885931c8e261c7388935123e1e4c4c0941918fa265c4ae493580ee01f400a841108ce25ec22885931c8e261c738893512731e4c4c049358e2631f44b783a5151e257248fce71002a00f4020807b00fa247c63e85f104ce0df4983491f9ce2005403c807b00fa17d478d833e8b2724fc01f80410086475c85c82b7242101b6389807d003600cc1e78079002e14bc2ab95268067006400d807d1e362a948324015948a24fc723806d0c2200f402088cd0c1e00cc00a8593155e24d4a97835f13d9164e3078a1306ca247ca978938806756447384015928a)) (q (ReplayFast.packedGroup 6 0x3b5e0cb936d1f5d391e1508e469d8b0dc45b447218e42136a761c5c32929255e14a835f13665ca44ab4de5a08645040d190e0835343348a18197205d06966f281a9032606948064de59bc606440c79016835726140d5818f032a408a4c2c985035637924c2d027218a06c48a7400fa66e1244003800f130900061f08000875f0ebc0184ebf88e24e1475e4ebb81da36da71bc71108e2144cbca46e78e2a1b9a279c4710a8613ca27dc62b0c42155427d4247a7b6505c71b824707ea0cd4529445382a212fc274415587d6086c39d95fc823b055415a811c87530f841d484529d7303c434683f708cd10160e085ab00a60fd42c692972efe1014ae14eb7897e03dca534eb596ee0c545f941ab832206aa759c0852e913abe37295869d4b40a489e8197218d28360e991c1141a3182303c46b0e2250721a3c607068d3a6e098848b031e065c81c4e97852a0a5c6094e8f98020a5c60a4e8b81d2022a741ce831f6a038c7d84e8381be036c8514e818b1a53d273fc401256939f60298223011539ee0e281e8975b197c32d8bac9c9311c42368b1e9c831b843728c72953f0d7c54f4e1f8e2a17c251fce45147e49226edc253198b15fc5624c93810602241474c8f849e3fc2645c3711699320601d8039006a3f7a613cb9306e22d9a59ec5391a852aae93a8d68953f0a54a4a94eb0b72208440f8749116a20041898e40951700a40178240950b43640cb903a94f332141498c1494e330741498c8a94c7324c1498c2694a311749b94a4388ca118c51787490d1a0e124eac337070126ae10b932892d30dd43c349458d9e129c1cd8002927753bc44247458b762cca15ec2bd27d24e645b2465583ca0cccbd146539f76065c7cf42bda4ea0af22fbc5f7254d0af693982bc8bef08841118744857b1fdc15e435d874a4d8c63042bd8a664fa415e8b3d06ba4fa45a485f726b62c4a2fbc16727d25c6c5a285f71676594c9b48b26857b4fa415e8be886bb1dc43b986b906b90af69f481d30caa059c15e893b26d21dcc6ea8653136235e249dc2bd0caa059c0e9971b27d224ec9b487731ba2194c4d88d7492775c8c2e18b3311261d4c0e9856b27d24da43b98653178a11b44a289b119450af60e986e32e3617dc9f48e111c2a170c599889d100a5c8c6628293062a0af4089925314ae58742b34655a7d22fec1ab971b0bee4fa432a8e1116ee0a4c382893b0ea61cd49b492531ba235d4236850f12d124ee3a9856b1666224c4a2846d26d2374232ac35703a61b8c9f485c3166622744028b7d05260c5415e8113030d17de9f489ab055a05dc72c95430a4e3204afb97410caa01d403980711276234454a8aab155a27542fb833f03a6170c18a91ce93574fa40bb8e59257226aa512c3e30755284e56d83631839277eb5f8a98938b0a5470f49bda91e31bc3728dbe93432d941b68b4e933725e403b829d254d264e1db83b90dea12aa4c5c431076d20c60ad8830916f19f407284588c0b15b41e288b68c03113c9d144f18c0a18042784985aba2105ca66497f8ae61ba43674979853201da4b9c03702a603843ce496d8e2a175437487448dcf1b9c72449678cc22a7a4b0c51108020104b4185ff2b81256e323868e843b0874b59409b8136030a4aaca490d290786b1782390536501432881e102f609ba4a7c6450d2925263a98dda92870304b4093c4927b00d401d82cb85963fca497c3751eb117862f0868e92231c5c911490f8dd6227e389874690570fcc3f0c0ef08cd12f61f98466813f11942b3405b8c72264c509405992e624444c2897f013e016402d898b0e2643dc4b6405b80b612f44b645d18c3e323a25ec98b0bce1ba44b9803b000612f42e889550aaa16e44b0844d12cd174637486330ba11aee387886e8ba346b41ba83770e2650a43a383130ac2143401b8943127a252436f829306c242ba2d1c3c50a9a421a25ec7130eb2168a02dc97313161c4c02d85b9097a17844bc45a38a5e155c23e892d24d912f65128a852a0a5aec531844d14e1016e38989732832016c5428a432a0a5aecb5e959114c629c44ef89bd0e1a21ba02dc71321ed01664aa897f013e25cc02c84bd00b626f433087071bea240447f88a50b4616e42e887490dbe0cdc4cd45d18cc21c1c01c803710024aec2d185b90e920c4c19b8a51133512f602d89bd0e0e15b401d800307820f145318717287210844cd8a710dbe0a4c2a2805d14861bac850847300f20cf426d813f24da381401594e71d1501763a7846d27263a7202dc32d0e322a3c52186dd0aa2016c1e083c514c6108425e8a7080b70cb438c8a8f14861b7433087070e92515c2dc899b0b46228496487ff1d3a24bc538954313bd01663c7897312fe1f8437480590b72178402d88971389016e47392bb11fe37d202cc97f0dd21aec3c789730fc2027c02c8df5128501662a583c50cc21c1c02e805b120223fc452886b0b461744448887900b204d44a1405980b2017426484c708d613aa3f0c9610dd21c5ca1c874724460c4c196878f007200dc4e289a10dbe0a4c15e87fd248237d225ec82b26123a72210c7172a25027e44f8973121e18ec04f889b108e00d401d895507fa1f8425e8420921f24444c2489f92e624444bf8985129e243c31c86db013e226c43285311056224c44f89730d3a25e44b3950f12c238344aa490f8a62) (q (ReplayFast.packedGroup 6 0x411682080d31f99323e1f591b0849b09348e98c8f23e940fe0ad814d22613ebe06d80d51f5d3f2e06d80d51f5910fe35f84a6875f195c7e592d9087e08ec11b83aea07340dc81c42d188ea0b4281dc715110d40e6a038b76a06f0dc45bb4b25964a2bd281ac6df0dba314a819c1bd29d93fb663f8fe986c234927f1cfed1f8a0b7c7f2424d849a3fa412991c69917480c8f382df22250936128824d1fc5304e0cc819d203d268664589a118253f9e0778fe6a0631b7436d86df189540be1968748a0570d8c1b28c188c871904321502986de0dc464850278d1a0e1a079c0bd01e50b161628e3aa04b0cac194808aa047404480ec36f169e0d9455c501186de2e42617cc2f06c2338a807c56b0eaa0a54b2b9248938b1d544e2500b849e458a193c299064e514438c972ea00b04bc52b50038dd64ee27fcd113032e41b2440c23700610c1e20088812f090a8e1bb9307054647ec1834ff58c36184c1e8868e87bf0f7c1f283d921113e167cf8ea7020e3e127f9d0c92056065c89f4ff19fe206640cb907a9fe344840ce90209e971b6436b8c50892f11b424b46618cc21c1c2064f3f8baa1642686c297052a3022670cce115fa34347318c1c8c8718e456243498cca190c11a94eb06924c1435193469e77442479f9137032e4232542ca852092439c0d19146950b2a14819819721a12a160c8818f203526160d58985150a066c7a540bb82d23cea000c0df000100f605d803c8edb0f6c3b64fb3a0e246ea102d3eb040906ae0b381aa9f231d4cb71445387ba114a531ce9714c50c66109831883ff08b40ff4277841609da2d3c70d0b4d3c461f48fb282a7054c788498b87e6262a7bfc209294538fe31d96aa8827190c2094b95805638fa47cc04b11f10036933800c871f198c1c7476d81be1db2395c7530e5518ae3158b949ed70dbc6134f3f8336067c8104dfb9efe3daa1efd08507be42026eec0d501c241826b0cd611e7d364e6fd8d930a8a15046c54d939b26152c6ee4f8b81aa036c7d14205a5f6081414e80769ebf00dc7af4f478c6218dc5624f3fab2a359278ccf1923793cee23681749d4b3a947a34281850a0a041644f3987fe01023d6c7ad22ed3c7e36e95869e3b1bd432893f28cfb0dd41c146778cee19f48fc44ff832e4152242c4ff2c8d0e561ca84849cd30be40d242b1856239a2752c0e11e3d378e30895e89abb378c79f4d41a732203478e812e923f247c6a081911e71350681a818f203934f61968377054534ee6a98ce91942561c6ae4d2d9a7a34b469d844d1a81206e40d8f910322063c80c4e9b9d4a247c74d8f3a9d4b19f47524e9b9d3606440c7867d20393a967528e9b9d3606440c790109d3740fc0d190dc923f43a482581a32291122e7c58e9b123e122a2efc5df01151f2eaac87cb0cf23cc27f5c199033a40527ead0ed035e413a78ccf191faa40927f3c09901853f862db906503924a0a21bc6130c4610da7efc6130c4610fa7cbc6cb0d923e5a0a1c0ff028532e638187050e0232e27eed49f03493cb60248f2c9fab066c8484f8b9d36435a4cfd1a1133d3dae7b58f8b238608548f84e8b845a3a2a132c6130c4a09ba12fc25f04ca18b27e5c61727e93eee308970c9ac3170c2e08d609f6b08d4abb42c9ab8a0b240bc4e7b82d237ca155ce7b055625fa5a3cb4706c22c0a7d9c3e507be48aa7d8d5bf2cb6386a7cfc0271f3d3cae01b803b006a3eca77fcf2b1dfd3df60cc819720f13cb60268f2c9ed73e2c7be4f358cde15d42f6929c9e5703847b54eff9ed6039406e8fd49d4f00a4b394a6f94de3a9c56241a98006099c7288f2b1e6a376c77f407d87b601f20d2c1a903493eae1208f9f805605e27cdc47908ea5c1a151c71f05453e5e0888a449eef01247bb4f91a062065c8674f4b833e402a48ad01d122a447a6f1c0e11e9506966f181a5204e06bc8624f3f9e7e3d2a0dcc0e103713cfe0728f3e9f17086410882171efe473a7becf7f1ef93e1627e80309cf739ec0f485790d9d3dfe103953d1ded3df6109821b23913dee0b980309eef012c023900e9eeb1f740ec4f7388e25e527b7d2510d8250827a0cf6f1e813c2e86a8197206d3bbe2968f0a9dbf3bbc76f46538ca63f2a745c04f1d153dc616480c29edf3dbc0c8818f20013dbe84a81a3200906a60d281a9033a06648054f6b9ed6036c0718fe69ed73f2c06f91789e8f3d1c81f80d31f953da67b48f6f1ed53d4e7a9904a9edf037c06c8f9a9ed73f54069904a9ed3036c07180d51f553d4e48a919a9e975224a43905e9e173c2c2b3412587e604927a3c0db01aa3e7a4b7c71112dd04960778124879f0fd41c683ed0baa0f3a556c9890cde381c3c98aac99671d6433584fd1965052e0a9814a9e83400c84e819721253cfe06b904a9e7b10c4adc4f3ba06a3ce60cb90d2853f014c14f4f2f87ba3fe2796c047203533161278cc49e3f035c06e8f9a9e3b00940614a2b809228aa78cc19f032e44ea14fc29f0062070416b414b82ae052c8754f11829a056c84c412585920492785c12d031a061c04c93e109521b3423b83f308620494a0283b89e0f150c5604f01899e051a2c8c6510dd2496a250c59109420efa77bcef71e02086410591e49e033bdc8f0820f23e13bde106821b042e478a777c20f043645aa76fd175041a461a76dc62d0a024fca76cc15927ad) (ReplayFast.packedGroup 6 0x3f9c13483372ac907c6364800307361d2c00786bd0ae615d435a855b0a621d0caa9822f271a119422a960d00860d0c5178185800615cc4fb8a3d074a2992088c6bd0d6a1d1c007811102c61af42b985750d6a1d0caa9822f271a119462180431f11044635e86b50e8e0cdc00787270d7a15cc30985750af21ad4aa88111030a14cc3a19553087a08bc9c6846508aa010c03283d900be0ac402783312a7e0b8c66b4111801e03bc36486bd0d961ad43a19553045e010c08881f105610f661ec8002801f1af435a800f0e8d0d9e001839b28f23d5c72b8e750eda3d4208fc1010d8604bc0be82a6801f003c08f817d0acd047e1b381890a5a003c19b811e904f3bd475484531de1047eac283e10aea15e4954805f10520cb4a9f913d095a0ce408f837d104e06640c78ed4904f3aac1048eac895b000c01d87a526523d347798ec92bce392a1b3d4e1001d0ce677082091dc5047e001803b036a4ca43e88efd1e9a394479882cf1d99003e93383671e460f8474191470e4e15cc2bc822f030606d43e887d32662003cab2959d10ce0ab419c92f704864504519811f1d423a7c2298e84823f1f04001839b295a370c08f400f87c21c9c001803b095a3a34025932904123c3c7868e89001e39321b3d2670ace05fc2b38613261e08bc393861b0c4a1b2c1ad8f3301da3a5419e832d06fa589c2988367227e3dc21b3ce99228e1c9c001824325ca02e4aad9039148a03d41b38ef5266e3a1a1b3c1ef078606d43c787d115fe209c1b3513faaaa324a7c4c04f05613a560018f5d1d2a55ec7694f338d7a3ccca1095649e6708bc30d86130d2a552c9748a3300ca159c1f087270c4a09a425682e319ae357429880e699af451c393800300764bc499488791dea387499c42e380063bf41718f329053335c89f415d82ba20a477a4f2387c21c9c0018ef51de63c8c74343e180060f841f18f88a28f564cac64e838e4e000c1e18e831dea3bcc791c00f1c953a3639380031c9e3c8c790800f1d193876001839b1c393db66dc8d831b9211346d94e998e4e000c7b68e992af63b528a1cee11dd6392c6ed8efaa2831af430d86b50e86490c974415d82ba056c773513f9dea0544754513d80960124756513b9e4208247864efd8422082c77e51378b42299a899c32112f1448e30d861322461a42486c07500e62432891d33b0d2926363348f8089a31344265898ca2431a0ca63494f8cd2253a88fd3ed16ed192632286492976557c34b5109851a188430c8a490bca1a3c1f9970aa19343246804ff382b23fca86fc75b2511404e32296449fe7053c0ae90ea86233fcc18890410346437a188c191031e404a185c311061543de8778739240d43be39b873524051bce379917ca11f021c044833ea05b432c0cb902c9f031a5ca67869487b30f641f18f808cef19dc90c867923e522de42d88b699a31c1466841fb83f6423a876c4312ba5425638b960f09b527e630c89f8a11f16bca234c098dfe1c2c6044f2b8d9a136a788c47309b533463808cd090e3058c438415387d60f8c90b414b82a6052a666d15d22d208248af4c65a18648ec248923298131c1c666493d981231920a5c14b211e054484a45df927a016203ecf2b0f5201f42ef8f1124712b8657091b307c6468a570c3e707c24692569cad315ae2b840f98ad08bbf0f741f1922a808f012402390148bbb17742ef500b9f9e402c8bb4b2996520d6a0f1c22903c516a62d4866ca1d32f0c5bd81f317212f865c68bbf03e62dda47cc5c10b862f8206bc0d711f1438eb9e92e09893074c31e82588eeb1c343ba4c1d8f220af2604cc49183a07cc60448e5846a1d54b4d44e389c2138c472873c98b3315c3c98c5892af255ca4a45e18c8a178286ec28f07050ece37485e70765436636986df18b139ae3888e6aa1af4c341ea4d739ae61e446bb4347878a0d1a841c5ad0e913b0e76185c312af0da44ab4ebf8e1a0f1429f8ebf09c22e3a7d8c5b9210537e620083ff19b51ca66fc87291b6538ae7d88e2aa1a32ff45fa90cf8f222fe257fcaff17f943363a485ad0709341e37f87091a0d43266e982e71969431e3c68d348b2f022c5248596a18b0e6c79f50b987fa18d496150b5a102157a857c46b1389385670887931c290e4e1c980a6a15b11c4381853f078a4c7c75f8885114a1cd447350a988c213e2851c6df1be5427647f88fd2dea24c2188d651062142662e18b32a1271b84257438f878a0e3a4a2c2950db211863aa8460854f1af44a2423d88d652f20e4c1c90bed073611e82a70399424630b861f0d1d069e8a081a721c13e367c697748def023c37b508f82a6052c8524485850e5d82087c10f0909251635a86cb0d922512846c38d2b71421e365921305ad3eae0528faaa10b037410b90848bcb17942f1808a8387070c9574c6f98de3194627860f1869421612887b301f9420625483f327b941f638c87470d720c32609c29905a517be60985eea0f7007401080c104820c3a647c3dd191d41e61f283d924691cfe3a0873f0d9d0bfe08482ff028d41c60c8818f202941be11c93fc9fe341f48918197233d129633384a50d2d373e09385e91491343614a8fb48df31be46e74a719a1a29c27eacff11faa4672830c3212551417e5178386a0ab0a4ca2046f98df2123424790aca0a3197423587090ad64e5a825d0b5243d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c23180650aae039c17c805f105255bc06e86912e96553cab489f725e221e41fc882681cf00042b38171001a117404f861b14ae037424240658002159c0b8800d0ac2115436182a70d7a186c36486cb0c2601942ac84db02be38149548c430646037403b82250d210376007933b204d0196000856702e2158422a86bd0d92156426d8187063e0632006c0010ac2159c22a86c3054e003c00185730aea17b403281ef0aae037417c800d01ce12347ae8f9301fb1da471540e7801e15d42b985ed01cd037600785750ae617b43618001054e037417180e781523db43b48f6681bb003c2ba85730bda1b0c00082a700063e3c7ca8ea3092202a2032c00f0aea15cc2f686c300020a9c00180dd01ce12340328f9281cf003c37640dd801e15d42b985ed000201947ca407d80a20154007890d0566061428c857300fa0042000c00100aa014435e86c90a6214b406e84df14c903762968531001e0004486805500a201d42b9855b1fea0acc00881850a3201f6063811915190046159800f121a015402885730aea29a45448a9706121462000c0010ab6037421e80f100fa039c23182872e962924909815d2ad2057c00840e7800203742ad85210c261ad43b7843d0c361af43c181ef001e0442008c43d001e000c01d857500be1364a1b801104021d2c1a189d71bda5b24a41407d8002037421e855b0ae615e48a3807d08aa58341ec874b05160a1c0f2878b01ce05fc1fc826481cf451c30d86bd0f06003c36486cb0d6a142c1fc8ef51df23bec39a8d9281bb000400780fd01ce186c35e855b0f0607bc007800300760e6c31285730c2615d435a85ed030203743b7826d070e56140d48a6f1432381c1388e2b1f2639941f1815b04a224dc9944111ac1a139a07ec001001e01f4073d123070d01f630d86bd0ab61e0c0f78533001e381c2ba85730bda1f2400186ed1c5607c2032ce071c5500567038d72800314b4298853307c2003c00185730aea039c000817d00ca005403e80fd1de6392c1328ec91df6105c90980911ac2090ca3540fd81fa00561f0800f0c3615cc2ba85ed256219bcb218af707e2484c3a5811102ba00540a0805f067212b2088c00f25620fc43a585750ae6186c2f6964324262bdc33783e104c2017c41484ad02220ce2130d0611c0904461e18003073612b431181b521761f441048f4d1c9e3b2c1678f2081fb0f0c0ae83e1002a50dc10089f7227a12b2032c00105c205f4073852d0a6214cc007857304c20d9c0328e4b1dd63b2479a8ee5210a3b9a032c15d0c4a184c136811107c206d43e88f4d0eda01946ec8ef7095a012c7278f1301fa3b2a032c15d0c26186c349862504da04441f0800f00060e6c2b985750af21ad495481e91bf64f0c03284ad1c5609f4198836112410d9e13085732b0a06a413886130c361a4c08883830f96019408fc2f71c0901961f0800f0ae620a49e184ad02322a1a000c0e70a5a14c429085330d960b840c18065000201f41698dcd1d22186c30985650d1e14f457f407d801e000c35e861b0ae6184c1be868f0f0a07bc7038ab30dda0e946b94001a28e0f8400786bd0c3615cc2ba85ed256219bc9b6964315ee0fc47b49583210e484c1b3862300020df43c2859b204607ba032cad50c260984312826d0222451c08f8265036a1f4c312861304da098408f861b0d2604448a38003073615d42bb85650f960f442ab83d50f16019403e43d1801e07bc158ce0717e90986007861b0ae6184c2ba84b88003451c1f0800f000615cc2ba83d10bda0fc43378af70e9605047798e4b1c3a0ce4000414180060e6c1e1862321763b6472940a9801e15cc2ba8dbb0151039e29685310a4214cc0c0817f05c2003c30d86cb0ae6184c2bc85650a7a0ac413082d7148a59a40738025198a3a4451e8aff0d1e3fd42dc8087028231bc2ab878d03dd331607385730af2098436582d70aca14f435e861b0c260df43c28ebb03de1a3c2dc8ccb198a1e348084ccb9dda3b540c88e78998b003c001839b0ae63a546378b4720460d7c1b295751a012bfe00785730aea17b46624a458d9615cc2bc826105ae03b41f0800f0c3615d405c9643148a17b43c58aff1d223316ab4827d18dd2bfe9cf9147001e1af430d837d0f0a07bca5a958307f2387437643f9800600ec1e1932885631594170800f0c3615cc30985750d2a2b541c185ed07f2039c158947f05ee155c1bd43f980060e6c3128613017202f41348f97044e010c1fc84cf28fd2866007857314322aca28ec0f70a39188e3118339036a1f5442c84592275188e001803b00d64ca442d84591de502a600785730aea371200ac6230c4a005493480a895ab003c30d85730c2615d434a85ed0f96482a483c363120d29961a18184947b000c2b98c51186e0e946384a2b891a28aa171c2e3000528660018f050afe3d9a4fbc9f70436083c78a49f79e860834793476d80063d5c72b82cf1da519ee0be898486631b2c2b9807703524aa41988a190cf64f0a0a0c14105611d2e9cf8ad484cb0994001857322850cc600185731cae3c146628f6681bb0f0c77280dd1c950b8e24684931d4107c66658f92823f000c1cd86130af2089c9f1411187863bcc0728ee4801f1af435a8747001e04440b18337023d003e0f8818d001e1af435a87432aa615cc2ba938d087a184c22e81110c4a) (ReplayFast.packedGroup 6 0xd2c68d432387fe0c8c1f08d2316ee4ddcb7643e187fe0c8c31a865d07fe40a42a488ad09be103444287a10d461c2c38388450f5e3244667823515ea32b4228800b13c20e6c79f8cc88647340465a81692f0d070e0e1832307c21b743c78e070e320cb43a487470b721ba41a58be287c318fc1ff85490f1e33f40b4836f24f61e341b08bf328ae1dba191c3230dba11b42a4878f115a381c5bb90370f424ddca0a890327f6259ca1e8b8a86470ffc2a4878f16ee33f40b4971e835b14cc0d68bfc848f35ec6eb871928ae0cb464187490e8e1b942dc86e90696389a0d6c1ad002a14b429885330a1a2f141238d7519d618cc1ab8c3928ae0c8a1abc1690dba0a541b0876b008223ac3069452848f2f1431f83ff08da0d5c1f081692dda0104442888306c60d8445a8861048e31fc5f98b452a0656ac71042478c7e0ffc0b4804106c20d8cb9a879321fe38945a48299048d0f8653e83578c7e0ffc36e871928ae0cb43a487470b721ba41a58d1d18e605a43b6434b87fe0e943078c7b0a7a5e5a0d6c0150a5a14c429981ad1af63524651954519d621bc14b81690dfa508461c8d3906c225820d6c53317fa005429681ad16ee40e46928dd1154221bc0b486fd069650d20d6cbc507c24bb431f83ff06f627541ab89a1035a309c3b6c36100810f86733879306f62fec4ea879486af2e4c5b2816906950ac63078e26802b14cc2968531002a580ca1d837306ae51741c1838102ce08ac14780f10aca0ac470390cf05d90ac629e850d28fa0ac4a1887a111ea1cc46bd8c391a422c4a158cdd71a92314c59383651be5005629685310a660f843b680150dda152415884df915a1e3c3d0890309bd1db65fb853307c21b3e9768bfc87c314c4299850d0d9e1db43c187850a922e7c236865d0f1e32841f08c368f0b152423688ad0f0a2ddc5af86e50d791e163c7865d115a1e844818d708f071db42968533177e1e3c5e1476f989a1e3c628476d8a622e9428685330a5a14843678bc523321dbc5b286e507fe11b45fe8bf716fa2ed43b686331d3a11444428883116a211447d96e1083a2fc48628be88edf14cc29686cf178a1cc43b6c54717691d2e29085588e7f420c1c3473197fa2d94567870186ca399a367c52114da3dbc19b89a3024e1d2454d89228d871b0c44146cb980207cc61a46c988da08d40f9890b0a7a150c9688d508d871c4c35046bd8526505235dcbc5172607cc5be458f96f21c2c6f88ba117b610345e043d19d720f4217fc9ed2a2e051417f874912fe55220cdc19b0b1e1cd44538f188b1f066c39c858e8d6b381c70a469386fa0d52342c16924f5000600090de89a30004268468180021a0232ac0012241193e000907a8c5b000439f425f8002097a312c0012065188e0008f848c370004ae4461380023c72303c0011965180e0008eda880b0004202409b8002026a2edc0010bb5166e000977e884b00042124579800249b22bbc00127e515d60008b9489fb000427e40a38002028a24fc001093d0436000810c85870004161457380024a7a2b4c0010d09134e00084d28a330004a2140178002005a285c00124b10c3e000830e820700040814507800246a2278c0010c59139e00086ce89bf19743c8926f19a91366a1c8e068973190431f8b12895b0ccc19a8c42894b2f5c5e3805f80be4adc47344559b0e329c6be86bb19dd08065fc8bf517de1abc100443d97a22f0c5f7805f16f510de388834684e309c45f943f98da61b746ea43e18e160a4c1ecd09d24dd0f461be8748879f1864310868e87871c6c3358fe085df00041c1838705de0dea1b3c8912bf50d76b218287094a25d21a1d36d1b4a4daa19cc0010e2e428403c85db06630f3c26d43238f2635e218fcabb17361e6c5bf42e391ce2f5a170c361096d0b3e4258798856743bc87b921c854f372462f8e1a853f4b94143953484ff3d04248881a84fb25d4143823916520e1a138ce11197e0b9c68742018e020802132c8831012238c23890ad1716333c14b9733026a0dac39882e8836704d40d990d284c31c341a34251853e58d2100c65b2e61066e100961b033e066c80f4201a11646e20f8c7771ed5069e0d381950336432a0f7c321182507a635c8a2083871e3c5cf41a98dc6403a03ec52900f9061617f896282e31bfc668415d87c641e20a0c6d31e95047612e81c282331b8471f41118a66350207dc7111c31039e01d92a481bb180c278405d8dba0172063c65503d102a61f8893480db14c4036407d8c9e3972032c36b12dd017e2a686068023084c08e400f87ba3ada006c6e106b9000e24688308003003406e800f121a0154028800100061b0c2b986b505660a9c073801108ba01940c2851900be14541d285071521017e00f801d001e15cc6988a550b7a291a008c0e70d860004153800f121a0154029805100060e6c35e861b00fa00447ef827f00be02a4063848d2906277a02fcd8f00be000c01d8f931d8e28ac7c340e78566003c486805500a6014400085751f2a3c947c18569226d0376007800d121a186c309868f01b9019602a8051001e24343618001054e0acc0c2851900a615d45058a0100ca1384a4140dd801a0004001839b086e01f600086c3054e01f2006c00101f60032032c00f0ae615d469f400d8002000c01d861b0c2615d42bc85610ace11541ec8171001a)) (q (ReplayFast.packedGroup 6 0x10447881951dd224fa398c5470e611e2e6aa8d1c8d7714845ef858f807e14c429685210d761e345d886650a8a163a35dc5210f1a2f6a1ccd02b15f20d8456b403f802a14842968531073200fc9fb97710d750b865858ac505c22b6a35dc37b148615945dc83cf0f09109e66e879b160d00fe1cc801506f600fc5218564807f148429685310a6614342ad837b0c4e4b944ea84271cb658142eb8add0e2a1adc19d8697254e009c0158f9f2cd200fa213c53d23321e2c3ca846d0dba156448884271d8a1aec5c5879b1619109e36e863f1cce4074213479583e22afc3cd8b828f174cf45e28e6717490f3e488855887330054290852d0a6211f42b283cf07321a7c2ac891107c22ee43c2cb9b17aa2b0c7318b588d7b2c6c3a4469f866e3dbc4d18dcf0e910f3eb0285d70e2a1a5c1be83ce88fb290c232846307a2417a1ccc0150a4214c429e855b073211b436e8559122250e438b83e1079e0da423e869e8d771c1c4b3835111fe325447d8c288d3f2e945b48b9d20aa2d4223ec6dd0c7e399c213c8ad0f42240c236842712ce2dd435e8b5c884f22b4442884517d22b3c1d29743283d0e662ad853d002a1484296850d0ab22444a1c8717079e0da41cc43cf87060e04146833d1cc21d0c35c83cf06a90f86837817f04f90e665e28bbd174e2d544b388fd25921e7c2138d2102ce09f455f434986be0d22136ce67139634e202fc6bb17f500fe1618182802b00fc1f0803f002a017c1cc852104da080202fc03f00be0e662908bd880bf00fc00a853108fa148429685310a1a017c1cc469b83e65d6c59b469396e2222c5ed43998a4208063c98bda80bf18cca148bb900be2dc45e38b59170e0d84b7f405f8e260dd41ac952f07024f9ca9c8383260e05bc0b986210c3e19643a182730d2600c42dc94cb0d9a0e641cd8bab0402352c64c805f1aad0806228800b119619fa01fc015007e14c42998ba30d3e1a6c299826d0a5e3c6c3c2820111591a7e298847d0d3614b429885330a1a1a7a3c2c5430a8e363234fc46d0d3e1e146508d771aa607cc9fc854319d221a4b3883588f0b1e143c4d0e917f11e161ba8359260e059cb2c8201910a2294100469f974650a434f876f97a22dec5c88eaf16c51a7e1ba8359260e059cb2c8bb3110621ac21e469b8a5a14cc5e1447f996a1c146d984710a8604d49aa8883101221ac4dc847f1a020a5c1b597950e660ba223fcdb306ea4c1c6e490ad1b050f4e3c98bce807f005429685310a1a00fc1e98bf308fe4f9429782c11e360ddc29e942b177e1a6c6998d4f215a35aa34dd44b1ccd11fe2988b7708fa14b4a008bf30a621dbc23f81f319ca341426fcaa327064fe223fcdb119fa38dc6a143d3807e005429685310a1a18cc1e993e505820ddc29e942b08fe137c3c483570f2630d226fce670f262e3c1b08b6088ff2e5c16a84df08fe0d8473d447f8f26313a1e9c0150a620f4c23ec5570e3a1a7a21bc47f07de582c980847c87a700fc00a853107a610dc34d87848f131e4c67347858f262e823c1ccdf19b61db675f8b8a88ab150c2a384548d371b743c98b8f179e38dc5bc4437802a00fc1e9852d0a6210dc5cb44df8f2633fa21bc69b0da62f021e9c6330ea614b4298850d06ea0d64983878907060e04a9c816702fa05bc0b9853d00621db4b68888511061e4c1e98c9f1a6a35446b68401086d0f4e422846d04560dd49f393070c661d4c3c1908f2ede0f4c147823927aa237c14886cd0c3e0e641cd800b09be36823c1c845175a54e414d92a1279a0b5c1188619255e324c4a4964b0ada0e6c0058da08edb1e4c5e0403f802a14b4298850d285209b43b6803f16ee1dbc3c18d431a9e3c7c672478396ee2efc31f8b8d0dba0d5cac38c568edf0dd417687888edb1c4c2ab869fa78e1594aae979f027e11fc016960a84db0ddca2e403f802a50a429685310a1a00fc1368b970c662dfc17fc6dd06ae3004ac38c2a84db50a438985210a5a14c4286837506b254bc983878907060e049f3953902ce05bc0b986210c3e14f42ad86930e8600c436685b929960e64a7c826d1a5a0baea1887a111ea289c5848d21185500fe00a94290e261d64296850d007e4f1c2b291ad26ba0dd417f869f03565c14b2c82eb11051a7e34f86518a86151c6be403fa8521c4c29685310a1a14f401f869f115a221444188b5108a5b84a1482ea84db1ba4328874727360cf45178a53017a03cc9e7826c85d718cc1758b8906ae2d6a175c6dd0c661c4c17586e90e8616e4350835716ae561c5a646a18dba11b43a98b8b0d42322447d8c1a8d431134b6c8c170526321a34fc69b0d421a7c44193548d431a6c36f8c051832311c09a836b0d411a6e5c18b6d1c6e2eda01fc3ff28521c4c3a9850d06ea0d64a9793e72a724c1c1c1838102ce05fc0b781730c42187c3a1869309ea00c4a6582910d9a221444187a10732211447a839b29f21634005803f038611b426f8c3d1a422c5a26fc6dd2db2503465341c39876348458a40158a66148400a81c317b90f86299852117b90c8e0b78f7a838700542908bd90f1e148400a8bde835b1c14a3340158a4214b429885330a1a00540d681c31746070c8cc832317862fd42a4865d0f220f841b7840d0d361bf45fc832d205e1d1c2dc86e906962f9a1f0cd270e32515c196902f184a1d1c2dc86e50dd2) (ReplayFast.packedGroup 6 0x2f7a08ec78d1a29033e6618e1303e6344a019c017028206f400a803f0cd25414290852d0a6214cc2869429019e049c2b280330a7a1c6c983894b2d7a1ca45fc86d705a9033e1258db88067005401f85650a7a0504a1480172a0a148429685310a6600cc48c96bd030a1ca45ee8bf905c21b5cb4893ab1a7500ce29e86692a0a148429685330a1a1b043bf838107060cd414681ab17ba04743948bf91766099499340178282005401f8033260e0da49e3855b0a7a1c6c2968531037a252c72d95050eb21ddc33785210a1a5e941ba8185002e0e5494183c305220a741e095d31f1a031cb4688870b7217641e680291d4e033c1208f770caa0e1c6ae83130586052c85581950386091421387990da608146578b1f2eb633da102c6d30e9e11c49ab88830e064ccc2b5860b19f6242c65841c38d26070c13f8799040a1c145b7420588da1b743a7873d11ba4b24a0888ce8387070c381879883871b742718798832b242445887d7036a333457092f0802f00ac06380168067050400a803f0066049e2ad92e10d82118c2568387024e0b4a019c141037a005401f803306ea0a6c95083810706047419a91088067005401f8565032a00cc12297a5028214f4a82852d0a1a070c1b48b8317821e6c3698cb915d63924bca41c3af4a06f433487590a4224641c083830d820cd42ed828d24d206ac1a140599c0a545c1694033832a00fc00a85650a7a050433495050eee19bc298850d2f4a0bfc0e189192d7a061410282e105d616e434b926906fa00cc7bb817d0302247c1888f6907d23fcc39b821b00b20b3a175c6dd063e0d2c1758c9686972f241a587830d922c2218fc3e105d60c7c64a42eb8dba399c1a582eb06c632321f0c6dd2b0e1e0c1a584df1a310d0e0d2817d1f3e031c16b411d86b24a840be811d05ad0bfe01f8015028206542b2852103865af434942e18cd219144a7868f06fa178cbb18aae83875e940de86690eb21484360877f07020e0c19a85db051a49a40d2817d05ae06ac08e80c70b2a3e7a0d5c6450bca1a3a0cac0150d3e050600a803f0a4214b429885330a1a06540d581c3278e156ca8393c70a7a1c6c98386692a0a5af43948bf902820b546dc847f1a8d0b56a46871b2d2213849de8d3a838714b429981c30ab64b5c3c441c3aa0a148429685310a6614342b297a517ba070c125cd4708fe374a0e1cbdd0a7a1ddc337850d03860dd41ac82e106864f9ca9c940302ce05f40bf90132862052c7b495d3110621ac3cb8909116221643eb81b523563d4c21e845683871ca45fc8bb304ca3af20d5c195002a00fcafc8f590ab606ac2eb86bc835757e42ad85210a5a14cc7ac9505125e1af42dc8f6d0ede2f720cac015007e065429682d52a0a14c40d5824503864b5c2b292d50ca22e0c9ae824b050e0e1ca3f8fb306c22d520e1c6690a5a0b54a8285210a62143429e855b2f4a092c1ba83590b2a4c1c0b382310c321a3c2dc8d2d07fe18fc27a88850f4223d40e18f911779092e1cc8b97284637cc0b48cf6848b14b42908bb8835719a4a8285210a5a14c4299850d049609142ad846525c24b5c9e392d5019a1bf422a82d505fe0fe41438485070e16e4a3f83e103563ecc1b096d10d42220a1fcc3f9192a325c18fcc9f215a326a17fc86f0f0622b418f8883090a16e4350424585aa54142b297a50a7a091432182e1094a130417f8c848983190c73384c1181e355460544c186ae0d9457243f9915a1e8447a83f905d6130c5ff44a58c86129417f8ce319b6337c53c856b0e220172252c64305aa22b473388830f4221ac47a84a515a6130c60f8c1b2756308a252c35706ca2d1c9fc8afa863f0b544568e6711061e8418f88f515a61304261876d1835091633486452a0e1a3c2dc824507c20fe464a8c97089a326a1fcce6706ca0baa1f0cc03180e113460642eb95e62bc457490ad15d909161f0824510de1e0c1ac816705d50f864568e6711060c7c5ab84df1882113463b431f88da1d3c1b288fb1656137c59f424b8a4214b4298850d0496156c96b869284970b54a8297a504960b8449e8ce10d36326465e8e6315dd0b8633483750b2a4c1c1c183810c320a2c84785f30d1d092e33486452a0e1a3c2dc8b71094a2eaa0cac015007e148429685310a1a57e42ad8194848b1c443878d4c832b50948188f5906d257e429e9505125e1af4bd285b90bae06545dc8427073239ec5c14195832a0c7c30788ad1cce2b1444183630d4106565388ce1120e0b8201fc03f032a14cc5fe4195807e14b42998bc3007e14cc5bd850d0a6614c401f870b032a11b42a482451d8a0d4469b4245915a1e844818df517650656299852117ba00fe2c7852d178a163c5be85310b1e00fc5d240a1a7f221a4964885f09e65a2c0b381132d9e50244cb837d13f100fe2968015007e163c35d805f17f6065405081e107c1028635d852d002a1484299803f0b1e017c5fd819506ba159429e8d551cce18fc8cc8acf176a14f4456888505360ffc050855909a20914b4f8be92a0e2fc2122c231048a092c95096cf02fa05fc4cb837d0ca50d7623184ad132e0e1c093c12714910656382852d07f21484299850d032a0a1c8378975070e05fc0c0949f017a089c189908f008626142ad835d0d2e09fc2dc853d10a21cf20cad1990e622c74622863f07fe11b41b28d211cce))) (q (q (ReplayFast.packedGroup 6 0xf4422d86570be2097c22092fb038e0c3c13743d98aaa11521ccc39906ee36645bd439986ee0e649398b7a87330ddc5bb816516f649d4b10853924a62dc41cc8cab19523254b738ca487332da45b98b7916da151c6aa416586ee0dd45b3805d06fa05941cc83d904960b3a1ecc16524e60f621ccc31502ca49cc389805d06fa0ddc1ba8033085e1d1c3a485670f021ba41e88a9b07ee55241cc8b908787231433f439984be41942db823725f622ba18ac16500ba0df41bb8311850e00cc167c73f0acd059602e837d06ee0dd41cc8429050e11fc5c581652a0a12920b2c2cf0e364f1c934875f0aaa0f0c0b28311169e0c545c744a58e3619a43ac968d0b6e221c2ec83cd1516195223fc375073210a422a877f06ee0174a8296bb07862e3c1be8b8517022e1c09a844d215a1cdc3b4910688ab01741bb842e887b3cec3b48fb2885f00cc2b0442986ea109c1cc43c39c0a155c0e183c2884f2e3c1fcc79317190f862aa8ea71525097e33593c70eb230b42ab81c3252256a412f859b0b610b3e10f82ce87330ddc1cc8e0507b2494c299880d1bbd0f661ba8b9087874b4c0c3439986ea0df41cc8b8b278e14f493483c282cb0a2c14682870cd64f1c3ac8f9f1d4e3eac8328f8d2d1a174c3448a330c06181c37d812302c90f0e5c88b8f24ea2e241e182872e3a2ae49a78b4f03a60c548b084ff21e50f0e93a8b89171e2e342e196210a72494c5c38b830c1e2dfa1ccc3750b3a2e445c79275171216f46cc85ed24d23c64b108557170e2e142268b8080bb0dd44a6837d06ee0da402e83c3073249cc4e88361285226421ccc3c3139a0f644e89275137e0f8414383992e4224721f0c06f00e6280a1ecc9cd06c62474996879313910f0e1e183d906c2260c4a081f31dde257a1ecc06f00e626244c181f312be1bc497a9461051d0f0e939898906c250a44a0405da0ba0df41e183d913120f8414b905d009e01444bb8fb30e1e14f482e89770ada1c4c547855512b2257c02e896a87c3260c82e804f00a225dc7d9856d0aae15544b28c7512d50f66039807524e649d42f983d907c21cdc1fc43e1951a0f8454c43f9809e014437943e18b7a260a1ecc05300a2481c88c82df23d10f3e8ca9073032e44621e1c377128d0e66b8e86472a4214ac4cc899103e626921cac92d0c350db61b68a1306ca0d8457e436d9a262ce41af8c6686970d94722434380a2453218fc519028d037606e83d88613198c2b684010eaa190411a8fb511ca540447584ef098503ee2998b9924e603ec18f86ef2e36121cb89880d0ee61864a2f8ba10e121e446b18c33161e3394184823506be5c843f88369238209cc1c1431fa4e60c7a07dd27301f60c7e18f85391a890c7e3c88d99167903ee07d831f1b32327218fd27301f61e4464f40fb9b322e64939831f06860d2c27086d70a821d4493a8d630ad614ccb8980fb18650d2e6cc8bf2868749cc1a18bf32e82356a1a1c2e71b3233945028e591ab10c7e5cc9273063e1e4432e846b0e121d445058d5b1cb257dc6738d6506da0a5c2b586e1266623fc62a431f8cba2e6423592730ea215043c885330dde581c6b28e6b287d0c266a190af1ac501660a3810900b10bfe0c48187293e381424542eb98862552170c36f0a92198211ec56d0e1a08f447342d58b821132167d2fb133503ee14980fa853f0dbcb90429d8a862f3214dc6b30d8a12aa136c26d06122fac2e18bec84ff1e3c5c9423b84764342136cbe511f22f8a122c297169908ee7039394832b08ec4404185885e10a4278411d8386005c0ca828b051a04742ad846326ba310c812813b0cf6059208ec1c3032a14842968531050e005c125875f0aca091429e811d2eda09b40c24195802e06542328463204a0e1a0cac0171092148429685310386092c3af8565048a14f408e86672c86061609381850329070e00b81c32b2200520e1c1c3002908166e88d2506ae31fa0e1c5210a5a14c400b824b04fe156c2328463204a09b4102875f0a1a0e04813838706e64834143812703862f0213fc521124509b64248325149109961ab8b6484970054120c17f0bae40bc00b42059bc2158c2a48de082ff00ccac8811d065a40bc8138564823b00cc00a85210a5a143408e817f032b14b45e0878d178905fe29e869f079e513414f90310c862e0c1cc8bb9178a1dac1b788eb02d21a9208ec55b0a7a00cc00a85210a5a14c4299850d0e961c94120824502fe06f414c832128562124b53932d06d20a346098979130e05f410e830d0ae6185430e868f035616e4321811d032a09940b48ecf0e723b720cac1951b5a2d24694836304910656102879b15950476125811d0f1a357c59d81951c05092e6ad8d11166e38040cac363096d05fe299852d002a00cc2ad874b0a1a14c42908241048a14f41258185050e4b94b2186a71f761a5c1b4838702fe0604a4f80bd0b72520419582f70bca065431f86391aca1e346b44195832a09940b4881b04fe3c2c63542658f1a1e2c675419598de0d5c1028d28830b06140ca424b8a42049a122d45f06e6188472389f9259a1bec14681aa848314f434f83cf289a0a7c3218785032a51741b4820506ae1e6c55a4205971637e44b392612489070e0e181858f1a06120e1c4b90962399c67583571871065625c84b104d906165d08b610e022b2a093cbdb0f1a) (ReplayFast.packedGroup 6 0x9121e8c5550a090f3632f83fd08a2112a1e1ce69030d0ec62c584e6875b2b441b18c10871711b41ff93b082eb05a4238829706d610a43b18174865f0304b30812902460cbc22d93ba864700542af42cb82b203844d542a99ea63df448a41f183e2172a06ec6e508da1c2c14980dc844b445c0c7919283bb0e5419341c58c1254aa07ec63f1e71039e358843e816f0624251818281670fdc73e406388e64202001c2a9004e08e4a6d816f0cae0c8c2838f0926da54e445781c103ba07140db802f044a1a2c0608411048614c41d89661255204bc0b195b5010e052421c845d00065a642f8872726b240ec46a859d0966039c03180db0f6d018e031918322fe41048229181091a0f8c886808f075a21d2031c0b300c6413487591712be60b7c10696c30f69018e274806900c60f8c05b916f21ca1ed416f96c2816721ec43a87eb1e9a02dc0598061207a382480640e78e4e052407e80e71f9e3f4c7db8fd71f923f343b4848d05be32d2073cf770596039c7d081971f790b2e7dc81971f39039e10682cb032e0b7c7d38fad091a039a165cfc51f863e6401d80d52d9103f67e38ed71fb1000e0438003079a504cb0f400382923ddc11c82430b6a177cbcd945f06ea10bc3a4855909660f0c07e8003036a1f4c998838b05963ffc8878fee87173f8c7fe8ff72b6e3f92165c2cb07d63cba165c4e909ca123416540039f5e03547e58fa71f520e2c00140fd9fb23f6c07e8fce87870f0c06d80d3209e410c07e9052878702dc7a687d1036a3b7c4cf43b18a6208e44578f09044a598409489e8864708e445782a903ba00bc78482250182195c30f806d0a624ea4b6e42a9818208e4191949a82df0aa40b7938a864718ac95e80c10a62378c0c483b106450ebe2918aa4865f14dc52983ae85af28d4535844d14f50ac63468566854f1454a134247915a220c430941f056e23220bfc71702fe1b1c35b825b0e92091c34b846308ca28ba123c17f0e9208ac38b86c70d6e096c817833d0066310c2b3417faa4205fa120c32f027642520bfc17f16322e8c16b8b190482091a0bfd52105ae2c640bf824788fa159a0bfc2d707a60f441ff83c30bae16e44889505163214340bf803f048e51342a49011054e22b427a81691a010a9e44288b5054e1e8448183d912ce0ac21f6c63f20621daa1eccdd712ce37221e9c5e90bae108493c848887a30b5c2eb83d10ace05fc2998bdc87a30b5c58c847c8787244458c86270dd611cc1a183ed067210221a1c6eb0a5a4e9a16bc5e90bd6175c2dc89112a0a2c643138051009e008c00e806f00e20d0c3ab847b0a7a103c1e182d70ab61a0491f823107a20f4c1ec85130a2a29021ecc48b1faa0d4c16443d38ea227d44f88a0113fa27ec28896f70cca15b431c8e7e85af2c6448885b90eae11ec1a1853d2a0a0f0c028871700aa136c36684690bae159c28682d713e228044fd870706a20da41b88899135d0b5e2b3850d1632541448885b90eae11ec1a1853d0786014438b805509b611a42eb82d706d20f4c9aa88850f4222d448189671496317c54143d394e629d45208d9712cd0b5e2b38b19122216e43ab847b068614f4028871700aa136c366846911da01c40378021009e17a42f585d7034a059c0be82c90a664f541e8835510ce190c11882d7206225ac286853d26aa221445a83d3148e28a43958a8287a738c42c1892b03a626621e8ca9114b229fc3078a0e8787285c52f8a810c1e2a52188c713123219a40b28de884df2e2c67b8cf9089a33b212fc6b903d21d0c32a938c838f123c272416586fa09bc48783d902ca0dd41bb805d04de49cc0e38bc3285200ccbda876e838f09bc389805d06fa0ddc1ba824b0e8e1d2416785670dd20a1c1e883f72696097c83280c11f3e06220b2c36906fa01740b281c704de49cc14b8bdd17721b7412597b5178e1c442358bab24e62f7413994290e920b3c2b38b590b720a1c227836117b21aac2fd865f07850b8e2ab89b484df0ddc02e839906ee01740198567002e09bc5fc83d908aa0ddc02e80330ace09bc29e801702ca071c14b83690e0a2f745d98bd102d2100409a847111ae13e440388692e660ba439984c484df494c6cc880d0403324c61641cb826a06b2032c1cb2195005e02e806506ee155400b856080cb01941008bdb0f26145a100c065038e05941ba836904020a1c1378821103e2294404829717b62f1c38281351b520ba40f68737094a0b8c5d5426fa6062b0a100c20117b101960b281c700ba0ddc1b48169062209bc9f788230f420e640328793085e14f414ecbb11b462f3a032c16917e61b4c5e6829d08e25ddc032426f80ba0ddc13783998aae10ba137c05d06ee005c0b281c706220df41bb837506c21da43b1842907320f4c13744298e223dca1cccc59130e2b7a188c1c702ca0a1c1cc83632a0a0c421ccc16502d2071c02e837d06ee0dd41b493ef2a0a10bc29e926924ee144c1cc8b1917410e661cc8f9f25a63e34379873919150e668a8873922a90c460b48abd1e0e2b0456584010e2211c436995cc861f0d841b18ab484df2f845f941c787b20e640b2805d06ee0da40e382872a0a10bc29e8b7116de2dac55b816908e2100411a83632289071e1bb8399038e2ddc3c98b78838f0e6402e837d06ee1d643898311049610bc3a387490ace0b3c3c086e9045a)) (q (ReplayFast.packedGroup 6 0x54bc1ba86210c3e0e0c1c08355051e1b3412f966126f60b0a0d8c07100de01cc03a95330591017603a804500de119c2988051009e4b144c281a500ba06c20d7d05d008a01c4037802300e601d40d7845d0cd256440d98287090a578c2f98387067e5394b3b852d24aa13ec16441b3835e19a4a82804508ba052c82e844f03660a042aa96bb0a4213ec32689390dfa1a441fd85b912ee25944ac854d071d0a064b5898920ba254c4ac89770a2625948568982836706bcac8804508ba052c038806f009e0144039816525aa156c2aa8a5707020cfc09689891faa06cc520851513f506ce289851113e906be82e804500de01cc03a85f508ce06cc14781650a6201c4011807300ea03040c4818d070206bc19f9417058e04b41dd85b0835f01c403a81af0582155414041b380ea011403784670a62158403a804500de119c298855503631d64022807100de01cc03a83830f020dd4164864f0311068e2b683471171066e31d838a829b2e6409a89ae814329d41e28a22808b0114050897c80a7014c02886fd0e161c244e48a69065a112c18640a18142052c4c7878f1311052e038806f003e14cc9cc92530a72203480240a1808a028400e82af003e052c2b2855502f2013c02881651d35052e0a6814b055e4174027805100ea2fcc0cd89e720ba2a5c02a801f003a155c2aa8a6914ee05e41e2844d02d21cd48ad414d8046008400e801f1462052c51a8793036228e20a5c2af0296417400f801d0042008c134814d13b628c45168a1f0cb606c451c863320ba28b4386856d0aca159c29e85550a6214b451189f1143611c40b496ed0dba599c73383452d0d0536134905d029a068c533414d803a0abc00f85650aaa05e429e814b029a0f14204414d803a007c0bc905d00a22e2c53a8169080211c4a958883111221ac3e681b302990d3602a804f0b4509a602a80510aae135a0d1c1a312c906c6299856683471c4c4be8269089a25ac2aa855c81430abc0a5905d00aa007c00e8787014246b42aa894d12ee25944ac817912d60f140b4915881432564039905d00ea17d4038806f00aa013c02880a106f20d3488e9077034606c48ac88bb0aaa0b221a6c5a106990de682e8976869b41fc2229226855f052c82e82af06ea1e1c02a805112ee25944ac83c505af04d488e42af928e06be38f837908b5052e1b481af130646b40a5855712c9052e0a581af13061c4c4be895920ba25dc134844d2e9a25aa134c5b90b761d0c3748970835f0da44be895920ba25dc02a804f00a201cc03a87270b8217d43c38965078a42240d7912c8297052c134879312f909a682e805100e625344c1836b1a7a251a0a6d05d00a201cc69e89c28297052c4c492731305052e1b4814b12fa41740a685c10f0e15942b385550a6628720a6c7f71539052e039836900de4372022c959008a11ea050c05500a6013c22a404584d2028402a8023009e014403a81a50552053415782d707b6011480690430ed23f54296853102fa0edc47b85ef0a3a411a022c04f00a20aa415782d707b60694022802300ea066407190150ed23f54296853102fa0edc0a59001200e10e480c93290922534a16bc055009e014480d819920910abe02a8051088a06740d790e6829b013c028826905520154451814d088a065c88e414d809e014413482a900aa228c07192e50cde01c4037802300e601d483b901707b60534a1787d510b2116483384110ed23dc47ea8fa50a5a105c1db9074814309a42a684b30142013c02892e5034a059c15785590a4205dc7ea894d0ed2245c11a82d7069a4c144828d2f131d0b5e1b7898e855f013c0288ff10e9a18a2050cb19055e41740398f5912321c7c96a96150cd201c425183810b2a0cfc30c868f0b720b5c2b3850d0a5a11fc33485950c321a3c2dc823106b2059c82e84a5087e29d40508a4a894b15b433184a512ba25ac4b2888509e512965cc844d13f5128e038806f009e0144039807505920692157c55525a909a6039807504d24174157816513190b5e16b8a98855f09a4157817f2916017434b85b920ba25944bb844d12d5126e289868488ff11fc4db426988f60abc1b4849b131e128cb21862104d1128e0bf8b1900aa2674332895312ee259448b856d0a9634bc48088fd114a2574b9c92c911ce08c44a693570b7225ac848852111b109a63258268893711ec4c1878d131d11ee6cc898884d351c4143826913462342157c4a3055e49cc51c42af89460da424d847b147619a42f08a29004601d418889f1094a0ee4a45852d0eae287c36d874f00aa26745168a2326ae11c4a118885110622d4b4794190b7212a4b1c812d055e2652252c6690bc228a43898a1b2916288c5888e67048e06f44ca447b80aa2674516896711fa4b2423d8a39163205fc4f88a1f26ae3304511447bac1248fc23d8a1a8947128c6cc8a38894728d403980750945126e03980750a7a126c51a93a31472128e3c68a3b00ba41744c6449b8a7a57e451d817f0f7911fe4dd844d138511ee29d852713e222b4511445b8542226222ad05b23d611148f6444b80aa01443608f2a88531afc360807100de01cc03a855926a210a221fd05d0aae299a21cc055009e0144897901f088a44a2214c177276a3dc40c4442180aa014c333872288130154027805115090f662a8849a87a703bc0614245852a) (q (ReplayFast.packedGroup 6 0xc46929927317410b8e60e827f84fe0af4bcd92531b324e6430c945f16ee2f645cf850f01ba2d7a13fc5391b322efa06ec54901b9031636b86d90daa312a03dd67f0915006e2aa82ea802f06bc03d8727002e109c9cc8b90802f006c00b8b868037006c03d81af2e3a2e443c68b93018a070c326401780f606bcb8e8b910f1a2e4c6d38b67002e2dfc0628b8509be2e0c1a8852d0502159a00dc07b035e5c745c8878d17262e0413f8b8b00360cd41a8427f818a2e140d7807b2e3a2e443c68b931b4e2d9c09a801716fe1c0c1fe854d078a198c13f844f071e112439a884d10d6131a13fc07b035e5c745c8878d172619a46d38b67018a2e1434786950b720c54226827f25a9005e0d780c5170a01ec393842b17221e342138b9308ba369c334869916ce37a42dc8315002e4c1c2aa8b81171611345c3427f8aaa2e1a05fc0bf004106be5a781af04fe15545c9807b05c601ec3c89741171909fe5c080c5170e15645c284710a7a01ec13f931f110621ac1888b8309c21dd49fc8b8b1e362d9a188c53d170e03145c284710ab209fc98f87a111ea01ec393852d0a722e446908ab9084e42b4334959106ba2e2c17f83e11f3e419213fc07b0e4e09fc5c8851316fe2c6421342e38f1a2e4213fd2530a722dfc2878b82835f06bc0628b850a9a2e020d7cb4f035e2e4413f977b170d09fe3a7807b0db203145c2847104fe2dfc28993550f1a220c5c982c1278e2d9c47d8b8a84ff01ec39382e304fe005e33492d5002e37a2171c3f900f509fe3c68b92835f14cc2b040c5818a2e440d782e3172506be0d780c5172214cc062971b172106be03d87911719031603d8727084e01ec3c69505172501ee5c781af171a05fc5c2807b172649cc5c88b8104fe2d9c196835317160f144698d2f06d2031213fc2db06f603120d7d273172201ec13f40c582fe06bc124407b97020ebc5c3871300f657e4a829425062214f45c28b8916fe0314a0c8b8309022c444f2850f0f4206f45c888f5169e091c1f640c58b72175c2268b8a80f70f245c1807b08e6155c1a193d3278e4a8a03dc3c9170650642dc83af170e2e1403d8b7f0a5211341a28b8a80f70ebc5c38b850a7e2e341e48b8324e62e44a0c85b9121e1c4c9ab8513110a213c452807b079a239c1e080c5171619ac9838e6f2a6e51fc0198f9f09150f265c6865f075e2e1c200871324e62e4428885472d722214427824b2f6a159c5c2844f08920f041e28b8b0cd63c6ca9b8f9f05fd0ebe2aa96211722092c2b04237846e598a1ccc6e126c212521c5d43109ea0ffc5cb4379acf6062205bc1b3016d0d7624283f72c850d56392862484d35e7c2b342498386159a00dc01b0cce092404082688037199c231801a86a7175c8174351870e05941c0408b8116000a1a6c0651f010d1e38a81fc868b1c54197c185151d040e08196e4803b00741974323803a0c8a120c01d04810bae00e842e859300741d74003803a000a163c01d07310abe00e847c823b007408e403f803a00fa0cac01d032906ae00e81aa850300742564141803a0502019c01d0065005600e801484d30074175425f803a0d720e1c01d0385092e00e824a84b700742ee4249803a165a11fc01d2e95076e00e90248367007431141b1803a59220d7c01d148504de00e8136830b0074503406d803a01b20a6c01d0b25052e00e89288187007473040a1803a27aa03ec01d00f9022e00e81da80eb007411f4073803a102a038c01d1b8d01be00e8c7c80cb0074621405d803a2a9202ac01d1535014e00e92c680a30074529404f803a2922022c01d09b900c600e929a804700740184021803a022a00fca2f003b052c4c4801d00ba1ddc027805100ca156400f836906de06940bb894c803f2564022805308ba254c1fe805d0cca01942ad8023003e00743bb844f00aa00846978901109e11241e28977084226741e48947130610a4173894c80cb0154029806f133a008c00f805500a225644bb83c5069a0194895406f93061e3402e405380a625f2032c197235d014e3c7805c804700744b2401f80ca007602a805109ae030c02e804500de007c00e80750ab6154c0a581791312008c233817f0f1a260a011c14d08961d7402a805111da011402e807100de007c00e8021004601cc22e81850d8e50e484a862d025e11a4b30828f07060da43c780a114ee28c40298350830b011422e8e0700b905363ae805500a223b4022805d0eee01c4039978f0eae11cc9d387210a160cfc1c3838106a6053422e866d03090536037801d004601d4233840f0ad1030e02e8777008a156c2a9814b029a5e3c3ab8473155a096c39280c308ba381c55340c380e601c419f804500de01d40618466829b013c028848b00aa23b4022814b034a01743bb814d155a06bc22e81b1018701bc00e8189070e0a1c06141b1808a117402e877700de007c00e802306fa061c0c4969329a2262c4248e29018609f41bd41af81422a9a0a6c071003e50e409781868143007c00e802100461e3c3b2876914ee28c41248a4e80cb1ef402ec98f02960114038801f035e017422e948b2bf224bc2ad942900ca04bcb83406580e601c403a806f059241740288d3d04d250642dc8a1d20ba013c028848b08121da4032814d0a260284530405d835e417403987130eb20114037801f00ea119c298805d0362) (ReplayFast.packedGroup 6 0x15c3678bf6801b2d940068bc508da15ec720856b0ea60a540098b45139e2aa431e835f046a015c71c85110ed6045472f89d3120e016c47988f10746086c3ec87f310021cb416e82571ebe0afa02bd2530015004e006800b24a6002c31883410af62f1472084b1002608545a54013852a104411a9453046a074c318829511261fbc3fe91cb1ce22ccc12b82bf156217142e3811702a900363fb8341178a00345e28e390c721444102400d8fee2ff4318851104c9002e5e2800d037611b45d283ff0a1e1fdc009823900ae5ae41d28885015a21149a4800b0c9638e202bc1bb0dc62e94287846d074a015c00680130122125439a800d0fee36bc6d6800d00262e940dd846d0a1e02b4b2c816727161b0435c93bf00ad024611c87f70a1e0e9431d83ff08da090c2dc86e30ad61d4c431885d116a21149a4887f18c251b420e86110c9659640e781d10156024406f816704ce02bc9c594db0f6a0a4436082a1105e1f6408285b302e2024c2dd870f19a5024e31d83ff0a1e0e9420e83e91c665b842e74013801a1fdc5d283a50c76004c695809310c622d44228c6128da073c05596e1119a3492049cba5037611b4287800d0fee004c69580ad2cb2059c1d286e30af612640588843108a2234479809318c102c62878118815b0e94371857b110a220c3d088b510c223d4630849901270adc1f64013801a015c0dd86e309da02b42be801311d6024c6a487f71af65b7c1b0876a8127004c475885d1082015c056857f037607442be8039052a003412186e30af60ffc0588bc508da143ca3688c902ae125420e80df056e0fac07e87a51e9a530c05780932d2903f63fb8ab0815b004c00681bb112602b46308bc48163144c1b083ec815b352402d87f71af5016e14a83612395004e0dd800d002621fcb768bc4802713b46a487f71af618e4b6f8356801b015c0dd86e30ad61d4c02d8bc508da003450a8a11162633ac31e81d3052a0d7c11a80fd02da470412b82590432055405680b1022e1ed415f89510fd2200c3fe816b116a498c3ec858529d60e7c00981bf05ca06a20b6c35f052a074c31e846d0b721b8c3f887f3111a20044e288f30b0a0afc15c86fd09260c4c3968d211af24d346bd4155846a0d7c14a81d30c7a11b437187a90f6a05540b682590fe21fbc40089c524c60ae4a75872d05ba3d7a0d4c59f03ed05b605680b082ab08d41af829503a618f437189511cda05b405840fd88da17241f583e50b7e17146bc83991ade35d428886e71af502b61af809108060c7a006c05b178a11b402b81bb0dc60ffc31d83a50a1e2b3c0e98e6311d22704a0f800d113600d4056853d108e219420e81570c0212c46958ab1052a06a451f84bb02a9016e11982bd03761b8c02d8b27169603f41238547163903f6287863b0ed603f447988f102ce2114430811880b708cc15e81bb04a6375c1b2805a84a7074c28788e91362226c0b3884710ca046202dc1bb03a608cc02b857b0a26016c7318e5f14ba0e84129824b1baa170c08e8dd084a747548c8934f2a4a47dc1659204846706ec6a48b13057a35ec2888d2111d621fcb5c8d3880af015c5d242158a220d5a0f5c54308dd015e0dd8057178a183c28786e307fe12bc227853d042907560c392a900f5015e5e280571aea07540dd8d7b0a22045458981eb19d614442bd897504fa073c0b38d392c7253fcb4141eb837635ec288863906ad07566cc8d74822b22fc69040578376317c44d8865138e224c287846d0dc6055c44688f10c1e27741ff84af089e0f9c29e80df006a015c08a8d2127462ac40ea8e76822b317c4e3889310fe5964287846d0dc627741ff84af07ce037c08a40578376317c4e3889310fe5964287846d13ba0ffc37184af07ce037c02b8115a9861eec42d825280af1d4c2b5846d07fe0e9431d89c703761b8c28784af18be224c44d89dd07ce219443f96590122232408a81d1040e2234478844f01be00d42bd82431a4207ac0ea845710a6015c3d1865904665ad48b24233a9e636bc4ad8daa80af081c12181eb00ae08cc06496b507120ef48b241d590fe12020ddc57b1872314c1ff850f1c8211b40ea853d0376271c62f89dd095e037c449889b07ce113c43f88652cb223240ab88570f86216410a82538902115a10ac66f064506ee61c8c4518a606ec442965910c623242bd8e4102ae215c3e3887d074a11b4287849507d63af4af641bb8b72314c31d850f074a0ffc45a884518c21074a36821501be0fa4129809313b252bc0dd425398a60e9431d884528da0ffc287841d01be113c45a8c6103aa15ec72089a7135215ac4a486730cb2111c63f84571cee256c42a8c831e9a055c42e886110fe23c4b26876b04a6530a0abc46d0a1e0e9446481570929075631d8c530a1e0e941ff89a7135222b4307920f283e2214441821507d62114430841d28da232406f81570f4a01ac3ee88b3037619cc73b8f911aaa173a0ddc1bb13b2075218fc46d046a0a544a8834f1042208c45a87a12492124c27b4315863e0b8e70294c884ff0af429c827f05c61e449398bc085c70af4939925324ea0b8c9cc8b61062a38046b2850f01ba331c1b98334862b0b8c93987f704fe0c545ed43358a66497a18ac56b24ea3d1c15e865d24e60c4428783a50a9222b4a0f88850f4221144a4890304622764937945f15e5))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c2ba842d094100467748f5b0022001c02981431d2600cc7b0848f008610442188e55074e016e9698ed0808700440218f37000e014c0a18e9300663d84247805a80c3084c03987c521f5016e02087392b523d3c1ee84eb10f6223c0488eb91ec9014e00880431e6e014c7ad40438456010a029c01107e6016c74984b3000e014c02b83eb1eca015409c806080af01040e3805680c300440038e3d07ba3d3c780838d29aa3d8c2c3819f014639ca029c01107e6016c259804110f621cc99887e3111e20dc3e980911eca425c74980110ade15b402983c700c2036c7a780731caa0e3479e8f0280b712cc078804102be08fc02a8f371eca3d6c39d83eb06ce0242008c01109663ba47aa8f5b07ce038c0038e0500a73d6c774800700823a4c029805780663d82029c877038d004677480111ce6014c08381911da1014e00381468023004472a809725b500460038143028e02acaf5400780223c5c003816105ee3d1402b8f4900b6081c107820b1eca3ca402980e901623ba202dc05b1d2600dc02b8f49000e004478b804b1eb60b6c02085710ada07d43f287eb015a089c05a8f2900863d541f394d70f4e395406c808280870fcc0788042816b001c056822705b615c42b680111e2e07d43f2805b1d2600dc02b8f4905ee3d140258f5b008252cc7aa83f300863ba407580b1833a39ca056c2db0ae215b40088f1703ea1f9c3ee80571e92001c0b08f5b0ad63c0c7bf8243015a0f9c1f58f551eca01541178f29024a093c72a40ad85b615c42b680111e2e07d42b5800700b61fb445987eb1d2600dc02b8f4902c2012c7ad80410f4e034409b8f650e6a173202dc0571e92001c17e82f300223c5c16d8e3d0ae215b42b580ff093e4aa4a6882ad1e060824a504057800e004478b8f5b05b615c42b7856d0ad60f8c0568e9301fe015c1048f0329a2121c02d83aa815b3d6c1f180111e2e0b6c2b8856d00d2016e41987eb03f1001e0088f171eb60b6c2b8856d1e6e08340fa87e7105a016c74980071e9202a61f18068800f3cdc0088f17041a0b6c2b8856d03ea1f9c3ee805b1d2601cc7818c131eb61fb445980911eca1f047a6804107ea3a042c693b3048600bc1dd95b9090e1044060811b1caa001c05a40738ae215ac15a81d880b73d6c79b82db0ae215b40088f17041a07d43f688b301223d943f287cf02be015c7a48ee900824d040da8f2901a208b4029405785b615c42b680111e2e07d43f3882d0fca012c7ad80410ade15ac01d83e30f3a0eac2468f6103023ba406d8e5480233d6c71e856f0ad60bec18083051e6e015c243801102be127c7a483e3075620cc44780911eca016c2c584e708e6186a02dcf5b05f63cdc02b84870ad615bc18083051c7a004424f8f4907c60eac419888f01223d9441688350076057c1818f4500823c0c1098ee900e60344035804d0342016c7a784cf1ec501ce1118a3301663d3c7aa804d0875004602b82fb1e6e0c141808f5b05b63a4c6098011102222ac0398f4901223d94b6983191e0502462b6856b0e76086c1f585cc80e7015c1cd89f280233a4c2438f371eb638f42b7856b0f821f7441680111e06070416c86f509ce01140398a251e9101ce7498f5b093a3d848888ed10132063202bc2fb1e6e3d6c16d80410ada15ac02b8f650e76086c1f585cd1166206418e40698ade15ac24883aa80af0bec79b830506020b6c71e85710ad6015c06a8305060238f435b8091015a01cc794805705f63cdc7ad82db008201341ee80a91eaa03940348f49072252e44bc8f03255200e474982b50a4902a67ad83dd009a010477480e100d23d24b3a8391297210442188f0326323952048c0731e52015c17d8f371eb60b6c020856f0ada12cc2668f4f009a0f741e3883d106e205c94582ad25523a4c4b98ee880e7024409e813b00aa3d5405884cd1e9e02a403940b18122015c17d8f37060a0c0416d8e3d0ae215ac1aa80b109cd024602b82fb1e6e0c1418082db1c7a15c42b5809101ab139c31280b18b164aa47818e93056a07643ee88110631024618283011c7a1adc085809100e602b67a783f1124d02a60718ee881233ba406d80d51caa020ea4f8e7280e73d6c1ee804d00ae0bec79b80411c7a15c42b580691e9210144bc8f03255200e474987a5056a3dd2034cf5b07ba013416d80410ade15b42b5803b2b4e01ac40a883f106a0f1c1d584e109220c6c74982ad2551015e11182fb1e6e0c141808e3d00c201a402b8213042e042c7818f29038210142d58f49015a02a40398f4f11de07940af80910106178c14740ad8d6e3d6c0208e3d0ade15b425984cb09a604ec7b18f4f00aa0f1c7aa8837082a110c4298f6108ae024e337801480e7166c0398396812315bc2b580551d1600847aa8e7301da111472a84170751016e0c994691da1015e71e820d0436084c78b8f651e060c0418283b080833ba40ad8f5a807b00542b3401386de0d22006ce250dde38ea005c00b0a621a7401e801324e62ff45678b6506ca0034139805716ca2b3c0e9800b0af614c41c3952523a9003602b8b65159e074c31e800d178a15ec720805b06ca348447988f10fe620048e08255046218340558041002e059c9798b7d05260afc089818280b7004c9398bfc80af004c9398bc50a222ff201ec00b0af613b432b8003018214c401e83788027) (ReplayFast.packedGroup 6 0xddc0b292730a6636641c3908f2ede119c2b340d582020b0a05dc2bd0176038c929800d0a722e5c93a8ce303e603545b940e3a4a62aac05dc2bd01764e640d740bb824a02ec6cc811a8177003429c9253172e07cc05d85332c46038c1bb85c316ed02ee00692530a722e5c0f987f724e65c74b8d90e32c565644365850d0a7a0da464c8ae7052a0d7c05d40e3801a494c29c8b9703e61fdcb11971306d20ddc071949515cd0496b10974102371fdc006925327322c4c6ba8ec31871046614a9099046a0d7cb8c4077a4964d9a034c35f000e2b22006c0690eaa003493a85390fee49cc2998d992732581c5f98117062201dc5dc8dbf16460ffc11a8bbb023209cc4d98671149904660e98383238a0da433c9494822f4d3ca92838680ef01a42999607052a49cc00692750fee01dc5628e01046a2eec07dc1692d2901de29996071b32003493a85390fee494c93983a500ee2cdc28785610a7a091c90a96f1007901de1d280690a66581c14a823517762834bb38a3e80d3003493a853900ee1fdc92992731a2233fc5818ce71a3214cc1299606801b01dc939800d19e6003429392f90c2e1dc435b85030a7a49d493985392e26028cb03974117e658842a98dad1b1636048288d9a801b4be430b8489001a49ccba08bf30cbe149c97c86170ee21adc281853d2c0e49d429c80770fee494c07d806919fe2c0c68c8d0711d2224c920806b0ef901a629392750fee01a42b5800717762b12034c5272c0e0a54006925301f60ff4939974117e6197c97c86170ee21adc28481670a0614f493a85392e26028c31787f700d22c8c59687092aad01a65dd8fb4801b49ccba08bf30cbe4be430b85270ee21adc28481670c5e581cb8980770fee494c3af9621001a35e45a48d2900d215ac1fe8d0c822b0a54abb410ba136065c8044109a876097c04a403b8076019207fc0550e8503f6048874881f338440058e2081ef14442898b9681eb4da49298ddf01db058cb4440e9a1c23edc87290f11bb6436a026c0eb009a143c07440eb8a2614545dc40e9a1920b12072c03f0709038e61987270a722e5c03b8c150d961e4461c80d5af36184473740918122035206fc33b01bd038688d9075032e465a06fc33d01b701942b340d99f4a3f040cb8fd081ab159c067c0b30065032e3c68b60818b16dcaec85b2818702140438e1f12f502de3c88dfe816b1e446268b211b7a0a7c67e40b3807e0cb41c340b1807e0e1c19d833d00ca564404ac0330acd024619e833b00c900fe01f81651eb100fe0488095007d02b635c81c88153143c0cd40a3818a26f204ec2a50056041c185409ba2fa438416f916c807f00fc1588748812b024419b80950282159a04bc1730045025619e828b00c90246146832d0122225c35c8749018617a412081ff11a90246143832d0e322a3ca2e8369012a0244a5f944d065a49cc58c82cf0a420abc3a4907d2c0a09242b285b903da020c6f7853d13fe1df448088a50b4a2e2c5a08c79153e386a04ad44d0e320cb43138287051a0e5458c82cf0a421d243418689013602da048d4bf0e32189c0de943903b9020e713800b1c2d01deb7e827e80e701dc3af807306ca0d84572407795ea32441af8c1080e70eb45ff406b86de005a034cb611a520d7c5a4406180aa1d2202dcb6517fa0d94567405786d6005a029c6ed122501360678bb88097030413389430b620fcc0284049804a04ba021c0150ac101061f9955f00ce0eda01dc3332f4601da008c66f0979001e0218f5b1dd23d541f3804d1d26001c75880f7006e0104008887d00964a1c0e384871ec200ec7a480071d6220fc0248f4f0a62574a026cf5507ce001c758818f032e3b44739817d26da3d84794817b1caa00d420c88b70021012e01d8f49000e3ac425984bf2b523d3a024c56f0ada12fc1e3403b9eb615ac2b7803b07c60eac2468f6101523a4c0038eb102fa3b440c78ee880873ba40038eb1031e065c76894931ce500ee01d83e31eb500ee7748835007600460038eb1009201040c7819703323b447398f4526da3ca4070806b042e082c10c82111e6e3c5c7b28f0303820bd49d240079dd23d6c0038e051d2600447a4804107c61244034882d106a21d43e384e5013a12cc02d401180223ca40208ee900861f549a040439076001c7028e931dd200dc0218f5500223ca4020856f0ada3d6c1f3804b1e9e01341e395d71e6d012e0218f551eb60f9c02580071c0a014c25995a880a73d6c7498ed101f256cc9438f61090e574c21a81828097001c7028e93006e004479480431eaa0394020939125a63ba479b8f5b0966085c1f3805710f621e43f1888f06fe4bc403980911e9e012c7818f651e2e0704af040439eb60fcc0088f29000e010477480e10086014c7028e930106058479b8217012a10c40268f4f21da121c03095bb1e060fac8468f64809b038402683dd135502560038e0500660632041c0071c0a008497b80ef0305014e01b80351d2639540af80ef0041010e103808501023ba41f980111e52001c2b8856f25ee04fc0a28e051da2009407a81091d26010c01b8f37026e28dc7b28f1707d6012c06589731ce6025406440439d26081c2b6856b00863d9411480b31e063c5c15a87da80873a4c01284b31da20fcc71e856f0ada0fac04888a9115620dc3e087dd078e44440398f4f1ec2)) (q (ReplayFast.packedGroup 6 0x1c5e8420d800e35da105c0071a4d08260038d08840b001c61241ff800e384a0fcc0071a2507de0038bc283eb001c5bd41ef800e38ba0f6c007176507960038dfc83bb001c5fa41db800e36ba0ecc0071c71074e0038d9483a3001c70741cf800e316a0e4c00718cd071e0038d36838b001c5d141c1800e2b320dfc007167106ee0038b2e8363001c5f341af800e359a0d6c00718e106a60038de68347001c68d41a1800e37020cfc19f0342488424790b28343124424690b6833f412c914419da93e49a47dd419ba8fe0be46094193811e034c3d980ae831f2d845aa801703e62d32087c71f2d7503560c4818d021e035209dc189023703b40c64117a6ba159a088d4930acd03d61ba937d03863f5205ac007026a3362054c0f70df22ee2044c2950d5501a635486a3215100363a9811a800f14cc2b3808909da09fc3fb8069001a001c9b786f124ea494cb7880a91b323392054c533000e0034054936f0de24e6404492751b32045c67e8c211686345a054cd9916010036939801a800f49cc00d811126de1bc49cc9275001a366405a92531b32003417386ff26de1bc43688533089e4e64044927501520a541af80071262207c44194eb06d21dec07a88ad193902a661980a918d90446939800d24ea2b149b786f10da2113c044813b00360444054c3ff0a1e02a439a909282233664088413baf361e44b144111a4a62c3a07ad25301ea00640c492cd2a5a044205bca8f0e925444073408d82d2152497e8825071502263fb808924ea00349cc853304fe01a46cc9253022e02dc3c88d0f18c6023459a4089ae82494c3fb813a8103022404084668277147cb8985390276063c0c68fe70079063e134968881eb5c4c1c180f5070105d62dd823c82771dc4bab8772811b1d4404687792e4102362b58295046a074c4ab835f011a47546ac84130e6e28fa051c13b1b964694247909e810714b40a08175002a14cc2908083023a2f72041c033002a156c4fc945f0a6614848cc8849019e14c429e850d01061914b8786950cb2028c0c78daf1c76375c641947d1a5638cc993846d052a516a0c7cbc30a7a2e8c45687a112062fe429e86ff20221df2051c11d0029020e01980150ab627e4a2f86970b72212429085330a6214f4067811d0106028c6e08d671b3a346c711866506de1bfc20640a381462f0c2b5846d0c1e35dc6748d37186e1bfc332939682eb00542b2846508c600cc0ed838682ab0f646ca85491b5d050600a8085ab2200ca00dc1750326063c2a1819b0282021400d8155002e24cc5f6415582ea064c0c78543033604d4388801b02aa2ec20cdc193031e11c42a184b302ea021400d819b1e36369c5b086df033a05a41b08295053a2fb43868460833b05d400d80850336369c5b086df1e360ddc0c9818f27ca1c7c23885430c661d3c6798b8b08021c340aa85a72dae068a0cdc01b16f106662aa82c0831f0214337818f00362f6a0abc1571771064e042801b005a2f3a0c7c5550085055e171815683171b949cb41839c1a22543a24181884a04e20bac01b02e700345fc408580360214006878f17f105c6055818c82db01a45fe416b895206340a3c4311055031614986d90ea61c1409a8471035a201c96481c5119d006e00d8791010b01a4337823a8037006c016c52f058d006e00d879100d21e4c0b0855502d605b45f7930702ca00b40b48bdc805b0b6c38d866b005a1e4c5e88135068205c40b9402d828a051c042802d00564a9c06241738cd61c6c86a91031d4e3e7c33c80c520ca577489a41718e0a1d54397811b17b905b60b085550f2201a43c9816d17a105ae2aa879100d21e4c5e8817102d505b60b68bdc82e33c6c5bd416d85aa2eca0b0c2c105d5006e00d8375002d006e3c9879100d2058416d8787260e05b45c58cf51a120b5400d8d1282db5d343c880690f261e1c5e8930702d72ecc5ee82d517dd05860b58787260e05b40b08ccf192232b42e0974d089a330a0b0d307058215549f28b8b02c233d20b6ccbb27ca34220b5c37706ea32420b0c2d51a25055e86b911c82ab100423886330e9e0f14130886d0991050e2a181418e221d3c0ba8761023504fe0608188827b143cb2c92ad083d04ee6e5848d0926429209bcc65026e48c424990c0826f123c09b41398aa60baa09bc48d21790496060826a82370a5c1b5847113de07ac238973282335a1432b80c100e208dc0d840fbacfe0f0a07ccdc91772360c6d98401078a14fc49d952a81c70be40f7805881774e3c1c340698a7201a2046c2350b860a541af90990232023444e816702261fd40c580ab189101a607182bd1726046c07182bd273249d45e280bb001a08d403481251c0631cc14a835f01f501a6293811b046a1d54071939924ea2f1405d80f90c6a0034bcd936f0c2e1adc284816700d231cc62294e307fa197c449856b0f4501a611a829506be04641a78d9f10420ff432f806882371fdc07182bd273249d45e2800d28f603e405d8b0515c62b1408d8755052a15aca71889311c2154c59887031a3d03e69cc80e301760af4006853928f63664692927518fe1fdc5a2835f046a0a546e880f91c42273c29388e91126227493187f5100a0d3c6249697057d049600583a518d2345414a835f147e0c4cb9083690701046e562800b1675038e9cc80e30a66588a071c0bb0822) (q (ReplayFast.packedGroup 6 0x6dc0458243077203240eb839d2315021e04780d32bea02bc8c682430e7d00060c180a9007e05941be87172142021c0c5936d2d123ecc4bd92cb2c1e1c843a3896d044a14d43598000812f458c82b819721e90006080837b1d6600040e68096831749a404e408786fa42840c180a9007e021c0979689004a4b6c04e408780fe25ec96581e9010d060e702940f255105de01f837d0e9200f42d6806101825e7a054c17706fa00fc0c1803d00c2022cbcf408784b6021c054418382ee00fc01e837d00c2060cb30979e830705940bb837b0e3200fc01e837d046e40bc2dc88970dd21b44021960f00c250cc1b4827302be41f42d788c10ab2113cbcf84070736060c0c589ad18fe3fa40ec418b82da1d9c0c5867f1fd9062e463888d0b022fa20c1c18b0cba060a0c5d44b03b9060e3c781830cfe231c461888d2482160462a81a8830717e431881a3035a068403481a882ef00fc1be8015059d055e84193ba80eb01740bb82ed00e900062d4810104ba098c2cd84fd000205e4045839280a301445b0414b84aa2d8209fc37d007e1c547598a8f025d02b617880ac825b4b7416941258a9a079207ac1bb15f60d8456c40f1841206ec1af81ce81333de404c40c584d2076a05fceff29263a9200cc0210252006205ccb190066377a054c8d503f60902050c531027d0086027802080fb02fc03e409d9bca41c481640999c6a37da042c91b0dd64e9c23983f5029615842b3845f067101b6144932a808b14b40968e4327c202e4096847708f20944022406988d61c242a7818a80c70a6438c832d292e066c18640598aae010a02bd18920ce203c0c892f722a501461b2835f041500ae07980632d79008e0b280078706001c98387870056008c7ac866925aa2464ae580850aaa014437e853d00b2015c00b8069042205cc10d820f02d20312034c0691752050c5d5406980d2091437e806d16ae2f1c86c828706c20c24560406d80d2015c3588143026a0f14349815680d32f2c0a18bd680b314f400b8b6f16d62dd45b881f5169a2de48568471080205a4a9587691289014601192d50aaa19a4ae58f59260e1e1c0288b6f16d62dd45b881f516f242b422685130b7224945b440518f0e4c1c003802b004619a496a95cb010a1554934805700b2203c0d28fd50ed23a9c107824707aa0b5a011c00724d201445bb8069034a001c0288b7700d210cc00a85552b96187c38f802b260e3a9c7cf809d0616008c35c86cd05320264151822b065601b40508db680db0634036819d007901a621980150aaa1c7c01593070f0e060c3c3801505f2061a028c00700561e1c16d81dd038601449698145007a5e7c09f8eb280a30b6c88f81dd24d23f543b4880e8057018c48c80f4800f19bc07987590cde006c8d680150f0e159c01580f1049236dc389833d029a01440fe80d507e60cb4a8b812500e2113ca8a8115260e2eb40d28fd502ce05ec00387690151001e003819f00ae07d2015c66f003600542b381250492589c30f86112a2a1c4c983806904c200ac3a183f7271a16349e8866f003600542b387130e860fdcb1387e11f7500ae0de86eb0dd213540f3802b2e0d098600d85892c4d0496124801b2c4e1884a8a866f044e08ac040812500d1092600d96270c425454389866f260e1d243a3823707ee1ba403492e30be2119c1148124846f1d243a383f725bd0676b44952d097a129a0c1c2f9013a5c1a08ac015022d01a63c3930700361c4c00a9421022a18cc034801717522eac5a98143042a2daca198ba680d31e1c983801b0e26508408a8633235a14f411b8017061e01a45608ac3158e2ad423884010ada1c3413086df052a22e2034c6330f0e006c3899421022e46b429e9307175a08d40348bc717ae2d64302818317362f543748185113d01a611a840102d20e1419e832d028a09147ea95770ec201a208acbad03da005c10c821b038208442b6840102d208d41af8637022903ce4b480f3033908fe8ff9105097e4802079c0f50036022c4b480f300c60dd433e824927ce3ae43a140f592d24f945e680f52e9a24cc5bb8bd91bd603cc2a1813508e22ebc5f5844d078a16e4264941910d209b4964935f15462e7a07ad74d17b22efc079851106ea0d64a0180f4833b03cc1ba867d04920e04a968db681e7018c1ba867d27ca0e049f381dd0456006c19e80950e8601c475c406386ea1c4c00d80f303ba0e04389871f0d8200cc9ea810900c619f2079c3810e261c7c38e86c127aa19f40e180630456042414780a181e200f2031c22b2ede423c04a828f08ba08fa00cc0190a5a159c2b08a51013e1564031831680430e1c0508283069a0194010819d01e5006629692e51632006205ac0b503c9074600d86b503a10a462b383f703f908fe11f828714ad018e2398187299212a4031838d230a136a112c3cb0e41040e3a08102834f069c112915684ff3f1487c91251bb644d207cd21b245e3fec91d8ddb23bd001e00380f882ab001c0aa404d800e013213ec0072645014e003805280b7001c02d4073800e01ca135c00706d909a6003922484cb001c814425f800e3db212cc00721d108ee003823a84af001c5924255800e2d1a127c0070961091e00386ae847b001cbbc4237800e495a119c007192108b60038cc28447001c65d421b800e2f7210cc00717dd08460038b62841f) (ReplayFast.packedGroup 6 0xa5c029851b03ba00bc5f986d305b6026c63f81cb06c23ad4403881d0ffe4fbcb7782ba8137014c28d847527c102660178bf30186025c68282e71bed01d602985550a360f4404b82db01520b8c9be843d03b9014e0178bf3012e0b6c5f0805f005e00ac029402f97b201d40178bd90e26017c0548bbe805f025c01781350e220b6c81c8099012e017c67e8dd11afe0a5c04d4099812e00bc09a871105b640e45ec875b01860774375851b05a2400c18a81132b5202646928dab052e034c17488070ffe015463f86df06c20aea069c1350e4e07741898a8f0e921c542dc8e2d078a239c88e88a10f32000440e890922024c0c3fc821704f102660618099012e00bc09a871105b640e40698cf11bea240447f88a5101221ac06d82e906262a3c3a487151f61036e38886ad27f61324a1e906281a72ebc04b8297005e04d438882db2072026e6fa88ff1012026a017cbd90186025c02f81dd1b6234146fb851b05a20a5c6c481131bea23fc400805518ae00bc36f836106260aea061c0c301a6016470840d38eee030c069875d00be2ee400a81d121421c5c04281fc81a70164061809705b609c402f80c317721bac38b8473012e0b6c0ee80792142092c064c32f010a0a6c06493a68187030c04b40c99c0a0cc2061c2db0271025e04b8cbf00b6074402f9433177102a62aa85d129ed025e5bb81dd012e381c0cc8bf6812f017ca198bbe811b0e04000838680bf02a4046805f012e02e62ac82ea815302340458bf6812f01d40468bf7012e022e0ee808b1c0d025e0469039002e2ddc0468bf700be025c40388fd1bea362414b870b026a026e1748313005d025e5bb81f317e60154290808d17ee1c2c02f81dd0f3e026c054809725a638140c340a983ba315c5cc8361054d026e5bb8521011a2fdc385805f03ba120c5e68097852e1b743a7846b026a1aac46787691d81023604697a717b10236003805f03ba03cc0468d0506ee018c5bb8c5703e601545f9408d83ba001c36e808d2b0e0ddc5bb408d81e6005a02fc05f03ba01645fb878d17e6022e196802e80c705a410a8361052a17fc2fe834f104a593202fc06303ba14445bb805900be5ae43d089031bea2fda031c13900b207747088e0b027201640e88b770272318c14980591c221c2c1b8848703ba092c04a8d91089e37d448088ff108a2024017831306760cf41748071026222f46ac807b0c7e0ff4211968902e100be1c3802f0701017e02c81dd1b56037426c8c3e80b70ddc0034055934600044ea40139632004a01fc23d0ef9004e145808d012a0a2c00092cd00ca3304009403992ce0152009c28b00024b34032942b007e1ddc01c8287051a016c29e8567023a08440e281f7043607040f68253002606c400b92b30355016e1458001259a01942b2403f80720a1c000808b000e05b45ef8ba5178a00fca15805b1cce14f404b403f80020e040038039007e0a2c02f810900c60cfa045c09b00720a1c01f8001000e148403783811bbe017c04580fa8137154c04bc28b0aca0236031806481170c84076406380020e0414392cd02c602e2030c1270435013e5d0878d038900ee23193ba807314b4143828b051a00e409480da8073294452b400186fa0004017828b00724eec032852d025604b201cc04f005e0004084803f051605941be837b007200ec192811302da07dc0b9820f00ca138436b854f0ace14342988521038a086c1ff8496809f00bc000810902ca005c145818116320dec192804f00ca5db42b3811d02da07dc10d81c505c2086202ac6ff03dd00ee000802f02ca0a64192811d0076159a01ccc13132e0dea017c06100020154a1c803902ca0df41bd80e32266018c017832680c30dcc0198055000250e40b2856100ba156201cc00102ca0df402a9457287a00f41bd823700c23dbc0f080c28003023401c808b050e00040b2837d023a159c3468bfb00b60aca046c03901160a1c145828d000205941be878d16c22c6408e8567062e4d74032815f02522f045658ba106ca14542cc40398422022c143800102ca0df401c809701362c642b085650a1a1484296868d02aa48341058051011a07fa04dc37305d5025e0b2816c807305940b6853d01160a1c000837d06d2025c0b9801700720704159972129d6409c0d893052a0e24144b38218812f14f4143828b06d20dcc0b98095163201bc05c86ff00ca071410d8129047a10340fb408b80020152043cff9231d01560b2823a80a301440a54039802e0d7c0e0400182ee00040c6803f002900060bb803f000200540c4400186fa1d241be8165007e4db405481830002025c043803920fa00f41bd805500065e7a043c1011d66055c097403985b200be4b6821c800302a49b6818302fa16641be86f302ee1c9c109800112da00bc7e7904321c2053c04387b510260c7416d927f013500be10980471f1605640da8ed90fa600244098197063a0b6c16f927f20b100061be80a903064db4379821302fa16640238101000205dc3938165005e3e2c0ac81b51db21f4c1eb80091026065c18e8fa305b604d416f9059043e080c1bd8715027e2a3c00183bf20da1efc834402f86fa02a40c1936d0de6084c01c817d0b32011c08081770e4e05947e7904321c2034c047814f010e1ed43d888130fbe1ea418e83d705b6026c099837b043e0414101813f005e)))) (q (q (ReplayFast.packedGroup 6 0x3ac06a82ff2cda02f40a3815f0cf205ec0a683ef218648ec89c8137001e48da006c05901e602cc3ac97a7000e0584011803d012609ac00d805b011a51fc3bf935d009201cc14886eb00be04d40af804f001a0de40c48513004e0f8411f85f7007502ce07880f506ca0d8c60d40b1a9f63154111409b8312061c702819080fb0ecc926935f076a08a404d807c80a315ac3a795190526224c3fe80510695007e38b86e9011a1d0c2f3801e812b4eec296801f0022039c148407982da003602c804f2f4e001c1b4801700b607d4107821b00f21c4409a800d00361b0c0f5407987fa0ffc0e9404f838a02c4027800706ee001400b80790036016404a8181028a2e64125811705d601540618713172e1b743ac874f011a012406a80bd02be051c0a683ef0b225ba40598361017230a40ba8c308167027407686f880f3013c0038377000a5e9c163852d1732058404a877f0036506414885b902be0de40c4802707c20312010c0b300420232027c04f174900ae037802b00f215649e540b1809e00ac5d2404f809e07143c780a9819e037c04640a781a63f3a052c781000d028e190808c80773f1c88a90210dee43f2016c383005a028c001803b0079028e0168381007a54b40c2409fa89a0dcc00d802c81170da4016801b06d20e04a268033067a0cec1b4808b070600f401d80710305022e06f80e480a30c4c05b403b80024f5404686b90d820cf407f402186560082017c52100ba5dec2aa82cc803301d400d4005805605040028187016204b40a582f9000a05040c4807b011a527c04e8769003221c40bf8094803302c40968013029602ec08280db02d205fc135807300a21c1400b802f001a083a002c00700761dfc0a0814b017604143ac8ea71f3e027c2b3814f02220374aef80a7000a006417c817b1e5a0de405284fd025605c407d817d017e04b404680c701aa00c40bf8487040e028c039808b049a03e413f876904ad022e796808b23420f7c0ae83eb032e449a045c08b19021eac994813501d1028e640808702a6022c99093290e6a4652045c15b02a203a200cc141000a053c04f810502d2295a002c03b029e02ec75381410ace029c06e80070efe04143ac8177022602942bb81790d6e06f408080191326001400b8b97025a02c40c780a906c21be2002c00700761dfc3ac80bb020a05042b381130aee1adc0a780dd1d4e029c0bb80a502f204044c980191f3e26040de81b3046216e40a595df022203341e982430116001c1b4814b017604b40588f8d031e419405180a90c7e03ac4f18005021609bc24882b723b1028e2cc86f901d6097a045c03b029e02ec75381410ace029c3ac8177014a001c3bf8105022615dc35b80dd02f204044c98019037a16e40a595df1f3e14f41b480a317720ffc09680b1031e4194137825f06c2022a066c03b0eb202ec0a08567029e3a9c053817701930294b3d40c5a0ca289a061c017052a3a3a01dc03b05d502ee2aa810f05d502a612c817280db0314134812480771c7c08e4037a99212a4788838d27bd006623c93dc8007000c00d8108800701bc015801b006e00640014037ac0600ca001d603003608e403680cd018614f4037802b000605bc009815902ca04cc05d808d01560da42ac8227211e0cfca688149030e02540b3844f00c24bec121803b006e066c23680a30736574c9e4813d0e4230240e280c9218d00de5e280a90146429c827966d236e45ccae99481006e323c06b403b848603dc5e280a9007503de07b819b972e07dc28988db0d4a210207bc24308da00ec07b850f041a071c37f80c8807759b46ee93410faa1fe413d4019807600620ccc51b0acd041e0c381072e0d0646a4f817b03490016898921b23de477c00290be8317203c7f5818a827304e46da418baa3e4382069cfbf032e3e8a024c08d06760cf406a807101de0f4c0248a56810b17541a340798eba428403c824b010900b6069802c81e719bc079403b807600b200cc01900590246048802c8027004c0164021804200b20c2c66f1b6d060e3378200822b19bc08a406780ce00b2036c06d005901663378058821f043c0164109821200b20a3c66f028d0206337808082d719bc0b540438cde010a067c0cf0059037e06f802c81cb039401640fd81fa00b2059c0b3005902c6058802c808301040164099813200b201ec66f00790606337979e82ff0a04016417d8c9200b20bbc681005905c6b84802c82d312140164165a7fa00b20afc66f0fc1027e04f802c82b325d40164157a21600b20a7cb190059052ea82802c828759bc016413f850600b2099d2e5005904b6ac8802c80cb0194016412b8ad200b2093c66f08810476970802c82271a1c01641058cd200b207dc6450059038e232802c81bb118c01640db8d2e00b2069c0130705014e5f4800b17bd00be36c86d3042100b6029802b00a600bc0ee805b16ee00b40a18016805b2f3401680528193151418340c3ac060baa05ccc2f035d02b636080ac814f140405340a9adbe09f200ac17f0029026e29693ae8133004cbb9408b8c7e126a029cbf70116014a03ac32d0119014e02981dd013201d204bc52d08e6025a04cc52d08e6381c85080978e2e1bac064807880eb1ddc01784ed0171017e296818480a7017c5df402f97b2014c1648097005e0b6c0ee8075207202647038d25012e) (ReplayFast.packedGroup 6 0x1c0048173120222d40e0824d0e6a002a003c18902ce14f400080050132013c00980610a26428cb36800706ca40fc0dc400580020014046800d00fe0cac0b1814f0066295c001c0010266000c052400d801a00040098082801b0004046822f00ca159a005cb330361002602d8039007d001e00080132162413c7ec819322f5001605480018002016c00080090016003c003800d000a18cc00d805900e654ec023824b2866012c053809308e20142003c007001e006c00a824b0022023200ac0070056006a003c0170002006c0058009000e144c027807d0019001e0078001000e1b7c0394007800218cc005800f001a001405b801b0ed623cc02c8015010a001a00ac65b0ada0024319801b046a252403e804e8017003c00480010dba1444005801500320d0405c80c5120d00660468009001e000424384ed00a6006c1258487001e000405f801180361ba43ae801100850056002800100b1004638b86c7020600f4b0e801e801700240078001013e006c243800b002201243748896802300240078001006d002600480050036092c19682ce80130014000801b00120154125803d00ba4d7406280a5016e004419e805680230014866801a8013000402f4005803601d4002400780020282002c009000a000400d8055049602340038011011e010ca8b809d00f60d8408885988023006c046833b067a015401e81d500e203b49c8818d017a057c0a683ef11da1b1a003c01b011a025c00340098012012c0034009808a013c28a80050002033407540058002006c2598009008a00bc02785130a2a01d40218007177200ec01a80ad011a02ec00280212ef60d8438883130a7a545c057802728ca444c32f83fd08a2202c403884f011212d422440098966000400d80190496010c046803d018a0294a8b935d2339001e00d807500864eec00e808d012a0294a96400180025df43c7820f00025df40468313005a0024bbd853d06de1e3c00c800711fe202414a946503e900263c7801b00aa0842000c78f0036000432e80c7001249bc03a822c8013000400d800903a600f40258015005a01540e4829506de0d0448088ff11fa2114404881d2e4a06fc03a808d004608b4189833d06761c2c17480710022013c85c807b0156046a016c78f000200b4037821a808701bc004402d80360154000865d040a07e4bbe806d04120064132823301620a4c47f880928ca0c4c046400180021e3c0f6400189da0004004c08700850006046801b067a00f419d8071009e00043c7832d04ca0134025801500aa15240ea816701da1a940c6884100110006026804b003600f4227801500aa10042a4809f005a022c08a8001011a0bfc19e833b02ce4e4407680710d4a59b40c6804f108219d4ba2404d8096006c01e878f011a0cf419d8071009e143c0fb404b80361c5ca198097151d00de031807280230084022802f00221d6c23a803702524eec046804b01020cfc04a86eb050a030a025c13f00c900de010850d006e05ac0528132806f00440cc80208023008409880450a1a012c75380111f3600dc04390b48023012c753802102620114027812302f64f040ca8165014a032406c841908360aa4070952d0021012e098850d031202947ee40218096143401080a50135008603a801b0a1a0082025c16702624df40258017008a013c28a802f009a5df403c823d00d60844107806918aa182c03b4079808a013c28a850d00f2008405a404d808a013c28a850f0435012e00b802f03ee2d5428683610316029403a801b0043008406e8566808b0304017850d003a59840c480ed011900be286802f2d0a597c025812103be0462017c04500aa000c017804f01460132017c0550036004c0174005800a40d2066c005027101b6002806c80a7001402940b5800a02d2064c00503e101860028060818f00140aa404d800a0132005c0050015031600285ca8187001417740bf800a2e4a05dc00514c502e60028e96816f001412740b3800a0b32057c0052c8102b60028cb6814f00145be40a5800a0dea050c00517e102760028d0a812700145e9408f800a3172043c0050ab101ce0028b6480bf00145ef405b800a05b202cc005159d01260028d1c808f00145f4403b800a314a01ac0051a05009e0028d84801b00145e24009815642e2003c65d0f1e02c2002c005007a00ec006801b004e02940038001011a0cb4389833d01e64d7404e87ad0cf20f3c0a6874101a203bc05380092086023c02380af0f721fec13b916d015a28242fb80352505011e006801b0e261d640468741021a009c052800700020cdc19680f30486402c15581e3006b296c7cf40098076003400d935d011a0cf400380010f5a19e41e7814d01de029c06883f7013a011c04380270e4e03cc0ad93410fa21f4c7a693310012405422983e120d5002601a81971072002413a93288077006c003808d065a38148c28093030d009e006801b000e0004046832d0e260cf43ac93c7004e15e4a3f8741086e19da013cfb326fa069a011ce05020d0036006800f80aa006a006d7a7001a003c3bb80f300f203040798023004d003e02c800d01e61e4c0038001001e0304013d2d902820324050400f8036001c000805b0e2603cc3ac8161028200f408a808d014a0204a3f800f03fa0a440af826703124bec1f08613024d003e0c0808d009e)) (q (ReplayFast.packedGroup 2 0x400940038002001407e800100260e0c1758001000a004c06d803306d20374071815701320ab4046800314ae047c0188163044e0884052811700ba021c0a180071fce0f4c1ad8029004a1ae43668041094e04ba003c0010066017404680050026036c06e80e30132295c0188227040e14f4156813b00ce) (q (ReplayFast.packedGroup 1 0x240028091019500260018073000f001c0008008800b001c00080050013042405940058422000e0008013011a0004001800506560ca403280da800f) (ReplayFast.packedGroup 0 0x23400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33023 : (runProg 6 (evenMask 217) (s33023,get4 s33023 0) p33023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h64 h78 h87 h94 h96 h103 h108 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33023 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z6884,(R u1 Z8 1)⟩,⟨Z967,Z4496,(R Z7678 u108 108),Z967⟩,⟨(R u53 Z1885 53),Z5315,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z5825,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3735,Z7009,(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),Z4648,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2126 121),Z5416,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,(R Z6082 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z418 65),Z3884,Z7231,(R u65 Z418 65)⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2336,Z5549,Z2336,Z2336⟩,⟨(R u57 Z3001 57),Z6358,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4242 u23 23) u87 87),(R (R Z7439 u80 80) u108 108),(R u78 Z696 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R Z5224 u23 23) u87 87) u103 103),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2581,(R Z5714 u103 103),Z2581,Z2581⟩,⟨Z3257,(R Z6634 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z6913,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4522 u103 103),Z7772,(R u68 Z1004 68)⟩,⟨Z1947,Z5336,Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z5859,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3786,(R Z7075 u80 80),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),Z4708,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2179,Z5452,Z2179,Z2179⟩,⟨(R u57 Z2918 57),(R Z6150 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4135,Z7261,(R u78 Z472 78)⟩,⟨(R u96 Z1421 96),Z5153,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5581,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 Z3039 121),Z6426,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4297,(R Z7461 u80 80),(R u15 Z715 15)⟩,⟨Z1724,(R (R Z5255 u23 23) u87 87),Z1724,Z1724⟩,⟨Z2623,(R Z5744 u103 103),Z2623,Z2623⟩,⟨Z3337,Z6720,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,(R Z6935 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u87 87),Z4560,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1976,(R Z5370 u103 103),Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z5927,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3823,(R Z7165 u108 108),(R u78 Z274 78)⟩,⟨Z1316,(R (R Z5064 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2207,Z5485,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6217,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4192 u23 23) u87 87),(R (R Z7297 u80 80) u94 94),(R Z541 u79 79)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨Z2413,Z5667,Z2413,Z2413⟩,⟨Z3093,(R Z6514 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z840 65),Z4350,Z7492,(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5274 u23 23) u87 87),Z1765,Z1765⟩,⟨Z2671,Z5777,Z2671,Z2671⟩,⟨Z3413,Z6755,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,Z6978,(R u4 Z153 4)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨Z2072,Z5392,Z2072,Z2072⟩,⟨(R u53 Z2817 53),Z6006,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R (R Z7192 u80 80) u94 94),(R u4 Z351 4)⟩,⟨Z1352,Z5085,Z1352,Z1352⟩,⟨Z2245,Z5524,Z2245,Z2245⟩,⟨(R u57 Z2954 57),(R Z6294 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4217 u23 23) u87 87),(R Z7400 u80 80),(R u68 Z580 68)⟩,⟨Z1507,(R (R Z5205 u23 23) u87 87),Z1507,Z1507⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z5693,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩,⟨(R u64 Z3170 64),(R Z6553 u94 94),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z908,Z4398,Z7567,Z908⟩,⟨(R u4 Z1831 4),(R (R Z5298 u23 23) u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,Z5795,Z2703,Z2703⟩,⟨Z3493,Z6800,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z6897,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4502,(R Z7707 u108 108),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5319,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),Z5830,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3741,Z7020,(R u68 Z173 68)⟩,⟨Z1224,Z4680,Z1224,Z1224⟩,⟨Z2140,Z5422,Z2140,Z2140⟩,⟨Z2898,Z6114,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z427 65),Z3890,Z7245,(R u65 Z427 65)⟩,⟨Z1389,Z5129,Z1389,Z1389⟩,⟨Z2346,Z5557,Z2346,Z2346⟩,⟨(R u57 Z3011 57),Z6372,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z4248 u23 23) u87 87),(R (R Z7444 u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1659,(R (R Z5229 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2600,(R Z5721 u103 103),Z2600,Z2600⟩,⟨(R Z3261 u128 128),(R Z6654 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z6920,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4532 u103 103),(R Z7787 u108 108),(R u68 Z1012 68)⟩,⟨Z1951,(R Z5352 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z5863,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z3793,(R Z7085 u94 94),Z225⟩,⟨(R u121 Z1280 121),Z4719,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2184 u108 108),(R Z5458 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u57 Z2926 57),(R Z6174 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4150,(R Z7273 u108 108),(R u78 Z479 78)⟩,⟨(R u96 Z1425 96),Z5157,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2385 112),Z5585,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u64 Z3057 64),(R Z6453 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4311,(R Z7466 u80 80),(R u15 Z719 15)⟩,⟨Z1735,(R (R (R Z5259 u23 23) u87 87) u103 103),Z1735,Z1735⟩,⟨Z2645,(R Z5748 u103 103),Z2645,Z2645⟩,⟨Z3353,Z6724,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,(R Z6939 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z4570,Z1082,Z1082⟩,⟨Z1998,Z5374,Z1998,Z1998⟩,⟨(R u117 Z2782 117),Z5966,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3830,Z7177,(R (R Z328 u79 79) u87 87)⟩,⟨Z1329,(R (R Z5069 u23 23) u87 87),Z1329,Z1329⟩,⟨Z2215,Z5497,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z6234 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R (R Z4197 u23 23) u87 87),(R Z7301 u80 80),Z546⟩,⟨Z1469,Z5191,Z1469,Z1469⟩,⟨(R u15 Z2417 15),Z5671,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6537 u94 94),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4356,Z7510,(R u65 Z851 65)⟩,⟨Z1799,(R (R Z5279 u23 23) u87 87),Z1799,Z1799⟩,⟨Z2680,Z5781,Z2680,Z2680⟩,⟨Z3422,(R Z6780 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,(R Z6993 u94 94),(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),Z4608,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5396,Z2083,Z2083⟩,⟨(R u117 Z2834 117),Z6038,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R Z7196 u80 80),(R u68 Z366 68)⟩,⟨Z1364,(R Z5091 u103 103),Z1364,Z1364⟩,⟨(R Z2267 u48 48),Z5530,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2974 121),(R (R Z6309 u80 80) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4222 u23 23) u87 87),(R Z7411 u80 80),(R u15 Z615 15)⟩,⟨Z1553,(R (R Z5210 u23 23) u87 87),Z1553,Z1553⟩,⟨Z2507,Z5697,Z2507,Z2507⟩,⟨(R u64 Z3174 64),Z6570,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z915,Z4409,(R Z7595 u94 94),Z915⟩,⟨(R u4 Z1837 4),(R (R Z5302 u23 23) u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,Z5806,Z2709,Z2709⟩,⟨Z3501,(R Z6824 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,Z6905,(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z4509,(R Z7742 u94 94),(R u4 Z982 4)⟩,⟨Z1924,Z5325,Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z5834,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3763,Z7034,(R u1 Z180 1)⟩,⟨Z1235,Z4688,Z1235,Z1235⟩,⟨Z2151,Z5429,Z2151,Z2151⟩,⟨(R Z2907 u128 128),Z6126,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z436,Z3962,(R Z7251 u94 94),Z436⟩,⟨Z1393,Z5135,Z1393,Z1393⟩,⟨Z2354,Z5563,Z2354,Z2354⟩,⟨(R u57 Z3015 57),Z6394,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4256,(R (R Z7449 u80 80) u94 94),(R u15 Z707 15)⟩,⟨(R u65 Z1694 65),(R (R Z5233 u23 23) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,(R Z5728 u103 103),Z2606,Z2606⟩,⟨(R u64 Z3269 64),(R Z6678 u108 108),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z6924,(R u65 Z34 65)⟩,⟨Z1023,(R Z4540 u103 103),(R Z7810 u108 108),Z1023⟩,⟨Z1963,Z5358,Z1963,Z1963⟩,⟨(R u53 Z2754 53),Z5867,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3799,(R Z7133 u94 94),(R Z250 u14 14)⟩,⟨Z1299,Z4731,Z1299,Z1299⟩,⟨(R Z2188 u108 108),Z5467,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z2930 121),(R Z6193 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4178,(R Z7283 u108 108),Z493⟩,⟨Z1430,Z5164,Z1430,Z1430⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5658 u103 103),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u64 Z3065 64),Z6470,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4326 u103 103),(R Z7472 u80 80),(R u15 Z723 15)⟩,⟨Z1744,(R (R (R Z5265 u23 23) u87 87) u103 103),Z1744,Z1744⟩,⟨Z2660,Z5757,Z2660,Z2660⟩,⟨Z3372,(R Z6733 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R Z6943 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z4577,Z1090,Z1090⟩,⟨Z2033,Z5380,Z2033,Z2033⟩,⟨(R u117 Z2786 117),Z5982,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,Z3837,Z7181,Z334⟩,⟨(R Z1336 u94 94),Z5073,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,Z5502,Z2234,Z2234⟩,⟨Z2946,(R Z6253 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4206 u23 23) u87 87),(R Z7343 u94 94),(R u4 Z555 4)⟩,⟨Z1473,(R (R Z5196 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u15 Z2421 15),Z5677,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6542 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,Z4364,(R Z7523 u94 94),Z879⟩,⟨Z1815,(R (R Z5283 u23 23) u87 87),Z1815,Z1815⟩,⟨Z2692,Z5785,Z2692,Z2692⟩,⟨Z3470,(R Z6784 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3724,(R Z6998 u94 94),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z4625,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z5406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2864 64),Z6054,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R Z7200 u80 80),(R u68 Z379 68)⟩,⟨Z1369,Z5097,Z1369,Z1369⟩,⟨Z2316,(R Z5538 u103 103),Z2316,Z2316⟩,⟨(R u121 Z2978 121),(R Z6322 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4232 u23 23) u87 87),(R (R Z7418 u80 80) u108 108),(R u78 Z632 78)⟩,⟨(R u15 Z1572 15),(R (R Z5214 u23 23) u87 87),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5702,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6594,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4472 u103 103),Z7641,(R Z938 u23 23)⟩,⟨(R u68 Z1854 68),(R (R Z5306 u23 23) u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z5810,Z2715,Z2715⟩,⟨Z3530,(R (R Z6843 u94 94) u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,Z6909,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4514 u103 103),(R Z7757 u94 94),(R u4 Z989 4)⟩,⟨Z1939,Z5330,Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z5854,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3780,(R Z7048 u108 108),(R u65 Z206 65)⟩,⟨(R u121 Z1265 121),Z4700,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,Z5446,Z2161,Z2161⟩,⟨(R Z2911 u128 128),Z6134,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4126,(R Z7255 u94 94),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5144 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z5574,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R u121 Z3029 121),(R Z6410 u94 94),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4276,(R Z7454 u80 80),(R u15 Z711 15)⟩,⟨Z1706,(R (R Z5249 u23 23) u87 87),Z1706,Z1706⟩,⟨Z2610,(R Z5739 u103 103),Z2610,Z2610⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6714,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3644,Z6928,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4548 u103 103),(R Z7835 u108 108),(R u117 Z1058 117)⟩,⟨Z1972,Z5362,Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z5871,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3805,Z7146,(R u78 Z262 78)⟩,⟨Z1310,(R (R Z5059 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2194,Z5476,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z6206,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z523,Z4186,Z7288,Z523⟩,⟨Z1436,Z5170,Z1436,Z1436⟩,⟨(R u78 Z2393 78),(R Z5662 u103 103),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u64 Z3071 64),(R Z6494 u94 94),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4338,(R (R Z7480 u80 80) u108 108),(R u1 Z814 1)⟩,⟨Z1761,(R (R Z5269 u23 23) u87 87),Z1761,Z1761⟩,⟨Z2666,Z5766,Z2666,Z2666⟩,⟨Z3378,Z6751,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3692,(R Z6961 u94 94),(R u4 Z149 4)⟩,⟨Z1101,Z4584,Z1101,Z1101⟩,⟨(R Z2056 u48 48),Z5387,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2806,Z5994,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7185,(R u4 Z341 4)⟩,⟨(R Z1340 u94 94),Z5079,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2238 u108 108),Z5508,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z2950 57),Z6270,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4212 u23 23) u87 87) u103 103),Z7363,(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),(R (R Z5200 u23 23) u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5683,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6548 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z888,(R Z4378 u103 103),Z7542,Z888⟩,⟨(R u4 Z1822 4),(R (R Z5288 u23 23) u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z5790,Z2698,Z2698⟩,⟨Z3477,(R Z6789 u80 80),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,Z7003,(R u68 Z165 68)⟩,⟨(R (R Z1204 u23 23) u32 32),Z4637,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u121 Z2119 121),Z5410,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2877 64),Z6066,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R Z7210 u108 108),(R u1 Z392 1)⟩,⟨Z1374,Z5105,Z1374,Z1374⟩,⟨Z2321,Z5543,Z2321,Z2321⟩,⟨(R u121 Z2982 121),(R Z6338 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4237 u23 23) u87 87),(R Z7428 u80 80),(R Z651 u79 79)⟩,⟨Z1592,(R (R Z5219 u23 23) u87 87),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5706,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u64 Z3220 64),Z6615,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z943 u23 23),Z4482,(R Z7650 u94 94),(R Z943 u23 23)⟩,⟨(R Z1865 u108 108),(R (R Z5310 u23 23) u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2722 53),Z5814,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3548,Z6867,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z6885,(R u1 Z9 1)⟩,⟨(R Z968 u87 87),Z4498,(R (R Z7692 u94 94) u108 108),(R Z968 u87 87)⟩,⟨(R u53 Z1891 53),(R Z5316 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2727 53),Z5827,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3737,Z7012,(R u68 Z170 68)⟩,⟨Z1221,Z4676,Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z5417,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2892,Z6094,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R Z7233 u108 108),(R u65 Z421 65)⟩,⟨Z1384,Z5112,Z1384,Z1384⟩,⟨Z2342,Z5550,Z2342,Z2342⟩,⟨(R u57 Z3002 57),(R Z6361 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z4244 u23 23) u87 87),(R Z7440 u80 80),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z5225 u23 23) u87 87),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2582,(R Z5715 u103 103),Z2582,Z2582⟩,⟨(R Z3258 u128 128),Z6638,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z6914,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R Z4524 u103 103),Z7779,(R u68 Z1006 68)⟩,⟨Z1948,Z5337,Z1948,Z1948⟩,⟨(R u117 Z2747 117),Z5860,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R Z7076 u80 80),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),Z4709,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2181,Z5453,Z2181,Z2181⟩,⟨(R u57 Z2920 57),Z6154,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4136,Z7262,(R u78 Z473 78)⟩,⟨Z1422,Z5154,Z1422,Z1422⟩,⟨(R u78 Z2381 78),Z5582,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u121 Z3040 121),(R Z6430 u108 108),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4301,(R Z7462 u80 80),(R u15 Z716 15)⟩,⟨Z1726,(R (R Z5256 u23 23) u87 87),Z1726,Z1726⟩,⟨Z2634,(R Z5745 u103 103),Z2634,Z2634⟩,⟨Z3341,(R Z6721 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3674,(R (R Z6936 u80 80) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z4565,Z1076,Z1076⟩,⟨Z1982,(R Z5371 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2763 53),Z5954,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,Z3826,Z7168,Z277⟩,⟨Z1317,(R (R Z5065 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2210,Z5486,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6218,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z543,(R (R Z4193 u23 23) u87 87),(R Z7298 u80 80),Z543⟩,⟨Z1450,Z5186,Z1450,Z1450⟩,⟨(R u15 Z2414 15),Z5668,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6526,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4352,Z7501,(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5275 u23 23) u87 87),Z1773,Z1773⟩,⟨Z2677,Z5778,Z2677,Z2677⟩,⟨Z3417,Z6756,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,(R Z6982 u94 94),(R u4 Z154 4)⟩,⟨Z1115,Z4597,Z1115,Z1115⟩,⟨(R u112 Z2073 112),Z5393,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2818 53),(R Z6010 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R Z7193 u80 80),(R u4 Z352 4)⟩,⟨Z1355,Z5087,Z1355,Z1355⟩,⟨Z2258,Z5526,Z2258,Z2258⟩,⟨(R u57 Z2955 57),(R Z6298 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4218 u23 23) u87 87),(R (R Z7401 u80 80) u94 94),(R u68 Z586 68)⟩,⟨Z1509,(R (R Z5206 u23 23) u87 87),Z1509,Z1509⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5694,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R u64 Z3171 64),(R Z6557 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z911,Z4400,Z7576,Z911⟩,⟨(R u4 Z1833 4),(R (R Z5299 u23 23) u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z5802,Z2704,Z2704⟩,⟨Z3495,(R Z6801 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,Z6901,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4504,Z7708,(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5321,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z5831,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3745,(R Z7028 u108 108),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),Z4681,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2141,Z5423,Z2141,Z2141⟩,⟨Z2901,Z6116,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z3891,(R Z7248 u94 94),(R u65 Z428 65)⟩,⟨Z1390,Z5130,Z1390,Z1390⟩,⟨Z2347,Z5558,Z2347,Z2347⟩,⟨(R u57 Z3012 57),Z6374,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4249 u23 23) u87 87),(R (R Z7445 u80 80) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5230 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,(R Z5722 u103 103),Z2601,Z2601⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z6921,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4534 u103 103),Z7797,(R u68 Z1013 68)⟩,⟨Z1954,Z5354,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z5864,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3794,Z7087,Z228⟩,⟨Z1282,Z4720,Z1282,Z1282⟩,⟨(R Z2185 u108 108),(R Z5461 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z2927 57),Z6178,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z482,Z4152,Z7275,Z482⟩,⟨(R u96 Z1426 96),Z5160,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2386 112),Z5586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u64 Z3058 64),(R Z6454 u94 94),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4312,(R Z7468 u80 80),(R u15 Z720 15)⟩,⟨Z1736,(R (R (R Z5260 u23 23) u87 87) u103 103),Z1736,Z1736⟩,⟨Z2646,(R Z5749 u103 103),Z2646,Z2646⟩,⟨Z3355,Z6725,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,(R Z6940 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1084,Z4572,Z1084,Z1084⟩,⟨Z2001,Z5376,Z2001,Z2001⟩,⟨(R u117 Z2783 117),(R Z5970 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3831,(R Z7178 u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨Z1330,(R (R Z5070 u23 23) u87 87),Z1330,Z1330⟩,⟨Z2228,Z5498,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6242,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4198 u23 23) u87 87),(R (R Z7302 u80 80) u108 108),(R u4 Z548 4)⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨Z2418,Z5672,Z2418,Z2418⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6538 u94 94),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4358,(R Z7512 u94 94),(R u65 Z854 65)⟩,⟨Z1805,(R (R Z5280 u23 23) u87 87),Z1805,Z1805⟩,⟨Z2681,Z5782,Z2681,Z2681⟩,⟨Z3424,(R Z6781 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R Z6994 u94 94),(R u4 Z158 4)⟩,⟨Z1125,Z4612,Z1125,Z1125⟩,⟨(R u57 Z2086 57),Z5403,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),(R Z6042 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R (R Z7197 u80 80) u108 108),(R u68 Z367 68)⟩,⟨Z1366,Z5092,Z1366,Z1366⟩,⟨(R Z2268 u48 48),Z5531,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z2975 121),(R (R Z6310 u80 80) u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,(R (R Z4224 u23 23) u87 87),(R Z7412 u80 80),Z618⟩,⟨(R u15 Z1565 15),(R (R (R Z5211 u23 23) u87 87) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5698,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3183,Z6578,Z3183,Z3183⟩⟩,⟨⟨Z916,Z4410,Z7598,Z916⟩,⟨(R u4 Z1838 4),(R (R Z5303 u23 23) u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,Z5807,Z2710,Z2710⟩,⟨Z3505,Z6831,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,Z6906,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4510,(R (R Z7743 u94 94) u108 108),(R u4 Z984 4)⟩,⟨Z1929,Z5326,Z1929,Z1929⟩,⟨(R u117 Z2738 117),Z5835,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3775,Z7037,(R u1 Z181 1)⟩,⟨(R u57 Z1239 57),Z4690,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z5430,Z2154,Z2154⟩,⟨Z2908,(R Z6129 u94 94),Z2908,Z2908⟩⟩,⟨⟨Z440,Z3970,(R (R Z7252 u94 94) u108 108),Z440⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2356,Z5564,Z2356,Z2356⟩,⟨(R u121 Z3026 121),Z6402,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4260,(R (R Z7450 u80 80) u94 94),(R u15 Z708 15)⟩,⟨(R u65 Z1698 65),(R (R Z5234 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R Z5729 u103 103),Z2607,Z2607⟩,⟨(R u64 Z3275 64),(R Z6682 u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z6925,Z35⟩,⟨(R u53 Z1030 53),(R Z4542 u103 103),Z7813,(R u53 Z1030 53)⟩,⟨Z1966,Z5359,Z1966,Z1966⟩,⟨(R u53 Z2755 53),Z5868,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,Z3800,Z7137,Z251⟩,⟨Z1300,Z4732,Z1300,Z1300⟩,⟨Z2189,Z5470,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z6194 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4180,(R Z7284 u108 108),(R u15 Z505 15)⟩,⟨(R u96 Z1431 96),Z5166,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5659 u103 103),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3068,(R Z6474 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z731 15),(R Z4328 u103 103),(R (R Z7474 u80 80) u108 108),(R u15 Z731 15)⟩,⟨Z1750,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1750,Z1750⟩,⟨Z2661,Z5759,Z2661,Z2661⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R Z6944 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z4578,Z1093,Z1093⟩,⟨(R Z2052 u48 48),Z5381,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2787 117),Z5986,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,Z7182,(R u4 Z335 4)⟩,⟨(R Z1337 u94 94),Z5074,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,Z5505,Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z6254 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4208 u23 23) u87 87),(R Z7353 u94 94),(R u4 Z557 4)⟩,⟨Z1487,(R (R (R Z5197 u23 23) u87 87) u103 103),Z1487,Z1487⟩,⟨(R u112 Z2428 112),Z5678,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6544 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z882,Z4366,(R (R Z7526 u94 94) u108 108),Z882⟩,⟨(R Z1816 u103 103),(R (R Z5284 u23 23) u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2693,Z5786,Z2693,Z2693⟩,⟨Z3471,(R Z6785 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R Z6999 u94 94),(R u68 Z162 68)⟩,⟨Z1182,Z4628,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5407,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,(R Z6061 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R Z384 u80 80),Z3877,Z7204,(R Z384 u80 80)⟩,⟨Z1370,Z5099,Z1370,Z1370⟩,⟨Z2318,(R Z5539 u103 103),Z2318,Z2318⟩,⟨(R u121 Z2979 121),(R Z6326 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4233 u23 23) u87 87),(R Z7419 u80 80),(R u78 Z633 78)⟩,⟨(R u96 Z1580 96),(R (R Z5216 u23 23) u87 87),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5703,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6602,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z940 u23 23),Z4474,(R Z7646 u94 94),(R Z940 u23 23)⟩,⟨(R u68 Z1857 68),(R (R Z5307 u23 23) u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z5811,Z2716,Z2716⟩,⟨Z3531,Z6861,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6910,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4516 u103 103),(R (R Z7759 u94 94) u108 108),(R u4 Z990 4)⟩,⟨Z1942,Z5331,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z5855,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3782,Z7049,(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z4702,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2162,Z5449,Z2162,Z2162⟩,⟨(R u57 Z2914 57),Z6138,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4128,Z7257,(R Z462 u14 14)⟩,⟨Z1418,(R Z5145 u103 103),Z1418,Z1418⟩,⟨(R u112 Z2375 112),Z5575,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u121 Z3036 121),(R Z6412 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4289,(R Z7455 u80 80),(R u15 Z712 15)⟩,⟨Z1712,(R (R Z5250 u23 23) u87 87),Z1712,Z1712⟩,⟨Z2611,(R Z5740 u103 103),Z2611,Z2611⟩,⟨Z3317,(R Z6716 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,Z6929,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4552 u103 103),(R Z7844 u108 108),(R u117 Z1059 117)⟩,⟨Z1973,(R Z5363 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z5872,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3806,Z7148,(R u78 Z263 78)⟩,⟨Z1311,(R (R Z5061 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2195,Z5479,Z2195,Z2195⟩,⟨(R u121 Z2935 121),Z6210,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z529,Z4188,Z7290,Z529⟩,⟨(R u96 Z1438 96),Z5171,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u78 Z2394 78),Z5663,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3072,(R Z6496 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z817 1),Z4340,(R Z7483 u80 80),(R u1 Z817 1)⟩,⟨Z1762,(R (R Z5271 u23 23) u87 87),Z1762,Z1762⟩,⟨Z2667,Z5774,Z2667,Z2667⟩,⟨Z3380,Z6752,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3696,Z6962,(R u4 Z150 4)⟩,⟨Z1102,Z4586,Z1102,Z1102⟩,⟨(R u112 Z2067 112),Z5388,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2807 53),Z5998,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R Z7188 u80 80),(R u4 Z345 4)⟩,⟨Z1341,Z5080,Z1341,Z1341⟩,⟨(R Z2239 u108 108),(R Z5521 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z2951 57),(R Z6274 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4213 u23 23) u87 87),(R Z7378 u108 108),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R (R Z5202 u23 23) u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2482 112),Z5684,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6549 u94 94) u108 108),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z895,(R Z4380 u103 103),Z7544,Z895⟩,⟨(R u4 Z1825 4),(R (R Z5289 u23 23) u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z5792,Z2699,Z2699⟩,⟨Z3488,(R Z6791 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,Z7005,(R u68 Z166 68)⟩,⟨(R (R Z1206 u23 23) u32 32),Z4640,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u121 Z2121 121),Z5411,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6070,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R Z7217 u94 94),(R u1 Z395 1)⟩,⟨Z1375,Z5106,Z1375,Z1375⟩,⟨Z2325,Z5545,Z2325,Z2325⟩,⟨Z2998,(R Z6342 u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4238 u23 23) u87 87),(R Z7430 u80 80),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5220 u23 23) u87 87),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2560,Z5707,Z2560,Z2560⟩,⟨(R u64 Z3221 64),Z6618,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z958,Z4484,Z7663,Z958⟩,⟨Z1871,(R (R Z5311 u23 23) u87 87),Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z5815,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3550,(R Z6874 u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R Z6886 u80 80),(R u1 Z11 1)⟩,⟨(R Z969 u87 87),Z4500,(R Z7693 u94 94),(R Z969 u87 87)⟩,⟨(R u117 Z1903 117),Z5317,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z5828,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3738,Z7014,(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),Z4677,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2131,Z5419,Z2131,Z2131⟩,⟨Z2895,Z6102,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),Z3886,Z7234,(R u65 Z422 65)⟩,⟨Z1387,Z5114,Z1387,Z1387⟩,⟨Z2344,Z5555,Z2344,Z2344⟩,⟨(R u57 Z3003 57),(R Z6362 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4245 u23 23) u87 87),(R Z7441 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5226 u23 23) u87 87),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2585,(R Z5716 u103 103),Z2585,Z2585⟩,⟨(R Z3259 u128 128),Z6642,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z6915,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4529 u103 103),Z7784,(R u68 Z1008 68)⟩,⟨Z1949,Z5338,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z5861,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R (R Z7077 u80 80) u108 108),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),Z4711,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2182,(R Z5454 u103 103),Z2182,Z2182⟩,⟨(R u57 Z2921 57),Z6162,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,Z4142,(R Z7267 u108 108),Z476⟩,⟨Z1423,Z5155,Z1423,Z1423⟩,⟨(R u78 Z2383 78),Z5583,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3041 121),Z6434,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4304,(R (R Z7463 u80 80) u108 108),(R u15 Z717 15)⟩,⟨Z1729,(R (R Z5257 u23 23) u87 87),Z1729,Z1729⟩,⟨Z2635,(R Z5746 u103 103),Z2635,Z2635⟩,⟨Z3351,Z6722,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z6937 u80 80),Z88⟩,⟨Z1078,Z4566,Z1078,Z1078⟩,⟨Z1984,(R Z5372 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z5958,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z3827,(R Z7173 u80 80),Z281⟩,⟨Z1322,(R (R Z5067 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2212,Z5487,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6222,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4194 u23 23) u87 87),(R Z7299 u80 80),(R Z544 u79 79)⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨Z2415,Z5669,Z2415,Z2415⟩,⟨(R Z3100 u128 128),(R Z6533 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4353,(R Z7502 u94 94),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5276 u23 23) u87 87),Z1782,Z1782⟩,⟨Z2678,Z5779,Z2678,Z2678⟩,⟨Z3418,(R Z6759 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,Z6989,(R u4 Z155 4)⟩,⟨Z1118,Z4600,Z1118,Z1118⟩,⟨(R u112 Z2076 112),Z5394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2820 53),Z6022,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7194 u80 80),(R u4 Z353 4)⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨(R Z2264 u48 48),Z5528,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z2956 57),(R Z6302 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4220 u23 23) u87 87),(R Z7403 u80 80),(R (R Z595 u80 80) u108 108)⟩,⟨Z1518,(R (R Z5207 u23 23) u87 87),Z1518,Z1518⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),Z5695,(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩,⟨(R u64 Z3172 64),(R Z6561 u94 94),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z913,Z4406,Z7586,Z913⟩,⟨(R u4 Z1834 4),(R (R Z5300 u23 23) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z5804,Z2705,Z2705⟩,⟨Z3498,(R Z6813 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R Z6902 u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4506,(R Z7724 u108 108),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5322,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z5832,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3749,Z7031,Z175⟩,⟨(R u96 Z1228 96),Z4684,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2147,Z5425,Z2147,Z2147⟩,⟨Z2904,Z6118,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z3892,(R Z7249 u94 94),(R u65 Z430 65)⟩,⟨Z1391,Z5133,Z1391,Z1391⟩,⟨Z2348,Z5560,Z2348,Z2348⟩,⟨(R u57 Z3013 57),Z6378,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z4250 u23 23) u87 87),(R (R Z7447 u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5231 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5723 u103 103),Z2602,Z2602⟩,⟨(R u64 Z3265 64),(R Z6673 u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z6922 u94 94),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z4536 u103 103),Z7801,(R u68 Z1015 68)⟩,⟨Z1961,Z5355,Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z5865,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z244,Z3795,(R Z7129 u94 94),Z244⟩,⟨Z1288,Z4728,Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z5462 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z2928 57),Z6182,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4166,Z7276,(R u78 Z485 78)⟩,⟨(R u96 Z1427 96),Z5162,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5653 u103 103),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3061,Z6462,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z721 15),Z4322,(R (R Z7469 u80 80) u108 108),(R u15 Z721 15)⟩,⟨Z1738,(R (R (R Z5263 u23 23) u87 87) u103 103),Z1738,Z1738⟩,⟨Z2647,(R Z5751 u103 103),Z2647,Z2647⟩,⟨Z3357,(R Z6726 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,(R (R Z6941 u80 80) u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z4574,Z1087,Z1087⟩,⟨Z2003,Z5378,Z2003,Z2003⟩,⟨(R u117 Z2784 117),Z5974,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3833,Z7179,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1334,(R (R Z5071 u23 23) u87 87),Z1334,Z1334⟩,⟨Z2230,Z5500,Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z6246,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4200 u23 23) u87 87),(R Z7303 u80 80),(R u4 Z551 4)⟩,⟨Z1471,(R (R Z5193 u23 23) u87 87),Z1471,Z1471⟩,⟨(R u15 Z2419 15),Z5675,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3105,(R Z6540 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z859,Z4360,(R Z7517 u108 108),Z859⟩,⟨(R Z1813 u103 103),(R (R Z5281 u23 23) u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z5783,Z2690,Z2690⟩,⟨Z3467,(R Z6782 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3721,(R (R Z6996 u94 94) u108 108),(R u68 Z159 68)⟩,⟨(R Z1126 u94 94),Z4616,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z5404,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6046,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R Z7198 u80 80),(R u68 Z372 68)⟩,⟨Z1367,Z5093,Z1367,Z1367⟩,⟨Z2295,(R Z5532 u103 103),Z2295,Z2295⟩,⟨(R u121 Z2976 121),(R Z6314 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z619,(R (R Z4229 u23 23) u87 87),(R (R Z7413 u80 80) u94 94),Z619⟩,⟨Z1566,(R (R Z5212 u23 23) u87 87),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5699,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3205 u128 128),(R Z6582 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z917,Z4414,Z7599,Z917⟩,⟨(R u68 Z1848 68),(R (R Z5304 u23 23) u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2713,Z5808,Z2713,Z2713⟩,⟨Z3506,(R Z6834 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R Z6907 u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z4511,(R Z7744 u94 94),(R u4 Z986 4)⟩,⟨Z1935,Z5328,Z1935,Z1935⟩,⟨(R u117 Z2739 117),Z5836,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3776,(R Z7038 u80 80),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),Z4692,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,(R Z5443 u103 103),Z2157,Z2157⟩,⟨(R Z2909 u128 128),(R Z6130 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z450,(R (R Z4122 u23 23) u87 87),(R Z7253 u94 94),Z450⟩,⟨Z1398,(R Z5138 u103 103),Z1398,Z1398⟩,⟨Z2365,Z5565,Z2365,Z2365⟩,⟨(R u121 Z3027 121),Z6406,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4272 u103 103),(R (R Z7451 u80 80) u94 94),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R (R (R Z5247 u23 23) u87 87) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R Z5730 u103 103),Z2608,Z2608⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6694,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,Z6926,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4544 u103 103),(R Z7825 u108 108),(R u53 Z1032 53)⟩,⟨Z1968,Z5360,Z1968,Z1968⟩,⟨(R u53 Z2756 53),Z5869,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3801,(R Z7140 u108 108),(R Z253 u14 14)⟩,⟨Z1302,(R (R Z5057 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2191,Z5471,Z2191,Z2191⟩,⟨(R u121 Z2932 121),(R Z6196 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4182,(R Z7285 u108 108),(R u15 Z512 15)⟩,⟨(R u96 Z1432 96),Z5168,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2391,(R Z5660 u103 103),Z2391,Z2391⟩,⟨(R u64 Z3069 64),Z6486,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4330,(R Z7476 u80 80),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1755,(R (R (R Z5267 u23 23) u87 87) u103 103),Z1755,Z1755⟩,⟨Z2662,Z5760,Z2662,Z2662⟩,⟨Z3375,Z6742,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,Z6948,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1097,Z4580,Z1097,Z1097⟩,⟨Z2053,Z5382,Z2053,Z2053⟩,⟨(R u117 Z2788 117),(R Z5989 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R Z7183 u108 108),(R u4 Z339 4)⟩,⟨Z1338,(R Z5077 u103 103),Z1338,Z1338⟩,⟨(R Z2236 u108 108),Z5506,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z2948 57),Z6258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4209 u23 23) u87 87) u103 103),(R (R Z7357 u94 94) u108 108),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),(R (R Z5198 u23 23) u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2430 112),Z5681,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6545 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z885,Z4368,(R Z7527 u94 94),Z885⟩,⟨(R Z1817 u103 103),(R (R Z5286 u23 23) u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2694,Z5787,Z2694,Z2694⟩,⟨Z3472,(R Z6787 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7001,(R u68 Z163 68)⟩,⟨Z1195,Z4632,Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z5408,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2874 64),(R Z6062 u94 94),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z387,Z3878,(R Z7205 u94 94),Z387⟩,⟨Z1372,Z5100,Z1372,Z1372⟩,⟨Z2319,(R Z5540 u103 103),Z2319,Z2319⟩,⟨(R u121 Z2980 121),(R (R Z6330 u80 80) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4234 u23 23) u87 87),(R Z7421 u80 80),(R u78 Z634 78)⟩,⟨(R u96 Z1583 96),(R (R Z5217 u23 23) u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5704,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3209 u94 94),Z6606,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z941,Z4476,(R (R Z7647 u94 94) u108 108),Z941⟩,⟨(R u68 Z1860 68),(R (R Z5308 u23 23) u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,Z5812,Z2717,Z2717⟩,⟨Z3534,Z6863,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6911,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4518 u103 103),(R (R Z7761 u94 94) u108 108),(R u68 Z999 68)⟩,⟨Z1945,Z5332,Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z5856,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3783,(R Z7053 u80 80),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z4704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2167,Z5450,Z2167,Z2167⟩,⟨(R u57 Z2916 57),Z6140,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,Z4132,Z7258,Z464⟩,⟨(R Z1419 u32 32),(R Z5147 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2376 112),Z5576,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 Z3037 121),Z6418,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4290,(R Z7457 u80 80),(R u15 Z713 15)⟩,⟨Z1715,(R (R Z5253 u23 23) u87 87),Z1715,Z1715⟩,⟨Z2613,(R Z5741 u103 103),Z2613,Z2613⟩,⟨Z3321,Z6718,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,(R Z6933 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4556,(R Z7846 u108 108),(R u117 Z1067 117)⟩,⟨Z1974,(R Z5368 u103 103),Z1974,Z1974⟩,⟨(R u53 Z2760 53),(R Z5914 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3808,Z7150,(R u78 Z268 78)⟩,⟨Z1312,(R (R (R Z5062 u23 23) u87 87) u103 103),Z1312,Z1312⟩,⟨Z2196,Z5482,Z2196,Z2196⟩,⟨(R u121 Z2936 121),(R Z6213 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z535,(R (R Z4189 u23 23) u87 87),(R Z7295 u80 80),Z535⟩,⟨(R u96 Z1439 96),Z5182,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z5664,Z2401,Z2401⟩,⟨Z3076,Z6502,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z819 1),Z4345,(R Z7486 u80 80),(R u1 Z819 1)⟩,⟨Z1763,(R (R Z5272 u23 23) u87 87),Z1763,Z1763⟩,⟨Z2668,Z5775,Z2668,Z2668⟩,⟨Z3382,Z6753,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3707,(R Z6972 u94 94),(R u4 Z151 4)⟩,⟨Z1103,Z4587,Z1103,Z1103⟩,⟨(R u112 Z2070 112),Z5389,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2808 53),Z6000,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R Z7190 u80 80),(R u4 Z346 4)⟩,⟨Z1348,Z5082,Z1348,Z1348⟩,⟨(R Z2240 u108 108),Z5522,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z2952 57),(R Z6276 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4214 u23 23) u87 87),(R Z7398 u80 80),(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5203 u23 23) u87 87),Z1499,Z1499⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z5685,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6550 u94 94) u108 108),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z897,Z4382,Z7546,Z897⟩,⟨(R u4 Z1827 4),(R (R Z5290 u23 23) u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z5793,Z2700,Z2700⟩,⟨Z3489,(R Z6796 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,Z7006,(R u68 Z167 68)⟩,⟨(R (R Z1207 u23 23) u32 32),Z4642,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2123 121),Z5412,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2879 64),Z6074,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3882,Z7223,(R u1 Z396 1)⟩,⟨Z1377,Z5107,Z1377,Z1377⟩,⟨Z2330,Z5547,Z2330,Z2330⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4240 u23 23) u87 87),(R (R Z7434 u80 80) u94 94),(R u78 Z685 78)⟩,⟨(R u96 Z1637 96),(R (R Z5221 u23 23) u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2573,(R Z5708 u103 103),Z2573,Z2573⟩,⟨Z3237,Z6622,Z3237,Z3237⟩⟩,⟨⟨(R Z964 u87 87),Z4492,Z7667,(R Z964 u87 87)⟩,⟨(R u53 Z1874 53),(R (R Z5312 u23 23) u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z5816,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R Z6876 u108 108),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z6893,(R u1 Z12 1)⟩,⟨Z970,Z4501,(R Z7695 u94 94),Z970⟩,⟨(R u117 Z1905 117),Z5318,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z5829,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3739,Z7019,(R u68 Z172 68)⟩,⟨(R u96 Z1223 96),Z4679,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2136,(R Z5420 u103 103),Z2136,Z2136⟩,⟨Z2897,(R Z6110 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),Z3889,(R Z7238 u94 94),(R u65 Z424 65)⟩,⟨Z1388,Z5128,Z1388,Z1388⟩,⟨Z2345,Z5556,Z2345,Z2345⟩,⟨(R u57 Z3010 57),Z6370,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z4246 u23 23) u87 87),(R Z7442 u80 80),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5227 u23 23) u87 87),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2598,(R Z5720 u103 103),Z2598,Z2598⟩,⟨(R Z3260 u128 128),Z6646,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3599,(R Z6917 u80 80),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4530 u103 103),Z7785,(R u68 Z1010 68)⟩,⟨Z1950,Z5339,Z1950,Z1950⟩,⟨(R u117 Z2749 117),Z5862,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3791,(R Z7078 u80 80),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z4716,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u108 108),(R Z5455 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z2922 57),Z6170,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4146 u103 103),Z7270,(R u78 Z478 78)⟩,⟨Z1424,Z5156,Z1424,Z1424⟩,⟨(R u78 Z2384 78),Z5584,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3052,Z6442,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z718 15),Z4309,(R Z7464 u80 80),(R u15 Z718 15)⟩,⟨Z1734,(R (R (R Z5258 u23 23) u87 87) u103 103),Z1734,Z1734⟩,⟨Z2639,(R Z5747 u103 103),Z2639,Z2639⟩,⟨Z3352,Z6723,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,(R Z6938 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1081,Z4568,Z1081,Z1081⟩,⟨Z1985,Z5373,Z1985,Z1985⟩,⟨(R u117 Z2781 117),Z5962,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3828,Z7176,(R Z304 u23 23)⟩,⟨Z1328,(R (R Z5068 u23 23) u87 87),Z1328,Z1328⟩,⟨Z2214,Z5496,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6226,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4196 u23 23) u87 87),(R Z7300 u80 80),(R Z545 u79 79)⟩,⟨Z1455,Z5190,Z1455,Z1455⟩,⟨(R u15 Z2416 15),Z5670,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6534 u94 94),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4354,(R Z7507 u108 108),(R u65 Z849 65)⟩,⟨Z1789,(R (R Z5277 u23 23) u87 87),Z1789,Z1789⟩,⟨Z2679,Z5780,Z2679,Z2679⟩,⟨Z3420,Z6760,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3716,(R Z6992 u94 94),(R u4 Z156 4)⟩,⟨(R Z1123 u94 94),Z4604,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u103 103),Z5395,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2833 117),Z6034,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R Z7195 u80 80),(R u68 Z361 68)⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨Z2266,Z5529,Z2266,Z2266⟩,⟨(R u121 Z2973 121),(R Z6306 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z599,(R (R Z4221 u23 23) u87 87),(R Z7407 u80 80),Z599⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5208 u23 23) u87 87),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z5696,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩,⟨(R u64 Z3173 64),(R Z6562 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z914,Z4408,(R (R Z7592 u94 94) u108 108),Z914⟩,⟨(R u4 Z1836 4),(R (R Z5301 u23 23) u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,Z5805,Z2706,Z2706⟩,⟨Z3500,Z6823,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z6904,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z4508,Z7730,(R u4 Z980 4)⟩,⟨(R Z1919 u103 103),Z5324,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2736 53),Z5833,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3756,Z7032,(R u1 Z176 1)⟩,⟨(R Z1231 u87 87),Z4686,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2149,Z5426,Z2149,Z2149⟩,⟨(R Z2906 u128 128),Z6122,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3906 u23 23) u87 87),(R Z7250 u94 94),(R u65 Z431 65)⟩,⟨Z1392,Z5134,Z1392,Z1392⟩,⟨Z2353,Z5562,Z2353,Z2353⟩,⟨(R u57 Z3014 57),(R Z6382 u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4252 u23 23) u87 87),(R (R (R Z7448 u80 80) u94 94) u108 108),(R u15 Z706 15)⟩,⟨(R u65 Z1692 65),(R (R Z5232 u23 23) u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z5724 u103 103),Z2605,Z2605⟩,⟨(R u64 Z3266 64),(R Z6674 u108 108),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z6923,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4538 u103 103),(R Z7808 u108 108),(R u68 Z1016 68)⟩,⟨Z1962,Z5357,Z1962,Z1962⟩,⟨Z2753,Z5866,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z3797,(R (R Z7132 u94 94) u108 108),(R Z249 u14 14)⟩,⟨Z1293,Z4730,Z1293,Z1293⟩,⟨Z2187,Z5464,Z2187,Z2187⟩,⟨(R u57 Z2929 57),Z6186,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z490,Z4177,(R Z7278 u108 108),Z490⟩,⟨Z1429,Z5163,Z1429,Z1429⟩,⟨(R u112 Z2388 112),(R Z5655 u103 103),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u64 Z3064 64),Z6466,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4324,(R Z7471 u80 80),(R u15 Z722 15)⟩,⟨Z1743,(R (R (R Z5264 u23 23) u87 87) u103 103),Z1743,Z1743⟩,⟨Z2649,(R Z5752 u103 103),Z2649,Z2649⟩,⟨Z3359,Z6727,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R Z6942 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z4576,Z1088,Z1088⟩,⟨Z2030,Z5379,Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z5978,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3835,Z7180,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1335 u94 94),(R (R Z5072 u23 23) u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,Z5501,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6252,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4205 u23 23) u87 87),(R Z7304 u80 80),(R u4 Z554 4)⟩,⟨Z1472,(R (R Z5194 u23 23) u87 87),Z1472,Z1472⟩,⟨(R u15 Z2420 15),Z5676,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6541 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z864,Z4362,Z7520,Z864⟩,⟨(R Z1814 u103 103),(R (R Z5282 u23 23) u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2691,Z5784,Z2691,Z2691⟩,⟨Z3469,(R (R Z6783 u80 80) u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R Z6997 u94 94),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),Z4620,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z5405,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,Z6050,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R Z7199 u80 80),(R u68 Z373 68)⟩,⟨Z1368,Z5094,Z1368,Z1368⟩,⟨Z2302,(R Z5533 u103 103),Z2302,Z2302⟩,⟨(R u121 Z2977 121),(R Z6318 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4230 u23 23) u87 87),(R Z7415 u80 80),(R u78 Z631 78)⟩,⟨(R u15 Z1569 15),(R (R Z5213 u23 23) u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5701,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6585,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z926,(R Z4470 u103 103),(R Z7623 u108 108),Z926⟩,⟨(R u68 Z1851 68),(R (R Z5305 u23 23) u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2714,Z5809,Z2714,Z2714⟩,⟨Z3527,Z6835,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z6908,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z4512,(R Z7746 u94 94),(R u4 Z987 4)⟩,⟨Z1937,(R Z5329 u103 103),Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z5837,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3778,(R Z7043 u94 94),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),Z4696,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z5445,Z2159,Z2159⟩,⟨(R Z2910 u128 128),(R Z6132 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z456,(R (R Z4124 u23 23) u87 87),(R Z7254 u94 94),Z456⟩,⟨Z1403,(R Z5143 u103 103),Z1403,Z1403⟩,⟨(R (R Z2372 u14 14) u48 48),Z5573,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u121 Z3028 121),(R Z6409 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4274,(R Z7453 u80 80),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),(R (R Z5248 u23 23) u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,(R Z5731 u103 103),Z2609,Z2609⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6702,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R Z6927 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4546 u103 103),Z7828,(R u117 Z1056 117)⟩,⟨Z1971,Z5361,Z1971,Z1971⟩,⟨(R u53 Z2757 53),Z5870,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3803,Z7141,(R Z254 u14 14)⟩,⟨Z1305,(R (R Z5058 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2193,Z5472,Z2193,Z2193⟩,⟨(R u121 Z2933 121),Z6202,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,Z4183,Z7287,Z517⟩,⟨(R u96 Z1433 96),Z5169,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2392 78),(R Z5661 u103 103),(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u64 Z3070 64),(R Z6493 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z811,Z4336,(R (R Z7479 u80 80) u108 108),Z811⟩,⟨Z1760,(R (R Z5268 u23 23) u87 87),Z1760,Z1760⟩,⟨Z2665,Z5765,Z2665,Z2665⟩,⟨Z3376,(R Z6749 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,(R Z6949 u94 94),(R u4 Z146 4)⟩,⟨Z1098,Z4582,Z1098,Z1098⟩,⟨(R Z2055 u48 48),Z5386,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2789 117),(R Z5990 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,Z7184,(R u4 Z340 4)⟩,⟨(R Z1339 u94 94),Z5078,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2237 u108 108),Z5507,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z2949 57),Z6262,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4210 u23 23) u87 87) u103 103),(R Z7359 u94 94),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),(R (R Z5199 u23 23) u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2433 112),Z5682,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6546 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z887,Z4374,Z7540,Z887⟩,⟨Z1818,(R (R Z5287 u23 23) u87 87),Z1818,Z1818⟩,⟨Z2697,Z5788,Z2697,Z2697⟩,⟨Z3475,(R (R Z6788 u80 80) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,Z7002,(R u68 Z164 68)⟩,⟨(R (R Z1203 u23 23) u32 32),Z4636,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2117 121),Z5409,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2876 64),(R Z6064 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,Z7206,(R u1 Z389 1)⟩,⟨Z1373,Z5101,Z1373,Z1373⟩,⟨Z2320,Z5542,Z2320,Z2320⟩,⟨(R u121 Z2981 121),(R Z6334 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4236 u23 23) u87 87),(R (R Z7424 u80 80) u94 94),(R u78 Z635 78)⟩,⟨(R u96 Z1586 96),(R (R Z5218 u23 23) u87 87),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5705,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3211,(R Z6610 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z942 u23 23),Z4480,(R Z7648 u94 94),(R Z942 u23 23)⟩,⟨(R u68 Z1863 68),(R (R Z5309 u23 23) u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,Z5813,Z2718,Z2718⟩,⟨Z3546,(R Z6864 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z6912 u108 108),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4520 u103 103),(R Z7771 u108 108),(R u68 Z1002 68)⟩,⟨Z1946,Z5334,Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z5858,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3784,(R Z7074 u80 80),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z4706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z5451,Z2171,Z2171⟩,⟨(R u57 Z2917 57),Z6142,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4134,Z7259,(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),Z5148,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2377 112),Z5577,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u121 Z3038 121),Z6422,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4292,(R Z7458 u80 80),(R u15 Z714 15)⟩,⟨Z1720,(R (R Z5254 u23 23) u87 87),Z1720,Z1720⟩,⟨Z2622,(R Z5742 u103 103),Z2622,Z2622⟩,⟨Z3331,Z6719,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R Z6934 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4558,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5369 u103 103),Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z5923,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3809,(R Z7163 u108 108),(R u78 Z269 78)⟩,⟨Z1313,(R (R Z5063 u23 23) u87 87),Z1313,Z1313⟩,⟨Z2198,Z5484,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z6214 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4190 u23 23) u87 87),(R Z7296 u80 80),(R Z540 u79 79)⟩,⟨Z1444,Z5184,Z1444,Z1444⟩,⟨Z2412,Z5666,Z2412,Z2412⟩,⟨Z3087,Z6510,Z3087,Z3087⟩⟩,⟨⟨Z833,Z4348,(R Z7491 u94 94),Z833⟩,⟨Z1764,(R (R Z5273 u23 23) u87 87),Z1764,Z1764⟩,⟨Z2669,Z5776,Z2669,Z2669⟩,⟨Z3412,(R Z6754 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,Z6976,(R u4 Z152 4)⟩,⟨Z1105,Z4588,Z1105,Z1105⟩,⟨(R u112 Z2071 112),Z5391,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2809 53),Z6002,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,(R Z7191 u80 80),(R u4 Z347 4)⟩,⟨Z1349,Z5084,Z1349,Z1349⟩,⟨Z2241,Z5523,Z2241,Z2241⟩,⟨(R u57 Z2953 57),Z6286,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4216 u23 23) u87 87),(R Z7399 u80 80),(R u68 Z574 68)⟩,⟨Z1505,(R (R Z5204 u23 23) u87 87),Z1505,Z1505⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),Z5686,(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩,⟨Z3158,(R (R Z6552 u94 94) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z901,Z4397,(R Z7557 u108 108),Z901⟩,⟨(R u4 Z1828 4),(R (R Z5291 u23 23) u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z5794,Z2701,Z2701⟩,⟨Z3491,Z6798,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,Z7007,(R u68 Z168 68)⟩,⟨(R Z1208 u32 32),Z4644,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z5414,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,Z6078,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R Z7228 u94 94),(R u65 Z415 65)⟩,⟨Z1379,Z5109,Z1379,Z1379⟩,⟨Z2334,Z5548,Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z6354,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4241 u23 23) u87 87),(R Z7436 u80 80),(R u78 Z687 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5223 u23 23) u87 87),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2576,(R Z5713 u103 103),Z2576,Z2576⟩,⟨Z3256,Z6630,Z3256,Z3256⟩⟩,⟨⟨(R Z966 u87 87),Z4494,Z7669,(R Z966 u87 87)⟩,⟨(R u53 Z1879 53),Z5313,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z5824,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3564,Z6879,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33023 ok33023)
