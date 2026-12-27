import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s21006 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547525812344) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 1135033558257041510) (lf 11745452195) (lf 11745452195)) (node (lf 134154513055892) (lf 7010591492808599076886) (lf 134154513055892) (lf 134154513055892)) (lf 3211543)) (node (node (lf 13624270987) (lf 1026940572411920474) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 1044959918186889238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 128108474179749) (lf 999895880608481328) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 10256777027746147745798) (lf 9371864822732938641460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015844126878) (lf 1022439173552586808) (lf 105015844126878) (lf 105015844126878)) (lf 16040730801) (lf 119857371365383)) (node (node (lf 7010483411371519295630) (lf 9371927876426256826426) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 51132727140421) (lf 7010591487311040937996) (lf 51132727140421) (lf 51132727140421)) (lf 2089211) (lf 918836587625283642))) (node (node (node (lf 1597579) (lf 1144009973467955246) (lf 1597579) (lf 1597579)) (node (lf 103365905514636) (lf 1022425976460066828) (lf 103365905514636) (lf 103365905514636)) (node (lf 1126021967331868826) (lf 1153025968546758682) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227941)) (node (node (lf 113811198828687) (lf 810743596210094126) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 1022420480244023328) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 140749837140024) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 1270064576834265106) (lf 1135006070466347060) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1441185969645944864) (lf 140752723607612) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 679987) (lf 95666437799982)) (node (node (lf 88255274414891845003001860) (lf 112158239801420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232238784583) (lf 1153006176531857422) (lf 52232238784583) (lf 52232238784583)) (lf 14093884496544902529086) (lf 981896878013235276))) (node (node (node (lf 319495) (lf 125354929586230) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 1022425976594284558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114587343) (lf 1153022670414479392) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 5436219409) (lf 918829987267182638) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 1022439172210409508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909355) (lf 1153043563148984382) (lf 909355) (lf 909355)) (lf 3375481)) (node (node (lf 8043618172539877081226) (lf 139646433148982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630151028807) (lf 140750776721478) (lf 56630151028807) (lf 56630151028807)) (lf 8121131109) (lf 837768495797583924)) (node (node (lf 783718705347707014) (lf 981897976518230094) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131405532684431) (lf 1153025967741452302) (lf 131405532684431) (lf 131405532684431)) (lf 3162371) (lf 1144027564110495822))) (node (node (node (lf 1187975) (lf 1035940075085283404) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 1022425976996937748) (lf 12148170915) (lf 12148170915)) (node (lf 17248690337) (lf 1153049058962374692) (lf 17248690337) (lf 17248690337)) (lf 3178821)) (node (node (lf 10403094675) (lf 98964100005940) (lf 10403094675) (lf 10403094675)) (node (lf 2072765) (lf 1022418282294476848) (lf 2072765) (lf 2072765)) (lf 8523735143) (lf 3473791)) (node (node (lf 103364831641740) (lf 8043699252721969889338) (lf 103364831641740) (lf 103364831641740)) (node (lf 1663051) (lf 5903597691702104670220) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 102263641554998)) (node (node (lf 11342766245) (lf 1144040757645852758) (lf 11342766245) (lf 11342766245)) (node (lf 1712333) (lf 6125057704176870785044) (lf 1712333) (lf 1712333)) (lf 3244301) (lf 1035953267547095140)))) (node (node (node (node (lf 155659) (lf 1144052852743716988) (lf 155659) (lf 155659)) (node (lf 11879669925) (lf 1022395190134030348) (lf 11879669925) (lf 11879669925)) (node (lf 52233044189267) (lf 1153025968278323222) (lf 52233044189267) (lf 52233044189267)) (lf 3326231)) (node (node (lf 1206973497100812292) (lf 1144034162723766362) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638441930775) (lf 846761398985261082) (lf 34638441930775) (lf 34638441930775)) (node (lf 1099004218327990436) (lf 7010609525898806263864) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424599)) (node (node (lf 10604437638) (lf 9298086853637220974644) (lf 10604437638) (lf 10604437638)) (node (lf 139650795946142) (lf 1022421581634715708) (lf 139650795946142) (lf 139650795946142)) (lf 140753462165712) (lf 10604306552)) (node (node (lf 8191210140627843072142) (lf 1035930176930496570) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 51132458639373) (lf 1153024868095590412) (lf 51132458639373) (lf 51132458639373)) (lf 68727329235005) (lf 1026922978548154426))) (node (node (node (lf 7158066364012550996100) (lf 927840489888661556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 140752723214348) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725718605901) (lf 7305649331493499338784) (lf 68725718605901) (lf 68725718605901)) (lf 3211559)) (node (node (lf 7600842271574581174406) (lf 837765192095285294) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416614568) (lf 124805307924512) (lf 12416614568) (lf 12416614568)) (node (lf 15638257893) (lf 1153029269363392572) (lf 15638257893) (lf 15638257893)) (lf 3457383)) (node (node (lf 12550660251) (lf 1026922976333217846) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 1044959920871243838) (lf 13624713411) (lf 13624713411)) (lf 2007251) (lf 1035923578652311557)) (node (node (lf 12148088997) (lf 981896877006602316) (lf 12148088997) (lf 12148088997)) (node (lf 100949364644900102929465414) (lf 7305631307199385174030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141304358953151) (lf 1035940073541779532))) (node (node (node (lf 1368199) (lf 918836589168787514) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 140752723230734) (lf 1450033) (lf 1450033)) (node (lf 140202699612319) (lf 1153030366995988512) (lf 140202699612319) (lf 140202699612319)) (lf 3522871)) (node (node (lf 14026940559) (lf 1135002771931185198) (lf 14026940559) (lf 14026940559)) (node (lf 1548349) (lf 1022418281623388198) (lf 1548349) (lf 1548349)) (node (lf 1958115) (lf 1153043563551637572) (lf 1958115) (lf 1958115)) (lf 3187075)) (node (node (lf 10403094669) (lf 1135026961187029046) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821732469624815622) (lf 1022439175163199568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852564533) (lf 1026919680013271092)) (node (node (lf 1035923583015338118) (lf 9371981930616901648462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297806) (lf 1153035863346249742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3416479) (lf 9060679766))) (node (node (node (lf 1384593) (lf 113260301566030) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 1022401787874983958) (lf 1482805) (lf 1482805)) (node (lf 811075) (lf 8191210143922015158310) (lf 811075) (lf 811075)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 7600896326860307644468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341883) (lf 124806381666352) (lf 8523341883) (lf 8523341883)) (lf 8523735087) (lf 125353386082309)) (node (node (lf 88521357582479) (lf 9298077849736501100602) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893214411) (lf 6051198665889813790732) (lf 13893214411) (lf 13893214411)) (lf 7986667575) (lf 9060401206)) (node (node (lf 11879653541) (lf 8486529214475047567450) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 1153018271562596372) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 1135032459349426276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668115259438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025445) (lf 1022405085738827788) (lf 12685025445) (lf 12685025445)) (node (lf 52232909905947) (lf 1153035863883120662) (lf 52232909905947) (lf 52232909905947)) (lf 3277083)) (node (node (lf 1187981) (lf 1144039660281905252) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 1022425977399590938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563847118798886) (lf 855785090444673080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 3825410071) (lf 8486484157588052852788) (lf 3825410071) (lf 3825410071)) (node (lf 4228325409) (lf 1022425979681292348) (lf 4228325409) (lf 4228325409)) (lf 140753059315888) (lf 810743599364210734)) (node (node (lf 1319057) (lf 1144016568390189114) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 6051198666989325418510) (lf 114912724033677) (lf 114912724033677)) (lf 14020088513050138345532) (lf 102263507845178))) (node (node (node (lf 565253) (lf 98966650683444) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 1022405085873045518) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232909938767) (lf 6789194540624220913696) (lf 52232909938767) (lf 52232909938767)) (lf 3457327)) (node (node (lf 2214731791) (lf 7527109347266800336942) (lf 2214731791) (lf 2214731791)) (node (lf 34638710399003) (lf 1022408385884373028) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108541542568) (lf 1153043563014766652) (lf 128108541542568) (lf 128108541542568)) (lf 3457387)) (node (node (lf 12550627467) (lf 1026932871938015286) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 124807723843652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603) (lf 95666572296238)) (node (node (lf 1368103) (lf 1026932873280389196) (lf 1368103) (lf 1368103)) (node (lf 122609573945543) (lf 1153011674090078222) (lf 122609573945543) (lf 122609573945543)) (lf 9445881521099734106302) (lf 113258758062158))) (node (node (node (lf 204805) (lf 1026922980225876026) (lf 204805) (lf 204805)) (node (lf 1450159) (lf 1022405086275698708) (lf 1450159) (lf 1450159)) (node (lf 2105567) (lf 1153043561135718432) (lf 2105567) (lf 2105567)) (lf 3473723)) (node (node (lf 11879587985) (lf 1135002771931463726) (lf 11879587985) (lf 11879587985)) (node (lf 8389107765) (lf 1022424878693253158) (lf 8389107765) (lf 8389107765)) (node (lf 1859755) (lf 1153049061244076102) (lf 1859755) (lf 1859755)) (lf 3416479)) (node (node (lf 12684894357) (lf 1135032458745249846) (lf 12684894357) (lf 12684894357)) (node (lf 126457663250566) (lf 127558583386204) (lf 126457663250566) (lf 126457663250566)) (lf 16443547829) (lf 1035926879402246196)) (node (node (lf 3825541159) (lf 119854821228630) (lf 3825541159) (lf 3825541159)) (node (lf 12396576851988690042896) (lf 5903633724897170210836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178761) (lf 1026940570868416602))) (node (node (node (lf 1812045835) (lf 1135020366399242318) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 1022418280549646358) (lf 33538661720085) (lf 33538661720085)) (node (lf 1859779) (lf 1153035864956862502) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 10182836929063844724740) (lf 837768494790950964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576148527) (lf 140749300523056) (lf 34638576148527) (lf 34638576148527)) (lf 1958095) (lf 98966650806324)) (node (node (lf 105014032031895) (lf 1026922976333447226) (lf 105014032031895) (lf 105014032031895)) (node (lf 13893198019) (lf 6493974566855176880140) (lf 13893198019) (lf 13893198019)) (lf 1693419988264583224) (lf 9060679734)) (node (node (lf 15637815465) (lf 9298194960918998990938) (lf 15637815465) (lf 15637815465)) (node (lf 1728707) (lf 8191291198819703324692) (lf 1728707) (lf 1728707)) (lf 3326223) (lf 126452897874022)))) (node (node (node (node (lf 1204359) (lf 95668115521582) (lf 1204359) (lf 1204359)) (node (lf 103365905563812) (lf 846753702403866636) (lf 103365905563812) (lf 103365905563812)) (node (lf 104576584816600607743361050) (lf 1153018271965249562) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277089)) (node (node (lf 9961448974183116652550) (lf 1144052854421438588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136309) (lf 1022408385615937568) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266394310) (lf 1153029269094957112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 1269787) (lf 1026919679140855860) (lf 1269787) (lf 1269787)) (node (lf 4094042145) (lf 999902478013808700) (lf 4094042145) (lf 4094042145)) (lf 958515) (lf 918829990421299246)) (node (node (lf 8338730055520019054755) (lf 8486430127586663841868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713499443340) (lf 5903633721598635327502) (lf 112713499443340) (lf 112713499443340)) (lf 1153060609606975676) (lf 1144016568860000314))) (node (node (node (lf 1613957) (lf 112160789856310) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 1022418280012775438) (lf 105015240155279) (lf 105015240155279)) (node (lf 1576329145188302926) (lf 7231952427191074488352) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3375413)) (node (node (lf 3288473613) (lf 8412553062806469427246) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550600218) (lf 1022421580024102948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 893003) (lf 1153030369009254462) (lf 893003) (lf 893003)) (lf 3391859)) (node (node (lf 120407194820755) (lf 1026933971449659446) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369609413) (lf 1022431477910601798) (lf 15369609413) (lf 15369609413)) (lf 1728691) (lf 1144009971924451374)) (node (node (lf 88859811084653856798556166) (lf 1026933971449725006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 122609439695047) (lf 7010591488410552565774) (lf 122609439695047) (lf 122609439695047)) (lf 17249067261) (lf 1035941173053407310))) (node (node (node (lf 335897) (lf 1144016570537721914) (lf 335897) (lf 335897)) (node (lf 3691421747) (lf 1022418280415428628) (lf 3691421747) (lf 3691421747)) (node (lf 17248805025) (lf 846766896073637924) (lf 17248805025) (lf 17248805025)) (lf 3375425)) (node (node (lf 1543675923) (lf 927840484519755828) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 1022439172344627238) (lf 16980091067) (lf 16980091067)) (node (lf 8389501029) (lf 1153049062854688862) (lf 8389501029) (lf 8389501029)) (lf 3359103)) (node (node (lf 87971266199692) (lf 139646433427510) (lf 87971266199692) (lf 87971266199692)) (node (lf 7047028807) (lf 140752723886174) (lf 7047028807) (lf 7047028807)) (lf 8121147495) (lf 1135006071204577332)) (node (node (lf 7046766629) (lf 1135032458745249878) (lf 7046766629) (lf 7046766629)) (node (lf 14027448525) (lf 6051252713483388846100) (lf 14027448525) (lf 14027448525)) (lf 3293449) (lf 1135026961791287386))) (node (node (node (lf 10403029131) (lf 126454441230422) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 1022425977131155478) (lf 103916265447589) (lf 103916265447589)) (node (lf 64328745918533) (lf 1153025970023153712) (lf 64328745918533) (lf 64328745918533)) (lf 3457357)) (node (node (lf 1220755) (lf 918833285802065972) (lf 1220755) (lf 1220755)) (node (lf 105015911243935) (lf 1022421581366280248) (lf 105015911243935) (lf 105015911243935)) (lf 16040911023) (lf 113260301967438)) (node (node (lf 122608365592731) (lf 8412697184591615311930) (lf 122608365592731) (lf 122608365592731)) (node (lf 14698504331) (lf 8560009903114404757516) (lf 14698504331) (lf 14698504331)) (lf 1040507) (lf 139646903238710)) (node (node (lf 1433771) (lf 9372081016405773746266) (lf 1433771) (lf 1433771)) (node (lf 1728709) (lf 6789122477532624715798) (lf 1728709) (lf 1728709)) (lf 3277077) (lf 1144040757645852677))))) (node (node (node (node (node (lf 155653) (lf 139646903238776) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 1144040757646000230) (lf 12550791339) (lf 12550791339)) (node (lf 52232641372183) (lf 1153022669743390742) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 11476885643) (lf 1035947771666677850) (lf 11476885643) (lf 11476885643)) (node (lf 9002839869819446395028) (lf 1022407285701640218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1099005867797004484) (lf 140749300269104) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3260753)) (node (node (lf 84023517546404981246148614) (lf 8043708256622689763380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650796044462) (lf 1044959920468590648) (lf 139650796044462) (lf 139650796044462)) (lf 17248886993) (lf 119857371734106)) (node (node (lf 8191075032088930599054) (lf 8486529196882861523002) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535388872717) (lf 7231952416195958210572) (lf 44535388872717) (lf 44535388872717)) (lf 2056411) (lf 927843786880041018))) (node (node (node (lf 1335443) (lf 98966650142772) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1022431474018287628) (lf 1433647) (lf 1433647)) (node (lf 1126021967331803290) (lf 1153030366593335322) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260709)) (node (node (lf 6420178585566483398790) (lf 810743598491795502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639513) (lf 1022424878290599968) (lf 8120639513) (lf 8120639513)) (node (lf 66527500755045) (lf 1153043562746331192) (lf 66527500755045) (lf 66527500755045)) (lf 3359079)) (node (node (lf 1270064576834265098) (lf 1144013269855305780) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1597507) (lf 140754334220348) (lf 1597507) (lf 1597507)) (lf 111830139851395718072385586) (lf 981880385204600878)) (node (node (lf 12148056227) (lf 1135019264605601868) (lf 12148056227) (lf 12148056227)) (node (lf 44535523106831) (lf 6051252710184853962766) (lf 44535523106831) (lf 44535523106831)) (lf 14093884496544902398014) (lf 1026932874152804428))) (node (node (node (lf 581639) (lf 10604183606) (lf 581639) (lf 581639)) (node (lf 8781442908838841073806) (lf 1022431474152505358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966972575) (lf 1153024869437767712) (lf 14966972575) (lf 14966972575)) (lf 3408183)) (node (node (lf 9731956877) (lf 927837186521940014) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150619963546) (lf 1044959919126413348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811051) (lf 1153049060707205182) (lf 811051) (lf 811051)) (lf 3408249)) (node (node (lf 10805797013) (lf 1026940568519524406) (lf 10805797013) (lf 10805797013)) (node (lf 56630687948871) (lf 140752723689542) (lf 56630687948871) (lf 56630687948871)) (lf 8121131061) (lf 918833288956182580)) (node (node (lf 8486285992611741450374) (lf 9298140911126400680014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297862) (lf 1153029266276384782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195139) (lf 119855827861590))) (node (node (node (lf 1384583) (lf 112160790216780) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 1022431474555158548) (lf 12148170899) (lf 12148170899)) (node (lf 140752388227232) (lf 1153018272770555942) (lf 140752388227232) (lf 140752388227232)) (lf 3195205)) (node (node (lf 10403111059) (lf 1135006070465806388) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 846773493613166640) (lf 1564735) (lf 1564735)) (lf 7449927759) (lf 3506559)) (node (node (lf 88521357615255) (lf 8412634134196832010298) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302231115) (lf 6493893502061884063756) (lf 5302231115) (lf 5302231115)) (lf 8523800631) (lf 112159112134710)) (node (node (lf 11879653543) (lf 138546787582038) (lf 11879653543) (lf 11879653543)) (node (lf 14027432081) (lf 6493992585651732906004) (lf 14027432081) (lf 14027432081)) (lf 3260685) (lf 1035953267681312868)))) (node (node (node (node (lf 286731) (lf 1144052852273938439) (lf 286731) (lf 286731)) (node (lf 12685025451) (lf 1022398488668962828) (lf 12685025451) (lf 12685025451)) (node (lf 52233044189211) (lf 8191246163922941165590) (lf 52233044189211) (lf 52233044189211)) (lf 3162395)) (node (node (lf 9887797105876965343236) (lf 1035953269224816740) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 1022420479841370138) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892455) (lf 846777891189915704) (lf 1892455) (lf 1892455)) (lf 3473751)) (node (node (lf 86871553228934) (lf 98964100268084) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228358193) (lf 882808887701962812) (lf 4228358193) (lf 4228358193)) (lf 140753462165680) (lf 138549069406332)) (node (node (lf 1318945) (lf 9298194943326812946490) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 1153025967607234572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792364093) (lf 1026922978682372154))) (node (node (node (lf 106501) (lf 98966650404916) (lf 106501) (lf 106501)) (node (lf 25841409253391) (lf 1022398488803180558) (lf 25841409253391) (lf 25841409253391)) (node (lf 191321265094732) (lf 8191093047033168429088) (lf 191321265094732) (lf 191321265094732)) (lf 3227943)) (node (node (lf 7600842271574514024582) (lf 1035923578652377134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515688) (lf 1022439171941974048) (lf 1515688) (lf 1515688)) (node (lf 128108608659625) (lf 1153030368875036732) (lf 128108608659625) (lf 128108608659625)) (lf 3539303)) (node (node (lf 14698143899) (lf 1135009369000722486) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 140752723623998) (lf 13624729795) (lf 13624729795)) (lf 2007219) (lf 1035923580733145134)) (node (node (lf 15369314469) (lf 9298140910026889052236) (lf 15369314469) (lf 15369314469)) (node (lf 100949364644899552838074382) (lf 8191075022739054264334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140204310388927) (lf 112159246712908))) (node (node (node (lf 1630343) (lf 927843788423544890) (lf 1630343) (lf 1630343)) (node (lf 1369121227842846736) (lf 140754333843470) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 140202699514015) (lf 8191291205416773091360) (lf 140202699514015) (lf 140202699514015)) (lf 3359035)) (node (node (lf 10805715085) (lf 9298140893534214635566) (lf 10805715085) (lf 10805715085)) (node (lf 4094124085) (lf 846767996055027750) (lf 4094124085) (lf 4094124085)) (node (lf 1958091) (lf 1153035867104346182) (lf 1958091) (lf 1958091)) (lf 3219847)) (node (node (lf 12684845205) (lf 1144034160575987766) (lf 12684845205) (lf 12684845205)) (node (lf 113263053914246) (lf 1044959922079203408) (lf 113263053914246) (lf 113263053914246)) (lf 2072821) (lf 1026919677798285319)) (node (node (lf 1384489) (lf 1135020364117508174) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 140747018567694) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3514795) (lf 138547391594582))) (node (node (node (lf 92368641507460) (lf 981897979068366926) (lf 92368641507460) (lf 92368641507460)) (node (lf 33538930286629) (lf 1022405086409916438) (lf 33538930286629) (lf 33538930286629)) (node (lf 811043) (lf 1153025969352065062) (lf 811043) (lf 811043)) (lf 3162439)) (node (node (lf 1220629) (lf 837768492509249588) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 1044959919931719728) (lf 4228309039) (lf 4228309039)) (lf 7449731119) (lf 126452897726469)) (node (node (lf 105014166282391) (lf 9371864826031473524794) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758980291) (lf 6789068428839538032652) (lf 13758980291) (lf 13758980291)) (lf 17114783975) (lf 119855827861558)) (node (node (lf 12416524453) (lf 1026940569861783642) (lf 12416524453) (lf 12416524453)) (node (lf 5839151171) (lf 1153024868632461332) (lf 5839151171) (lf 5839151171)) (lf 3244303) (lf 1135032459483644004)))) (node (node (node (node (lf 1204357) (lf 837765198806204462) (lf 1204357) (lf 1204357)) (node (lf 11879620749) (lf 1022407284762116108) (lf 11879620749) (lf 11879620749)) (node (lf 104576584825608357357961290) (lf 140747555438614) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178785)) (node (node (lf 13758505101) (lf 1135033560538775654) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855638) (lf 1022431474957811738) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563297027211302) (lf 8191210153817619808312) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244381)) (node (node (lf 2214797333) (lf 981883682867068980) (lf 2214797333) (lf 2214797333)) (node (lf 4228259873) (lf 936852083230507068) (lf 4228259873) (lf 4228259873)) (lf 974965) (lf 810743599498428462)) (node (node (lf 2617548835) (lf 9372080998813587701818) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260804) (lf 6789068429939049660430) (lf 114362968260804) (lf 114362968260804)) (lf 114852565098911132447113276) (lf 102263642062906))) (node (node (node (lf 1155205) (lf 1135006072748081204) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 1022407284896333838) (lf 97318524510351) (lf 97318524510351)) (node (lf 69825364451415) (lf 1153018272367902752) (lf 69825364451415) (lf 69825364451415)) (lf 3522863)) (node (node (lf 3288473615) (lf 7600896323561772761134) (lf 3288473615) (lf 3288473615)) (node (lf 33539064422427) (lf 1022418281489170468) (lf 33539064422427) (lf 33539064422427)) (node (lf 909421) (lf 1153049060572987452) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 14698111115) (lf 112158239719478) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 1022439174357893188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056371) (lf 1135002772535476270)) (node (node (lf 30239724216359) (lf 1135019264605880396) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 1153012773601722382) (lf 114912858267791) (lf 114912858267791)) (lf 9445881521099733975230) (lf 981897977524863054))) (node (node (node (lf 204817) (lf 1035930179480633402) (lf 204817) (lf 204817)) (node (lf 1450153) (lf 1022407285298987028) (lf 1450153) (lf 1450153)) (node (lf 1826977) (lf 1153012775078117412) (lf 1826977) (lf 1826977)) (lf 3506491)) (node (node (lf 14027071633) (lf 1144009971320422446) (lf 14027071633) (lf 14027071633)) (node (lf 12685107381) (lf 1022425978204897318) (lf 12685107381) (lf 12685107381)) (node (lf 2056363) (lf 1153043564356943952) (lf 2056363) (lf 2056363)) (lf 3441021)) (node (node (lf 12684894349) (lf 1144039658134208566) (lf 12684894349) (lf 12684894349)) (node (lf 1035941177349128326) (lf 17181728860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007221) (lf 98964972961844)) (node (node (lf 7046766631) (lf 1135026961187029078) (lf 7046766631) (lf 7046766631)) (node (lf 12396576851988690042896) (lf 6051207677487115059220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211529) (lf 1035947767908483077))) (node (node (node (lf 1812062219) (lf 1144027565653999694) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337380) (lf 846759199962005526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1859747) (lf 1153043561538371622) (lf 1859747) (lf 1859747)) (lf 3293511)) (node (node (lf 1243022085866012676) (lf 9297996781644673400884) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 69823216705591) (lf 140754334122032) (lf 69823216705591) (lf 69823216705591)) (lf 1958063) (lf 10604306486)) (node (node (lf 122606218076311) (lf 1035930175722405946) (lf 122606218076311) (lf 122606218076311)) (node (lf 14698537163) (lf 6789122472035066576908) (lf 14698537163) (lf 14698537163)) (lf 1693419988264484920) (lf 138547391594550)) (node (node (lf 15637881001) (lf 9371981937213971415130) (lf 15637881001) (lf 15637881001)) (node (lf 1728659) (lf 6051252714582900473878) (lf 1728659) (lf 1728659)) (lf 3178773) (lf 1135033558256893957)))) (node (node (node (node (lf 1335431) (lf 981880386882322478) (lf 1335431) (lf 1335431)) (node (lf 96768433094796) (lf 1022420478901846028) (lf 96768433094796) (lf 96768433094796)) (node (lf 104576584825607806998102042) (lf 6936804518712649908250) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326241)) (node (node (lf 9961593089371192508422) (lf 810743594062610478) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825655833) (lf 1022413883174158368) (lf 3825655833) (lf 3825655833)) (node (lf 9076870068535266394278) (lf 1153030368606601272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 50031738707979) (lf 1035926878395613236) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825606689) (lf 1022439173821022268) (lf 3825606689) (lf 3825606689)) (lf 974931) (lf 918829990555516974)) (node (node (lf 1351717) (lf 927853681478058060) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 6789077437138304417806) (lf 114362968211596) (lf 114362968211596)) (lf 139105000128700) (lf 1144016568994218042))) (node (node (node (lf 1105927) (lf 113260301500470) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 846754801915494414) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967070927) (lf 7305739403486046912544) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 5435957261) (lf 837765196256067630) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124557991190806554) (lf 1022425978070679588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 892971) (lf 1153035866567475262) (lf 892971) (lf 892971)) (lf 3424627)) (node (node (lf 102815008776331) (lf 113257751363638) (lf 102815008776331) (lf 102815008776331)) (node (lf 1026932878448541828) (lf 124807858061382) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9224480056518695862450) (lf 98964972421172)) (node (node (lf 88859811120682653817520134) (lf 113257751429198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 8191183109130111352846) (lf 113813078204559) (lf 113813078204559)) (lf 17249067261) (lf 113258758340686))) (node (node (node (lf 598041) (lf 927853684028194892) (lf 598041) (lf 598041)) (node (lf 3959857203) (lf 846758100450377748) (lf 3959857203) (lf 3959857203)) (node (lf 2105553) (lf 1153024869706203172) (lf 2105553) (lf 2105553)) (lf 3408193)) (node (node (lf 1812111379) (lf 98961818304564) (lf 1812111379) (lf 1812111379)) (node (lf 1548469) (lf 1044959919260631078) (lf 1548469) (lf 1548469)) (lf 7315693645) (lf 3383707)) (node (node (lf 103364831690900) (lf 1144052852273938486) (lf 103364831690900) (lf 103364831690900)) (node (lf 5436416069) (lf 140754334498910) (lf 5436416069) (lf 5436416069)) (lf 8121147479) (lf 1144013270325116980)) (node (node (lf 3825606697) (lf 1144039658134208598) (lf 3825606697) (lf 3825606697)) (node (lf 14027448525) (lf 6789122476433113088020) (lf 14027448525) (lf 14027448525)) (lf 3326217) (lf 1135026961925505114))) (node (node (node (lf 13624254603) (lf 10604183638) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1022431474689376278) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076773038304280644) (lf 1153029268558086192) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457359)) (node (node (lf 1482901) (lf 8043699249423435006004) (lf 1482901) (lf 1482901)) (node (lf 140200551866543) (lf 1022425979412856888) (lf 140200551866543) (lf 140200551866543)) (lf 17114718415) (lf 10604290134)) (node (node (lf 105014031999119) (lf 8486484160886587736122) (lf 105014031999119) (lf 105014031999119)) (node (lf 8043708269824413548682) (lf 6789194529629104635916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007707) (lf 139646432886791)) (node (node (lf 1400995) (lf 9371981942711529554020) (lf 1400995) (lf 1400995)) (node (lf 2007237) (lf 1153012774138593302) (lf 2007237) (lf 2007237)) (lf 3293461) (lf 1144040758115811430))))) (node (node (node (node (node (lf 90119) (lf 139647037456504) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 9372081023002843512934) (lf 12550758563) (lf 12550758563)) (node (lf 12618104422856248672326) (lf 1153024868766679062) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079)) (node (node (lf 13624369291) (lf 119857371611226) (lf 13624369291) (lf 13624369291)) (node (lf 9002857884217955877012) (lf 1022408385213284378) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1099005867797004452) (lf 1153043562209460272) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342673)) (node (node (lf 86871553228934) (lf 8486430114392524308532) (lf 86871553228934) (lf 86871553228934)) (node (lf 139650796044446) (lf 140752723574840) (lf 139650796044446) (lf 139650796044446)) (lf 17248886961) (lf 125354929856612)) (node (node (lf 8191210140627843104918) (lf 1026922977675739194) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59929625501773) (lf 7305739392490930634764) (lf 59929625501773) (lf 59929625501773)) (lf 2056379) (lf 102263641784378))) (node (node (node (lf 1597587) (lf 837768497341087796) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 1022439170599796748) (lf 34637904994343) (lf 34637904994343)) (node (lf 1126020317460381850) (lf 1153035864151556122) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309861)) (node (node (lf 7600770206283894702214) (lf 9297969756748374245422) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416614568) (lf 1022425977802244128) (lf 12416614568) (lf 12416614568)) (node (lf 66527500755017) (lf 1153049060304551992) (lf 66527500755017) (lf 66527500755017)) (lf 3408231)) (node (node (lf 10671579283) (lf 9372080995515052818484) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1022431477373730878) (lf 4765294659) (lf 4765294659)) (lf 2023669) (lf 981880385338818606)) (node (node (lf 15369281699) (lf 1144026463994560588) (lf 15369281699) (lf 15369281699)) (node (lf 52232238784527) (lf 6493974567954688507918) (lf 52232238784527) (lf 52232238784527)) (lf 14093884496544365527102) (lf 1026932874287022156))) (node (node (node (lf 1171591) (lf 138549069316150) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651726) (lf 124804099964942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 17114587295) (lf 1153025968949411872) (lf 17114587295) (lf 17114587295)) (lf 3424567)) (node (node (lf 10805715087) (lf 9298086850338686091310) (lf 10805715087) (lf 10805715087)) (node (lf 9224218816401005428890) (lf 140752723410980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614443) (lf 1153030369411907652) (lf 614443) (lf 614443)) (lf 3424633)) (node (node (lf 10805797005) (lf 1035947767908483126) (lf 10805797005) (lf 10805797005)) (node (lf 98530627489893313900199942) (lf 140754334302278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389566565) (lf 927840488345157684)) (node (node (lf 1035920284480454790) (lf 1026933972792016974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 1153030365788028942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3260675) (lf 125353386082390))) (node (node (node (lf 1187973) (lf 1135019266887614540) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 1022439171136667668) (lf 12550824099) (lf 12550824099)) (node (lf 827491) (lf 846767995585265702) (lf 827491) (lf 827491)) (lf 3227973)) (node (node (lf 12013723795) (lf 1144013269854765108) (lf 12013723795) (lf 12013723795)) (node (lf 4228341815) (lf 1022420481317765168) (lf 4228341815) (lf 4228341815)) (lf 7449927727) (lf 3539327)) (node (node (lf 88521357615247) (lf 8486421110491804434490) (lf 88521357615247) (lf 88521357615247)) (node (lf 6107537483) (lf 1152999579327774732) (lf 6107537483) (lf 6107537483)) (lf 7986798679) (lf 112159246352438)) (node (node (lf 12416524455) (lf 139646433427542) (lf 12416524455) (lf 12416524455)) (node (lf 1712273) (lf 7305658332095684329492) (lf 1712273) (lf 1712273)) (lf 3326221) (lf 125353252028516)))) (node (node (node (node (lf 548875) (lf 1144052852877934716) (lf 548875) (lf 548875)) (node (lf 11879669901) (lf 1022399588180606988) (lf 11879669901) (lf 11879669901)) (node (lf 51133398278171) (lf 1153030366324899862) (lf 51133398278171) (lf 51133398278171)) (lf 3195163)) (node (node (lf 1207006482650996740) (lf 125354929750116) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 30239992635415) (lf 1022421579353014298) (lf 30239992635415) (lf 30239992635415)) (node (lf 57731273252903) (lf 1153024871048380472) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 1677910037) (lf 1135006070466068532) (lf 1677910037) (lf 1677910037)) (node (lf 4228358177) (lf 1022424880169648188) (lf 4228358177) (lf 4228358177)) (lf 130857454665904) (lf 139648581017726)) (node (node (lf 158331889188880) (lf 9371981919621785370682) (lf 158331889188880) (lf 158331889188880)) (node (lf 100344827939107644646129676) (lf 1153030365653811212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14020088513050675347548) (lf 1035930177802911802))) (node (node (node (lf 172037) (lf 981883685417205812) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 1022399588314824718) (lf 34637770711055) (lf 34637770711055)) (node (lf 191323345494106) (lf 8560027928508030550048) (lf 191323345494106) (lf 191323345494106)) (lf 3260711)) (node (node (lf 1187857) (lf 95665565122606) (lf 1187857) (lf 1187857)) (node (lf 12416614568) (lf 1044959918857977888) (lf 12416614568) (lf 12416614568)) (node (lf 15638257833) (lf 1153035866433257532) (lf 15638257833) (lf 15638257833)) (lf 3309929)) (node (node (lf 12550627475) (lf 1144016568389681206) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1022425980218163268) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 1035923580867362862)) (node (node (lf 15369412773) (lf 9371927886321861476428) (lf 15369412773) (lf 15369412773)) (node (lf 122609573945547) (lf 8560009904213916385294) (lf 122609573945547) (lf 122609573945547)) (lf 140204310257855) (lf 1135019265344110668))) (node (node (node (lf 139271) (lf 102265185288250) (lf 139271) (lf 139271)) (node (lf 11879702697) (lf 1022399588717477908) (lf 11879702697) (lf 11879702697)) (node (lf 1144036915530023070) (lf 1153035864554209312) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391803)) (node (node (lf 11879456909) (lf 8486529190285791756334) (lf 11879456909) (lf 11879456909)) (node (lf 8389107771) (lf 1022420480646676518) (lf 8389107771) (lf 8389107771)) (node (lf 1958059) (lf 140750776664134) (lf 1958059) (lf 1958059)) (lf 3375485)) (node (node (lf 12684845197) (lf 1035953265466703926) (lf 12684845197) (lf 12684845197)) (node (lf 1035941177349128326) (lf 140752723771472) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549813) (lf 1035926877187244037)) (node (node (lf 2751782949) (lf 1144027563506466894) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 1153043559927758862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3547567) (lf 138547525812310))) (node (node (node (lf 1138699) (lf 1026933975342153806) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 1022407285433204758) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876195) (lf 1153030367398641702) (lf 1876195) (lf 1876195)) (lf 3211591)) (node (node (lf 10182836929063844724740) (lf 8043618184630142189620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341879) (lf 140749300326448) (lf 8523341879) (lf 8523341879)) (lf 1958119) (lf 139647037456389)) (node (node (lf 122606352326807) (lf 8486430117691059191866) (lf 122606352326807) (lf 122606352326807)) (node (lf 14698520779) (lf 5903633720499123699724) (lf 14698520779) (lf 14698520779)) (lf 1693419988264583272) (lf 126450682740741)) (node (node (lf 15637749925) (lf 9298185953719744233562) (lf 15637749925) (lf 15637749925)) (node (lf 5839151123) (lf 1153025968144105492) (lf 5839151123) (lf 5839151123)) (lf 3260687) (lf 1144039658604183652)))) (node (node (node (node (lf 1335429) (lf 918829992099020846) (lf 1335429) (lf 1335429)) (node (lf 12685025421) (lf 1022408384273760268) (lf 12685025421) (lf 12685025421)) (node (lf 104576584825608357357961242) (lf 1153049058022850582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211553)) (node (node (lf 1679501) (lf 138549069316216) (lf 1679501) (lf 1679501)) (node (lf 1515577) (lf 1022439171539320858) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 8560145035292481929272) (lf 128108608413863) (lf 128108608413863)) (lf 3342685)) (node (node (lf 3825410069) (lf 9298140896832749518900) (lf 3825410069) (lf 3825410069)) (node (lf 4094107697) (lf 1022431477239513148) (lf 4094107697) (lf 4094107697)) (lf 958563) (lf 837765197128482862)) (node (node (lf 2886000675) (lf 8043708269816829296716) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 8191020979543525720078) (lf 936861435992506508) (lf 936861435992506508)) (lf 140754468946164) (lf 1135009369605242938))) (node (node (node (lf 1220741) (lf 1144013272002838580) (lf 1220741) (lf 1220741)) (node (lf 105015240155303) (lf 1022408384407977998) (lf 105015240155303) (lf 105015240155303)) (node (lf 69825364451407) (lf 6936804522011184791584) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 5435957263) (lf 837765193974366254) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550665770) (lf 846766896543399972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 893027) (lf 1153029269497610302) (lf 893027) (lf 893027)) (lf 3482023)) (node (node (lf 14698373275) (lf 1135019264605519926) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311491) (lf 1044959921273897028) (lf 125907840311491) (lf 125907840311491)) (lf 1859795) (lf 1135002772669693998)) (node (node (lf 56628540203047) (lf 1144026463994839116) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609573945487) (lf 1153018271159943182) (lf 122609573945487) (lf 122609573945487)) (lf 9445881521099197104318) (lf 1026933973798649934))) (node (node (node (lf 335889) (lf 102265185566778) (lf 335889) (lf 335889)) (node (lf 1450129) (lf 1022408384810631188) (lf 1450129) (lf 1450129)) (node (lf 17248805073) (lf 1153018272636338212) (lf 17248805073) (lf 17248805073)) (lf 3522875)) (node (node (lf 14027202705) (lf 9372080992216517935150) (lf 14027202705) (lf 14027202705)) (node (lf 12685107381) (lf 1022431475763118118) (lf 12685107381) (lf 12685107381)) (node (lf 1663147) (lf 1153049061915164752) (lf 1663147) (lf 1663147)) (lf 3473789)) (node (node (lf 12684796045) (lf 1144040757645852726) (lf 12684796045) (lf 12684796045)) (node (lf 4899528773) (lf 1044959923018727518) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 98965107179572)) (node (node (lf 3288670245) (lf 1144034160575987798) (lf 3288670245) (lf 3288670245)) (node (lf 1513254010252492816) (lf 6789077440436839301140) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227913) (lf 1035947770123173978))) (node (node (node (lf 2885902347) (lf 119857371365462) (lf 2885902347) (lf 2885902347)) (node (lf 93091568025198314593337364) (lf 1022420479572934678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876069) (lf 1153022671488221232) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1243022086067363844) (lf 9371783757939645825076) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 69823216705583) (lf 846777891659677752) (lf 69823216705583) (lf 69823216705583)) (lf 17114718439) (lf 102265185689658)) (node (node (lf 105014032031887) (lf 102262635151418) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893197963) (lf 7010483400919983849484) (lf 13893197963) (lf 13893197963)) (lf 1693419988130267192) (lf 138547525812278)) (node (node (lf 1400875) (lf 1135026961187274842) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 6125039690877872898070) (lf 14698569923) (lf 14698569923)) (lf 3195157) (lf 1135033558861054054)))) (node (node (node (node (lf 1597575) (lf 95668115800110) (lf 1597575) (lf 1597575)) (node (lf 103365905563788) (lf 1022421578413490188) (lf 103365905563788) (lf 103365905563788)) (node (lf 122610245066907) (lf 7010591495007622332442) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 9961593105863934074886) (lf 6862999539014284247086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8120639543) (lf 1022418281220735008) (lf 8120639543) (lf 8120639543)) (node (lf 8781695141208057757862) (lf 8191291218610912624696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391845)) (node (node (lf 1270046982567772170) (lf 9298194940028278063156) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1441185969646010416) (lf 1044938474623098940) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 974899) (lf 927837189676056622)) (node (node (lf 10773132748219717271556) (lf 1026932871938097228) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695823) (lf 8191029986742780477454) (lf 1695823) (lf 1695823)) (lf 2089087) (lf 927853682484691020))) (node (node (node (lf 122887) (lf 10603905078) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 1022420479036063758) (lf 131403519221903) (lf 131403519221903)) (node (lf 17114587355) (lf 828750298540867616) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 3288604689) (lf 9297996778346138517550) (lf 3288604689) (lf 3288604689)) (node (lf 105016045559963) (lf 1022431475628900388) (lf 105016045559963) (lf 105016045559963)) (node (lf 909411) (lf 999903577189875774) (lf 909411) (lf 909411)) (lf 3539315)) (node (node (lf 120407194820747) (lf 125351037157430) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630279) (lf 1022439174492110918) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 98965106638900)) (node (node (lf 88859811120685952419553286) (lf 1135020364117229646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122609439694991) (lf 1153022669206519822) (lf 122609439694991) (lf 122609439694991)) (lf 2105599) (lf 1135020364721520718))) (node (node (node (lf 598057) (lf 112160789938252) (lf 598057) (lf 598057)) (node (lf 3959873587) (lf 1022420479438716948) (lf 3959873587) (lf 3959873587)) (node (lf 1712289) (lf 1153025969217847332) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 1812127763) (lf 981883680853508148) (lf 1812127763) (lf 1812127763)) (node (lf 16980091061) (lf 140752723427366) (lf 16980091061) (lf 16980091061)) (lf 8389501005) (lf 3408255)) (node (node (lf 103364831690892) (lf 7600977394952135344186) (lf 103364831690892) (lf 103364831690892)) (node (lf 7047028805) (lf 140753059471464) (lf 7047028805) (lf 7047028805)) (lf 8121147447) (lf 1144013270459334708)) (node (node (lf 7046832169) (lf 126451891093590) (lf 7046832169) (lf 7046832169)) (node (lf 1712335) (lf 7305631310497920057364) (lf 1712335) (lf 1712335)) (lf 3178765) (lf 1144034161180262490))) (node (node (node (lf 10403045515) (lf 138549069316182) (lf 10403045515) (lf 10403045515)) (node (lf 6936804533563976614036) (lf 124804636835862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076773038304280612) (lf 1153030368069730352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)) (node (node (lf 1237015) (lf 8412634130898297126964) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 1022431476971077688) (lf 140200551866527) (lf 140200551866527)) (lf 17114718383) (lf 10604306518)) (node (node (lf 122606218043535) (lf 981886981401952314) (lf 122606218043535) (lf 122606218043535)) (node (lf 1679437) (lf 7010555458514021908492) (lf 1679437) (lf 1679437)) (lf 1007675) (lf 139647037456438)) (node (node (lf 1532075) (lf 1144039658134372452) (lf 1532075) (lf 1532075)) (node (lf 1613973) (lf 1153018271696814102) (lf 1613973) (lf 1613973)) (lf 3326229) (lf 1144040758250029158))))) (node (node (node (node (node (lf 548871) (lf 1144052852273938437) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 1144052852273938552) (lf 12550758539) (lf 12550758539)) (node (lf 1794139) (lf 855766398747000854) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 7453250302387237781643) (lf 1135026963469008986) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 1022418280818081818) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1044961022799544484) (lf 1153049059767681072) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408215)) (node (node (lf 10134634630) (lf 927840487338524724) (lf 10134634630) (lf 10134634630)) (node (lf 1144019321196232862) (lf 855787289937690684) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15638077617) (lf 126454441230341)) (node (node (lf 8191210140627843104910) (lf 9371972912422530613306) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 51132727140365) (lf 1153022669072302092) (lf 51132727140365) (lf 51132727140365)) (lf 2072701) (lf 981886982408585274))) (node (node (node (lf 1597603) (lf 918833290633904180) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 1044959917515800588) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956382669815962) (lf 1153043560733065242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162407)) (node (node (lf 7600842263877932630150) (lf 9371756733043346669614) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515700) (lf 1022431475360464928) (lf 1515700) (lf 1515700)) (node (lf 108807751456828358694338600) (lf 1153025970828460092) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424615)) (node (node (lf 10671579275) (lf 918836583665713206) (lf 10671579275) (lf 10671579275)) (node (lf 13356277955) (lf 124807321190462) (lf 13356277955) (lf 13356277955)) (lf 2007267) (lf 1026916381478387758)) (node (node (lf 125906229436579) (lf 8412697194487219961932) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232104501263) (lf 6789122473134578204686) (lf 52232104501263) (lf 52232104501263)) (lf 115457101795695841518534718) (lf 1035940071326973957))) (node (node (node (lf 1237127) (lf 139648580960310) (lf 1237127) (lf 1237127)) (node (lf 8781505959233624260750) (lf 1044959917650018318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 140202699612367) (lf 8191246169420499304480) (lf 140202699612367) (lf 140202699612367)) (lf 3473719)) (node (node (lf 11879456911) (lf 95665565384750) (lf 11879456911) (lf 11879456911)) (node (lf 9224227823600260169882) (lf 1022413883576811558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 109412288176133264657432618) (lf 1153035866970128452) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 12684894363) (lf 119854821228598) (lf 12684894363) (lf 12684894363)) (node (lf 98531217785703672605851654) (lf 124808529150032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566517) (lf 981883683873701940)) (node (node (lf 1035923583082487942) (lf 9371972923417646891086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781587041621250719886) (lf 8191291195521168441358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3326211) (lf 126452897726550))) (node (node (node (lf 1384581) (lf 1144026466142371916) (lf 1384581) (lf 1384581)) (node (lf 12550824083) (lf 1044959918052671508) (lf 12550824083) (lf 12550824083)) (node (lf 843875) (lf 1153024869840420902) (lf 843875) (lf 843875)) (lf 3293509)) (node (node (lf 14161207443) (lf 7527109350565335220276) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 1022431476434206768) (lf 4228341807) (lf 4228341807)) (lf 8523735119) (lf 9060139013)) (node (node (lf 105014166282395) (lf 918836586618650682) (lf 105014166282395) (lf 105014166282395)) (node (lf 6107553867) (lf 5903624713299868942348) (lf 6107553867) (lf 6107553867)) (lf 7986798647) (lf 113258757996598)) (node (node (lf 15637749927) (lf 1144052852273938518) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 8560036929110215540756) (lf 1728595) (lf 1728595)) (lf 3162383) (lf 125353386246244)))) (node (node (node (node (lf 286739) (lf 810743601041932334) (lf 286739) (lf 286739)) (node (lf 12684976269) (lf 1022401787203895308) (lf 12684976269) (lf 12684976269)) (node (lf 51133398212635) (lf 8191291199919214952470) (lf 51133398212635) (lf 51133398212635)) (lf 3244315)) (node (node (lf 1155211) (lf 1135032461027147876) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 1022424877887946778) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563847118798918) (lf 7674701319752812838968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 2214797335) (lf 8412697181293080428596) (lf 2214797335) (lf 2214797335)) (node (lf 4228325425) (lf 891816086956720188) (lf 4228325425) (lf 4228325425)) (lf 140753461969072) (lf 139648581034110)) (node (node (lf 1319071) (lf 1135009369001230394) (lf 1319071) (lf 1319071)) (node (lf 112713566560397) (lf 5903624714399380570126) (lf 112713566560397) (lf 112713566560397)) (lf 14020088513050675347516) (lf 1035930177937129530))) (node (node (node (lf 303109) (lf 1026919681690992692) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 1022401787338113038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1826911) (lf 6789149504627947126816) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1140973581) (lf 1144009971319881774) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 140752723378208) (lf 1531963) (lf 1531963)) (node (lf 15638241449) (lf 140750105575484) (lf 15638241449) (lf 15638241449)) (lf 3391851)) (node (node (lf 14698111123) (lf 112155958018102) (lf 14698111123) (lf 14698111123)) (node (lf 11953832472922519257092) (lf 1022431477776384068) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2023635) (lf 95666438078510)) (node (node (lf 8412526037914533249156) (lf 8486529206778466173004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912858300559) (lf 1153009475066789902) (lf 114912858300559) (lf 114912858300559)) (lf 9445881521099734106334) (lf 1144026464598868044))) (node (node (node (lf 204807) (lf 981886983952089146) (lf 204807) (lf 204807)) (node (lf 11879702673) (lf 1022401787740766228) (lf 11879702673) (lf 11879702673)) (node (lf 1827025) (lf 140748226527264) (lf 1827025) (lf 1827025)) (lf 3440955)) (node (node (lf 14026940557) (lf 9371972905825460846638) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 1022421580158320678) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859787) (lf 1153043563685855302) (lf 1859787) (lf 1859787)) (lf 3391869)) (node (node (lf 10805747853) (lf 125352379449398) (lf 10805747853) (lf 10805747853)) (node (lf 126457193447558) (lf 124809468690524) (lf 126457193447558) (lf 126457193447558)) (lf 2007269) (lf 1035926879268028468)) (node (node (lf 3288670247) (lf 9372081009808703979598) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 1153049057485979662) (lf 1712209) (lf 1712209)) (lf 3383707) (lf 139647037456470))) (node (node (node (lf 1006739467) (lf 113260301844558) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1022408384944848918) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892579) (lf 8191291208715307974694) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 1243006692703223812) (lf 8412553066105004310580) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8523341871) (lf 140752723509296) (lf 8523341871) (lf 8523341871)) (lf 2089199) (lf 95668115922990)) (node (node (lf 122608365609119) (lf 9298086856935755857978) (lf 122608365609119) (lf 122608365609119)) (node (lf 13758980235) (lf 6789077436038792790028) (lf 13758980235) (lf 13758980235)) (lf 13872496543863466164280) (lf 126452897726518)) (node (node (lf 12416589993) (lf 9371972930014716657754) (lf 12416589993) (lf 12416589993)) (node (lf 1794259) (lf 8191246162823429537812) (lf 1794259) (lf 1794259)) (lf 3293455) (lf 1144039658738401380)))) (node (node (node (node (lf 1138823) (lf 927837191353778222) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 1022413881831981068) (lf 12684927117) (lf 12684927117)) (node (lf 104576584825608357357895706) (lf 8191075029336124031002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244321)) (node (node (lf 1171471) (lf 139648580960376) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1044959918455324698) (lf 3825655861) (lf 3825655861)) (node (lf 135805189808295) (lf 1153025970560024632) (lf 135805189808295) (lf 135805189808295)) (lf 3162463)) (node (node (lf 3825475609) (lf 9371927873127721943092) (lf 3825475609) (lf 3825475609)) (node (lf 4094107681) (lf 103360737542204) (lf 4094107681) (lf 4094107681)) (lf 958547) (lf 837765197262700590)) (node (node (lf 11208532131) (lf 8412643151291691417676) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260748) (lf 1153002877996924942) (lf 114362968260748) (lf 114362968260748)) (lf 1153060609606975676) (lf 1135009369739460666))) (node (node (node (lf 1351813) (lf 102265185058870) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 1022413881966198798) (lf 97318524477583) (lf 97318524477583)) (node (lf 69825364418639) (lf 7010591498306157215776) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 2214731789) (lf 8043618181331607306286) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 1022420480512458788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007725) (lf 891817185998585918) (lf 1007725) (lf 1007725)) (lf 3359091)) (node (node (lf 102815008776339) (lf 1144026463994478646) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369543875) (lf 140752723673156) (lf 15369543875) (lf 15369543875)) (lf 1859763) (lf 1144009971790233646)) (node (node (lf 88858040197222780681601030) (lf 9372081008709192351820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967695) (lf 6936804512115580141582) (lf 131405666967695) (lf 131405666967695)) (lf 9408965512754617893054) (lf 1035941170838618117))) (node (node (node (lf 598033) (lf 1135009371282964538) (lf 598033) (lf 598033)) (node (lf 1466419) (lf 1022413882368851988) (lf 1466419) (lf 1466419)) (node (lf 14966988961) (lf 1153022670682914852) (lf 14966988961) (lf 14966988961)) (lf 3350935)) (node (node (lf 1204243) (lf 918833285130797108) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 124805710577702) (lf 1548475) (lf 1548475)) (node (lf 1126030763894587562) (lf 140752387293276) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3539325)) (node (node (lf 846764701211852940) (lf 138546787582006) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5436416071) (lf 140752387334238) (lf 5436416071) (lf 5436416071)) (lf 8523817079) (lf 1135006071070359604)) (node (node (lf 3825541157) (lf 125352379449430) (lf 3825541157) (lf 3825541157)) (node (lf 1513254010118275088) (lf 1153003977911222292) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3260681) (lf 119855828107354))) (node (node (node (lf 9597722763) (lf 125354929586262) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 1022424877619511318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 57731139018789) (lf 1153024870511509552) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 12147925139) (lf 7600977391653600460852) (lf 12147925139) (lf 12147925139)) (node (lf 69823216672815) (lf 1022420481854636088) (lf 69823216672815) (lf 69823216672815)) (lf 16040911055) (lf 112160790339660)) (node (node (lf 122606218076303) (lf 1135009369000951866) (lf 122606218076303) (lf 122606218076303)) (node (lf 14698504387) (lf 7305631306099873546252) (lf 14698504387) (lf 14698504387)) (lf 1024123) (lf 139646432886789)) (node (node (lf 3959808043) (lf 1144034160576233562) (lf 3959808043) (lf 3959808043)) (node (lf 14698569875) (lf 6493974572352735019030) (lf 14698569875) (lf 14698569875)) (lf 3227925) (lf 1135033558995271782)))) (node (node (node (node (lf 1204363) (lf 1135002774213197870) (lf 1204363) (lf 1204363)) (node (lf 103365502861452) (lf 1022424876948422668) (lf 103365502861452) (lf 103365502861452)) (node (lf 1126021967331868874) (lf 1153024869035114522) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195173)) (node (node (lf 96217938911371) (lf 7600869301964008489006) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639541) (lf 846764697520144416) (lf 8120639541) (lf 8120639541)) (node (lf 9076870067985174806694) (lf 1153035866164822072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 1270064574753816586) (lf 9371981916323250487348) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1441185969646010400) (lf 1044959920737026108) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 811059) (lf 927837189810274350)) (node (node (lf 10773348921001831055364) (lf 1035940071327055948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139599) (lf 1153003977508569102) (lf 44535523139599) (lf 44535523139599)) (lf 14093884496544902529118) (lf 112159246434380))) (node (node (node (lf 188423) (lf 119857371365430) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 1022424877082640398) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070879) (lf 8191183119025716002848) (lf 14967070879) (lf 14967070879)) (lf 3522869)) (node (node (lf 5436088337) (lf 9371783754641110941742) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029098) (lf 124805576359972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909387) (lf 140750239793214) (lf 909387) (lf 909387)) (lf 3252619)) (node (node (lf 120409073901723) (lf 8053768246) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 1044959921408114758) (lf 47834058006599) (lf 47834058006599)) (lf 8389599349) (lf 837768495663366196)) (node (node (lf 127005338427555) (lf 8486484171881704013902) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609439662223) (lf 1153024868229808142) (lf 122609439662223) (lf 122609439662223)) (lf 2105597) (lf 1135020364855738446))) (node (node (node (lf 79791760605869320014184452) (lf 981896879556739148) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 1022424877485293588) (lf 12550840499) (lf 12550840499)) (node (lf 2105505) (lf 1153030367264423972) (lf 2105505) (lf 2105505)) (lf 3547567)) (node (node (lf 10134659219) (lf 1026919677798301748) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 140754334040102) (lf 16980091061) (lf 16980091061)) (lf 1957999) (lf 3441023)) (node (node (lf 103364428988556) (lf 918836584336949306) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047094345) (lf 140754334580840) (lf 7047094345) (lf 7047094345)) (lf 8523800679) (lf 102263507337270)) (node (node (lf 7046897705) (lf 1135033558256894038) (lf 7046897705) (lf 7046897705)) (node (lf 14027448465) (lf 8191075026037589147668) (lf 14027448465) (lf 14027448465)) (lf 3195149) (lf 1035953265466703877))) (node (node (node (lf 11476787339) (lf 139648580960342) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 1022439171270885398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 107598678076771388835266596) (lf 1153035865627951152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 10256632912558071889926) (lf 918833288083767348) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200551768223) (lf 124806918537272) (lf 140200551768223) (lf 140200551768223)) (lf 16040714415) (lf 119857371365381)) (node (node (lf 122608365592719) (lf 9298140900131284402234) (lf 122608365592719) (lf 122608365592719)) (node (lf 51132727140427) (lf 1153018271025725452) (lf 51132727140427) (lf 51132727140427)) (lf 2072827) (lf 918836587491065914)) (node (node (lf 1400971) (lf 9372081021903331885156) (lf 1400971) (lf 1400971)) (node (lf 2007189) (lf 6936804516513626652694) (lf 2007189) (lf 2007189)) (lf 3162391) (lf 138547391594616))))))
set_option maxRecDepth 524288 in
private def p21006 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f41798d428b431b6432585790b42147415a4cdb9a2a1b322e4c2490481124e2be82e51a8504fe09f89230b761662185c467092504fe185868f0b921b742bc813f1aa23602613c55f09c2167a5abc0c70149246e1a1848e86170b5c48d81190616228c1018579027e16143aa8753025a04d409889131ace2d5c20d83e912152d5e1b083671aa6135a48dc30b1146080c2c28d6b05851ac62c28cde8c6707bc156459b87b60f1a185c30b10610dbe1b48392840f161410382c519ba0994133836e861704fc17784e90af223842b185a70dba1724347859b061604fc221843f120e244c485836707d2104a2cdc13f05de13a42bc88e10ac6169c36e85c90d1e0c2c2c28443087e241c489890b06ce0fa420d811905ae07f416182c502de14ac0ae809511fe10a42cd89208c17184c2c4c6c90c15152e69a805e840f161426a8205040e336a185c6b1099a35dc18589230c6620c2185c13f0d62137c6b28d05122604fc1858cd71aee309c2068b570d6213342a589210af6161436e85c90d720b5c65882c50b12095c6a485228d63355c6b5813f06161ac448d89229aaf1ac449188a31aae0c2c09f82ef1981355e35889230a96248468289130af60c2c09f82e31aae23846878d5b11fe063c6c4c3e108c5355e18486b1861616146ab85b48a970b642a544c78d62131a6c3c4ef0b5d152e185854a9a0b04d46824d858aee15842d1430b8616244c09a830b1a0a244a367c5c90d9d34162c28d04861716f4491830b023215ec09f858503fa0b5c16282c30a56099413382e311c2343c2cd87550ea624846ad88ff012a0dac6b4c3e1072d356e2bd836509ba356a640c20309ad0c2e16b830a8d1b0ce41c9430b8b0a0c2c670892086171a342de830b031610a447f83e1012a058460bc3fd07351a3609f88310252063c60b45cf83fa0b5c2d2c0950439105636d868c861704fc2df892118d215ec49184150d1a173c36685a5096613a42c8858d1146144c2d182510616320220ac57b082e105425f8d688b4b04fc6a885a49b0715e42d2459985b2152e2c2854b0b31360668788e09aff139c2d24d7d89de16d26a0c4f11a51343e2b185a298d315dc36c86dd0b9e1724366868f082e105425c85170b19042e071810a923723841768cc08c6704fc2c282fd058e14c468788e10c6613f427a88a3123606d41758c689a7b0fc41f980289a1f161417e85b6827f07f409f8d41124610bc2c2883105fa16dc2988d3c827f242c6a08923085e161426584fb120e10c44898831027e0bf468782c69af713a42bc856305ee16826bcc4f109ad0dd61ba8371005135de09488309aeb35646b9c5790abe13842d04d419a82241c09e89130866242a6b8c3691a5135be0f381e109091a4623784730385172e2e586909a03137421484350af235bc2c686cd0b9e1a3436c8d009adf10d41b384e70af2144c28b859f1a22104a6b6c6d10d1d0dbe1bc836e9ad70be4418436f86ee00a21b5c36f06d600a2688cd110d1d1a9e35386de9ad3146c2cf4d6788e211cc0144d659a92167a6b1c561086e167a6b0c6d50cf31ad433c4d5f826e04ec0144d5d88760f226adc6dd0b921a3c36c85cf0d9a10a42c68517082535562bc85a09a8f161469e463389de248c6a88d4703c2355449081e3099a18cc26e88ff012a086a6accd390db118ce2648d4703ce07846aa89211ab213bc4918d490aee078c26f84cd0b421b642e786cd0c66163a6acc53d0a8a121448c4d5785fa20c2319c2c9043117362e686329aab13346a382e10771354e27f89069aa30bb44704d4f862a0a42353c6c70d4d35360fb822e9a8f351c27988a28d5f1abc26344938686124a6a5c6a90d6a1a2a6a4c56311c1351e111875509da071a69bc5a71a6e08ba6a2c095043d350e12e82b49a8310dc485459f8af2167a69fc54b0b2934f609482c69a771a3469cc6db0d9918c635a86309a6f18c435a86e09a6b1acc2eb4d33864e0d32143c03703c2065c0d7427d84fa14ac1434d318bea048e36586148243048c00481209a5f097c15f4d2d806a01aa691c4951a4534ae2a982808773078c0f0821887630ee41a8834f07620c9c1c943b987720d4a694c58503fa135a690c1f91a41348e0248d229a4f01240f2806a9a4b0db426b4d23838a009c1a74d2189f2090a68fc04b00d5187e365861e9a37078468d4d1d801600040ce4d1b8092065c0e24d198092078c0e3466b8d9219aa68bc6cd0b9e192c35b82b50986148a67fc4b50976148c15a86bb0d8e193a09ec3ef0b0610ec67f4139827204f40144d158db6192a689c57904ba158c15d8cfb0b4134462e486dc9a1f14e42134d0d852e0c7a685c25f050934262bf859a9a0f15fc170859a890711b42414d0587de1082681c0fb02b534062bc84e706ce167c28d84128cbb173432e4cff86e6107a67ec1ad08da0ce42444cf78af233f2326c57919ee173c3668cf30c9a172436e8cfd8b46169428984b30b1d33ce15b851919e533ee36e8cf98da2193267bc5790c961b6415b851d0b4533d612d82b499e70ae425d858e99e315e4346868f0b9e172436686dd0b1a12cc2cf4cef83fa0b0a676c4c70dba1abe36886ae99d714fc26e858e99d3150c14f857099cf1964672c6db0db1338e07d828099c3152c2cd4cdf826a337621285390589336e21283f507ee00a21a9c32b06a5) (ReplayFast.packedGroup 6 0xb126f7c2d5058937b610182be97e32fc46424deb835a09fa2c9cd3b0b2512460ef81d1092137a62e185e89bcf153c2414ddf87b20da43464db380fa02926d4c3d906d20f0a6d3c4dd0b19368629f8d9f89ba10a46bf8d3b0b1935fe1f48d4b88520d942094d3789f611042d74d1386ce104a687c54f0672120a67fc4fb0b5d33d6344840499e7031c05443c589960f1248dc327069d1b6e0158d9e8da315dc6d346cb8af234da364c0451bcd1b1e2338d4a896f12dc67f46c58aee33ca35fc56512350ec602583b08d7b07bc15546b785e6344a248c46709211ad62c28db28d6715f467a45df807e177a356c4671b511a8e0248da08d3f15e468742b98afa0ae223dc46508f5123e233848e833f00bc0cf41a1805e06820cec02f03390cc60188330865f00c4197433380620cca044c02b0111022e015808a811b00ac0464103807e040a080c03f020103fe01f80fe81e300b40784099807a026204dc03d0135027601e809c837301040dc41bb808206ea0dbc041036d03d601680f4837b01040de40f3805a03ca077c02d01dd0d1e02183468693010c1a4434580860d122d1c5790b451a76368869c8bb31b6c2ec46838db61a8a320c6db0c81171635985c48c5b1acc31646238d66188a2f1c6b30bc518de35986368bdb1acc2f646718d661a0a337c6b30ce1199635f86648c571afc31546038d7e180a2fbc6bf0bed197e35f866e8c93197c324463f8cbe18fa263c6b5098d1a6e36386c48c7b1b1c31e46958d8e1a7a32bc6570d2919a632b86688d0b195c34246758cae19d234bc69b0d5918be34d862e8c4b1a6c31245c38d96170a331c6cb0cc51836365860c8b831b242e046278d921a5a2edc6c90c4d148e35e85228bb31adc291405f8bb6017a2e9c5d900bd17462e9805e8b8f174402f40118b8e00422e2c5c50021170e2e180108d1f1b74368868f083533ae2bc8d7e856b15f415a42bb8afa0aea15bc57d056d16362bb858c8b2715dc2c945918aee16422d3c57719d515ee2bc85a6882f15ec20b441b8af6106a209c57b082510662bd841888fb119423e447f88ca11fa6c3c0451bbd16c62c085b096af01145ab4ca588de3292677c58519dd35462c28d509aaf07e46ab4d7d8b0235f26b7c5811b0d358e2368d6e9a67012c699410b808e042a697c4e71ac5348e2c28d2e99bf079c69141c1809207020e1c0490385071602481c4839301240e4434f80960d3a1a6c04b06990d2e025834a86a3012c1a8435380960d4a2d9c5810b6516d62c085b48b5f16042d745b78b0216da0e3c049038d108e2c184228843160c21042c78b0a0b1a213c583084d107e2c1841e884b160c21245978b06337a0ccc4730331029e02280a681570114055449f88de127a083c047020d042602381088153011405440a3808a028a052c045014904160238104890b11b4242449d88de127224dc46f093512662378498835f00dc0d7433b80720cea15fc585057d0b062c282c08587161416142c58b0a0b12243c46d090d122623684888aff15fc2cb45958afe16526f0c0451bc1376e2bb8dda97df00dc5f7469180921a422e0c5c10021379e051807f0102135a076c05f01da17d42e9408789a2133c0438d669bcb310c646831b18ed378e012801f06f5124627084909bc303241d78ddf810202926eec0450092090a6edc57b0afa25fa628c871086e21f25f8cca3063631425f7c063003606ba5cacbf1172a0e8c5f74dd989e20f6c2874dd788ce13942b381b5092116862bb85a09bab151426c858f8aee163a6e9c033007237461f0839a9b9f00d401b8a5d156e09bc57b4dcd89e20f741e54dcb83ee124a67ac1f719e9082e10584d69b9313c41ee850e9a7313b428545a18b1e34e42d0467b8d6a19ea6e3c2ef05d21c526e2c4330b3d370e36b865d063935d62bb8d750b1d370636c8dba9b5b00cc01b8dac9b7f097c16a82849b7b00cc01b825103f2086a6ddc259052e0a426dcc4cd0a1d36de31886509b6b073456d4db3846608e41634d9f80be367c0464db185ae1e526d6c1fd1b5916c627785b0994b13b424d4c57994a315c23b8c989b5f345432c4dad85ae087a350c6b50d41179e01e86c90bce026a6d5c5810b0a08e41834da989c2123a2eac6bf0baa017a30dc685031a195c30d4da78a8a136423282830502066c164847d0b1e369634f86c70da5368e2f386c90c2606326d0c235038517fe36485fe851b0a3435cc6d10d72148a2ebc5d700bd274e0c689d30c0517d636585f49b3f2d7c2e94d9d88060e9c3d845df81b20402091c1230bbd366e1f2806a8c8b1b1c32246bb8d8e1aec291463b8da218ea6ccc03d00e6063404c8d978c26359636485e693a71afc30b49c3938635944e949c3886610dc4e14d9585d20bb44954d4b8aca10146a5848e96bf1b2c2ef4b4581a201aa56fcb5f15be12345a24d9381a601aa6c8c0910439363e16882cd11dd26e621984351371175e2eb80ef0d6617e26c6c05f07ae175435f86809b1709540354d8182260632310c6bf0c411fbe3f687ef00d535ae064806a99cf339c18e4d65886a26f26abc2511aa713cc1224ce18afe33826a8c12919df0b5c6774d4984ce09941b54d438b0215ac27a85b09a7f15f41798d0e9a6b15fc69f46898d8e1a2266fc3ef083d337606a806a8cab197c32a46d98c8e1aa635a86a88c97)) (q (ReplayFast.packedGroup 6 0x3cd61c0832e9e670c9420183449e63037c0bd81049e5f39ec17c8ef49e5b07b468f4f2196be198c7904f2b81be041a794c3ef08411c3e387870d00d53c9e27d85b49e4b100c7434f2383e60ab2790c389065e00340454e9580863a52009c013003201aa78fc35707420f4278ec38901153c6e02183251bf93c660f984b09e2f044c7444f15874a026a789c3a30135175e01685d69e230c9424683469e1f00cc065806a8d670ebc1db84d687f70b2c17386b2878314fc2c743bb8ac60bb414b8ce71aa90b7616e83fa847b0eec1e084d6846708cc11e84d682e705cc0854f0d81b609bc0784f0b821e03744e980fe877b0ef46c34f09839a064c0d04f0783e607ac2424e87821a3a1a03fc07f0466029a782c18d1a6203ba1dfc3bf1c052b967828ae506362bda782c31706322b8277dc07d1acd2ace77d8ab315ee09c452c4f038162290a683c5271a0d241624689049e0309b408a80f09df3043406c80fe9b6b0c5c52c4b359df22cd41ad8b4a83b307646da8ac29dff17e40774efd806e00cc10f44f788da11cc27b4efb9df629741358a529df709b41378ab683b307640e98ab09df30d7c1ae8b2e9cb339646b94ef7816e02fc51143ff84f60ffa77ac077014d2b1e5638aeb039e2b6a563c1dd03a62b1a779c60502013bc62058a7c9ddf02dc03880890247048c0c643ff88da11cc1ff4eed9a2a18e2543ca87150609bc5274eeb821e0402774c46d08e607b40d74ee7876a39ea714c2550a1d37062378471069d2bbe2b382eb1bae06d46e04a4b84a607cc2854079806a01e23a5cac314ce09bc58145c796060c6c57544978bb6171a1ffc1eb035d0fe65578b0506362bba154c2510a1501e607080791acd04be099812f00510a1e2a88e2881cb00fc5cf8a49149601045d98043178a3b9c24b80e700862f140208bb31dce12545e7849701ca292c524852b0a9e0aa41438bbd17620fe41ff8bc30e962e5a773c043178a0d3c012810681cb154c0208bb300862f145258a4901c91d2e13784770e950396083802501ca125c1a742bf976a0c6c5de420584ca081415f4e01893e380424c4ee5891207b42414335866a12226fdc0c51bf53b8e1b684229dc3046476fc3e908353896176869f053a389436f4eb59d6a1b026bfc5ed0c211b8e20d85cb0dc634ba2c9cd7f0852164a76ece050b3d3b6e1f085088d7f119c35f4ed99a7610626e2c5611b893b5e367858e9d0307ec0ff8e809dab19543728d548d070bb46aa448f8d06123a769cd5509820ad2768c4a909da1422767ce591aa93b362208cf09d9710f42d74ec9868634bc21b86e10cf60ea26d7cdaf06393b1e2508d0e9d8b065c0e04ec383e60aaa1b7c3d906dd3b061b6837706753afe298827e9d7b06b410c469d8d3a1b0a75dcce51aa93ae6110821d034607fc0144eb781f609f275acce50b3d3ace2a382cf0b1d3ac6137819c81cf041c072c0e701ca14ea757c0d901e10e5626583948c3702fc30d83d09d5b099410282c49d5712340dc4ea9817e185c0c642a983ca0aa2753c02b0176171a752c4d5072d18262a88488879719d430443c5878a0f2a751c4f50b6d3a8617782e705d624b2007c0ff001e06da74fc3ef0256108274ec4fd05fe16d274dc4cb072d3a6633485fc9d2f196418f415382a6086a2f3c0730bcd3a561ac85d48a9b135410c43fb8a9a34221fcc3f907f614ea749c3b3014d3a4606c80ee9d0f03647434e8f8676007473946358bee18d2746c6210bc20222745ce4901dd3a2606d80ee8d3317b434c4e878bbe18042fa80ee8c3b176c30e45fb8c4a17ea742c28b032606ea73fc06f1cfd3a0e5af85e89d03098c0144e7f813639fc2f4460f81ba047c08086030c1d39fe5af808a9cfb047c2c485dc9cf701dc06180a49cf3355473bccfb056939d60fe8df105ae097c132821d043e13de0f481ae86eb0dd427b427384b20a5c1394e73807201aa738c369097d39be34d856e9cdb12cc6aa4e6b8bb21b02734cda508f5399e28e82b49ccb037407f4e6380e6026a730c4e903ee168272fc55f1ae61a9c3564e5d81d200a272dc55f1ae637cc72cc69b0dbd395e0c9819c9cab12d435d4e5383fa0b0a728c2490485393e06280a89c9b03c42fa860089ef13dc26b4e4b83b2152a724c5e30bf1391e12d82cb056d39162ab85a29c8713742c84e41852e09641494e3f83fa0b5c15f4e3d899a0b1a6acc5571ab11b2e27486ca9c77131415d4e39859e1aca71bc4e91b0538d60fc821c9c6702dc0464e31835a0a12717c0fb1a5534361688d0c9c5b0a742b84e2b86ea135a6f5c5511bd535662c68d590b45164e26e85929c5306b42424e27836a375c36cc6d9052131a663485a299fb153c67e4e258d3615c2711cd3b1afd388612e82b69c3f18fc2914e1d897a167a70dc25f050137c616b8df09c3306b42444207826a081a70bc69b0c9d38560fe82be9c27097c29d4e1180fe02aa691c1fd1a45383e1b6859699e315ac27a85ae897f02541cb441399e2104c25c84bf0b1a35642cf4e0d8cbe1a02705c4b30b3d38266728413097e167a703c36d0672113c1c94e059ab2163a701c327069531362c78cdb056d31266268c4907462eba700c1e7038137fe6b684129bfb0cbc334805e8d071a0c3604dfb80fa028a6fcc0df020937de36786c29beb07ac1554df38a82128c2b74df183fa) (q (ReplayFast.packedGroup 6 0x4046701849c8d6f13a435b500f83fa08727d6cf811c0914a6294859499ff111c1b98fad19fd344e276900e896b404425a84bd1a26163280ec1b105213ef627a856b1f79406e02380450301406617b8eba8a5314a420f4cfb85e6097420f8425085e046467d85a2a02f07ac7ba8a4aa02b06d43278645052118e62ec8638a02707e475e46398c7209d267dccfb0575071e0f381c6a02315dc35c86bb0dba1b4c7364eed9dda09da73cc2f509d207dc73c500f8952142a67accf50dbd39b6736858c9f13096c7c08f891d651936174864c8b7316e42ca500d85de3aea805cf811f15400e2be8cf920053aee2748d549a273aec3664d119a22344a804c64f0dbe3b4a803c07d014d32062798c809f0f13cc7c350059daa060a67fc44719fd400e28f86b8a00312a42864fff85b63fea7fec3db1f753fee12881f90b49068e16d825f03fa3dac6a281a31a913f3e6fb8e2c9c2f3f3c70b8e2c9bdb0bec6f64e6b8afa09742ae8e6b1c593a8e2258ea29ff31a6c71641578316055a7fbc2fd1aa13fd627e82ff0b6d38b62ae8e2c9fe70db41cb4ff18b8a17e27f7c63f0dad3fb625482869fd737c471f81290611154614385050aa13fa614e8f83063a1284124850c9fcf0b342bb82e504ba15a425b8d170b1d14ee267853a9bd70b6c6f5451f8986147c15a4fe588ee0cc26f7c25f1bdd0be61af85d485870be41614fe3833609ca7f0c363098d3f7e14b82749fbb0124025849e9fb7135410d462d836e18b43024fd985ae081a0e1c19703853f5e1438850824701c405b81229a6334c40c64fd58d0219941984fd386e610ec2114fd185b6025475285a49f9f0b947104fcd9eea14327e5c12b087e10822a8c2db0aa206b47188deb1e0e08840488d2c898b106426282b89f93156c2b74ee3887e04ac7714fa3860a3e8a2e4c1b10b920c727e1c0951f853e5e1308f96893713d42b5849a9f5f13ec7d74fc78baa3aa27e2c08f02b93f0e2668e9b043e3bf40d48f909f2f07ec7cb4fc189aa087a7d7c3691f5d3efe01b803304413ef60d8849a9f770da41cb4fb9804a0502718c5511c613ede1b1838c9f6b052410f432986520dea7d9c09502c1348e1698d229f6301a41554fa19f42248414b89569f430a747d04faf87b20f2229cc421084614e426a82c49f5b14bc2134fab912621140da881e9f53132c1c94fa59f4a248c14b89589f4f256c17588d4891f123c2b74fa5853e0a7447249f3808e01140c449cd93ee273421889e4939327cc4f0843113913e8e1208b57048d0dae1cd839700720daa7d0c29f11c537fe10182f9058d191e6e283e9086637fc36e4631852208bc31886469d7f149475f4f9f812a063c0ae4c4d8ac6339468a8d550982124a28ecdd50d9a3454672854509b2313415c851d098235527cec4d90a8a11f214dc6e50cba1b7c322829b063e043c1494f9b8aae14fc32d86590d9e3394736858e9f330f8404a8d45072e068c1b5412f87ea04bc1fbc42108460fdc1bc802887eb0fd41bb841e9f0715747c14f97834606627cac1291f27097c6f84f9187c601aa6aec4f11ab93e3e0fe82189f1b0b340fb8dd519b6124a36cc1b50db2128c6eb4f8b859a163c3668d1505d2158c24984c11c093e2670283358d9a130419a4f8783f2135a738c3d91ce135061b98d409c0b38146aa4e399d66336c71c4f85853215742b7437588de0dd2676c57919d93c6e1aa8f1a9c4b155c7124f0582263c12325c5630c9536be1658dae83ff0b6c0ff49d381ba274a34cc0730d313d662ab8f589e4302dc7904f7d821e0632764c4e71d913dde08a8f769b27011c6c94f0d822a3c32789c0b51e253c5605a8f149e230d747884eef821e3bba755c11301dd39fe0578e7e83a7074c7554eb183ae3ac26f9c5591be53d160f68f44800f07b40034f2f81863cba7a1c1e71e85395e0e68e568d7f138c35f44918abe12422efc10d0bbd1ab62af86ac8d47078c3514f6f81863df277ac5bf1a693b160f08ec480ff031c03f40e5807a039276ac0c31de93a8e2b58ea29c33154470c464b85e63b543254ced88ce33b46b9426384c63dba6a4c36b1a9204b41624f83853a15ba6d7c2e71b5e0fea71ac2511c690cd668a82b483ff15440d68d45066a07fc0fd802904c603dc1424417886a105a7c0c4b3097639e27bfc1ef00d513e627c849c9efb01dc73d84ff01453dee0e984771ef3064c0cf4db3892a0d320d7c0c9076a05dc6d94007890206ba001c0310cca1754003832e80030004001811e9eef09bc07a4f75899a08627b9c0c9014d3dc60f88cdc8107021404184d69edf0984014438b89ba0d94214838a9c2716147094f6d85a20a7c6ea8df71be53dae6f88d291ed304c40968d669ecf08cc7b2c0c70d9121fe43f8873086222227b1cd650bfe026c00480fe9ec31b946c14f5f8a8e3b727aec1a503313d6e350847e9eb314fc76e46b783ee1ada24cc4ed09313d5e1a184a30d8d3d560868e909ea70e1c7a8c06f015e022a79fc3a11e7d3d3e0c981b68247048c0454f1380e63c4a773c17d1dcd3d361d9834a9e97152c30c818c9e93044c06b8f049e8f0f2c1a44f45890212c27a1c49503893d0606c810d0bee03ba34cc0b5074a102c04d869908713cde0898f369e7f0d5c1a249d3821e274c0804f3d83e601aa0b1c16302153cee0378f39815e026a79bc0d91e09) (ReplayFast.packedGroup 6 0x6f2733c2cd1ba93936176869e9c9335ec4a34d8385d213066c185a30982399a4c6c5bd1319389e2de84451add386e04a83e11f3e3a940928f989c2f3dd42874ddf81b20434726451d85d214726b9c563201535761668e6093e30b342d341a39f86068a4c6c4ef1d950c7e176831e9317139c21a859e92cb0d9c4b245b385fa11142d94989869e0f0a4bdc373088e107a4b9ce491ea9214e2a7833907363b947c842c387c20254161478d90a63bd43c6496d853e150c2b7496589ce191a3c6c98b031e1e344c685bd0f1a2634222896512da0f7423149658f1a263422289890a7e35bc29789731b1225944f8878f8862367a3c6c78f12ca1e34771897a8f1b1e346ae896c8f1b25cc2b083e90f1a260c2a284330f1e259426c84e706ce34bc76e86dd059235b420d81191f3d35763c78e7112c91e3e3c7878d130615144b98d498866367a3c6c9730f1a25b409e897b0866377c4b28da113111e363c689651a021e3e32c897a8f1b153c19c8ee50f1a1e3c7c88095073534fe2ab859e9a4b153c24246838ac61a0a67dc6cf0b2127c67e5897a8c070f241b8834e801f180c315800e901701bc04c40a9818e3d9427880a8900f00e402280c71efd1b0616b82028c830c4c64b42c386720e6a101c20302520b0a31dc1fd05ae351404a8339034a35241cc458d8aa60a12249c2d501f6154c70d43db87b613c428443ed8862164a1f5c2db01f6386410f8e31066e3a0203acc8100e90f9e16689f0852707e412882db1d7901d609983e700ea150c0cacef5124901d61f381331dea279c403880b124a06541f583ed05960a74172825d0aba01d20cac2cb05ca09742ae90030d8638b203ace2d1c2e1b0c3608cf90c76190424982751b760a4c03a81951fe10f9e14e82e5026609742ae83e70a820b742c643e7853a0b94099825d0aba0b744f383e70b1b16344ff43e781f6154c099847519f60f9c1f489f908023b04212812b113133ee2328e6a99830fa47f34c81859a14fc71686c313e333e436784930976163a4f6c253202d277e2c28c8093b30d747f249c78b0634924d5c3dd1ab916ee2b090228a5316ec294421f85b603ec70c81ad043e38c419b808f04c5232e12e90151b9514a621e85950a5214942658eca8f973b2c297841e8f7b111474e469d938e10c44ed458d850e0b6c25084a9140a389c3e588d48ae70f84287447d831e11146c4442d83da09f2208c067006e00d4155827c857704ac0c1429b83ee0ad2099c573026506c67aa8bea826710b40d88d3f085e0bcc2ae8d5509ce130480c8d7305360974099858d082215042a1847d086640744ef864319f2243481982ba88fb27c44f68fed1f09104621682f30aba06c46aa84df203235cc14d858d1ce210444d589f1119607e412883dd04324004286819b13da12847c1869d08f9163621681b1138634fa099c4e709be13042ce82af19f623143df87bd1e5207e4128812f025604cc10c81971f451046179855d0362355425e84b30982406469f825d0afa104225ac2510a19104620882bb0c9e195432286bb0dae10242c689d888230bcc2ae81b11aaa12f480c8d3f04ba15f4208840b0a4612d432489d993be40723e5c251202506c60d88573853633820d8c1b1085b0b3481441b1885a1b7436f829b05e6167412e82af03621f2c1f484330ae60464681818f060a117c2298cc08f97154c07d829b0f9a1f2c7fc854113b206b413e8fb11e0e01aa819c1191a06063c43e4e3b864e0cea2b9ccf91ada38ea0d8c42d0dbe40cc1f484330d3609742ae82f30c8a0a7427f82910d1215cc0d8855d0942101419e848d093a2472819c90d205b1b7c3ecc69b09fd10b636f869b0c8a0a6c179855d04ba10b43ec87db053a0a4444381b1031e13fc48a80fb0aa63e5c6818125024e34f40148401066e27b42a08e2c89ff150c716442d8dbe191414d82f30b3a157412e82af07de0a741498291036213fc181813d1f963144216902d01f6154c7cb840108a200e40978c932063018c155502d854e3224349c2cb106513fe1f7859d055e3f2c182902c885b32fc27f842d01f61a4c7a08bec855313cc154502f89e20f1a800c4ed200139b636186c10d9e339473650279a1e4096250856c9c5713c47154e3b9c76106a7f0c4dd1fc1407669f843310f9381e7038e0ea0130cec2004f85922a04f44844e798a863e12728c69b201134861ee844308c5344608c81828af715ec21a8d108cb304ac813447d8a82136c23e44ff854e0c7e14e8c9685370b24179825d0aba402432290291cf23bd42ce82af05360c7c182881f053a313427f81f9052219642e4431f85b60c7a4efc2f304ba34fc6b984330aba23244ef829d0142094480e8d20863f0a6c16482f304ba157480486452052409473c8ef5114a0a7462684ff014207e414886590362394418e429b85b60b24179825d0aba40243229029204a39e477a8909053a313427382910cb2355418e831f053618da816c1f909e640ae12882409fe33fc47aa50298aba14fc80550258a86409231bc0bd031a073c30c8637049533ee1f7837319f5409e21f8f28a04b0b242ae82f304ba402434d82990ae1051e1ee843b1fa6051c231457b89ce10d42bd502389ce10dc2bd48c589d22312805c25d05e6402a810c1f90485407e265850a8413082426b48c589ce231224ec4ed0939)))) (q (q (ReplayFast.packedGroup 6 0x141c250846d02ce254c2a284d90422071412487770ef61af45958b05158a2b746ea8b4d03ae064c36a86d70d42197423d832106b6045c05f85d30c5e06dc11182d706050ee61dc850509a211b40b389531a0e256c1dc84a10e720b246ea86d50d423e740cd821b0a8a136423d832d0a6a149c0aa84008e730ee40b387790efa1af42938d0912b6404c49682cd16120c140c7850515c90ee6237816712aa11b44a983b90da3128c4ac43b982ce0ee427bcd0712b50ee60b3846d12a613642a283b90592375436a86a11f3a11ec0cd84f708da254c35e85370a4e1d2c36888e489ef0cb4267815516a2289c1cc8389126d0ee60b387790efa2c7c140c2cd202624b20e2c46f08e6078c0e241678772341c140816708da13dc14083b904221af476344f784920b2412888cf11aa229c14b8dc287730a0435e84c90a6a134429b847308e20ee46ee84f7123e1d7439c89fb060a28c41218175013e05ec01480f901d128c618286bd08de346c16f8f5702d639724fdc281055e14dc35e84f7123e0b547b5491f9f961d6a3aec4a1202d13de27b90168d47132428544f7894213dc35140e1806a11cc238807d01c200a239cc4c909a2090416f8b288d4709a414083b9052e13442648ddd0d7a2be458183051dd20b7c10d8243006605ec72e43b9877213de16b82808773059c14086bd06062be414b82db114d0b7e237847303ce0712140c1670e722c2435e8af70eba0ee41408dcf20250a0635e828115ee1d743ad9012850314dc26882c515ee1d7423785271f9609fc140813b1a360b7a1dcc91f077229d435e8af70eba11bc239830502e205ac0bd8a8b15ca2a8451880730d4602c456680990bd618844fd84f71cae2ada4fdc5370a4e3f2c13f828104263bea1dcc6bd15ee1344237847305162b341dc81c4923f1af414b8af68ebb011c02490468e731af42368739123e2fbc3ae8ab319c22034167903d0f35247e39c8d07123e202449282cb2026264a48fc2d120291fee5378a81091a29e239cc6bd0a6e149c67142df9bf2411a0b3c46f08e6088c0e4816706062b3c0da904505be2c241668d0714090b7e2378473044607240b38303159e06d435e8af9052e247c39c82df14091ce62378473044607240b38303159e11b40da89fb1f1a41120b3c5371be211bc239822303921af439c8ac9159e0c2415e8167159a0c5c54c4739844611bc39c81b50ff63da2823ca7505162b32822c78d036a22fa35ed0230d792b5656a8b38a0870e746994ad59696123456a47fd8ffa2d72820cb2d08ee2aea80ac75b059a3daa35ec4c90d7a40523fecadd091a2d0a39cc77d0ffa06d439c503f96ba2cdc23b8ac4827704dc09d8d66a07b134429b8fb50589404e2688537202540ee17287989abf134429b847308e21cdc457873905ca22fc6af82c6a0731324285902307f140de0f88f64a06b287c1c38b2e9b5f0a7c6d750338596264a814c2d1059a23d2811c46d08de3c627b5c4c9099e14dc47a875d1ed5407607581609edb15647b64e5d8a6a134429b847308e2086c0aa808f029a397251ec1e30d2128c65188a39062e28f21c8c3910675406629a85270801362e01b81e91b152b46558847715a1405e26490158a16116c2864dc39b863752809cf690589400e0be81049fdf11bc238834c9eaf171c5564ec78a6e149c7634efb81be021a572cae515422a7418a8a9a9d8f03ec1414eab80123aaa737c0e31df534fe2518b5c99a739bc3694689859a16421fbcef507ee1e5a2cdcbc9074e332a1fbc3f70d121e6c2de859a8d13011402583f71b9a1e0c34484370f091a263c9853f0d1125966698ccf07462f322cdc045009637343c1804909ea35f43c687850ec20d0c63681b50dea0bfc38b436989e2012c02283690b351e2e1b18ec88f03139c69f46c784561aba344ce250ec10fde1fb8787087e1bd21fbc3f70f06259421787930f0a1a2477a87968d130fa421487810d121e6c27a878d0686138c7ab86c71d8e1e2a27ac4f50ad63f72344c53f0ab60fa4025804909ce371436f86890d3610142b68343094212743c6496592ca0fdc3c149658dea111421f879b0f0a25943c343f788861bd21d6c4f1075a142209cc3f502720fda13bcfef04ed3cb601b8f2c9bd3041c012834a9b77158c1768dba9a9f37a404d4d4d8996165a355c387074a39fa352c3190626329a324c28b03751736275825d05ca15a40da830b0d4a1aac67c85cd0c92372c6a78d4c9ff305c4085422f89ca08ba289c4e90a253fc62148da69fdb0b54681412f887a04ba29dc5311c7d0c2e2b2830a884f160c29d8426883b14bc20e85ae9197159c4654f8b88fe1a543698dd49ecb11bc23684b09cef3d9436645a18a8a3e2a289c5a10a26146473b45139aaa144c2d04ed384b63b4a6dbc49f06560d2a117c2f11b9606d46db822e9fcb0794155430b89c60c2a209c3e908661584209441786ce105a28bc5210a36145c1668fad85d20cd67c08fad066a163a7e5c553006e00d41414def825237ba6b7c5bd1add3d5e2718f569f8716f42d84fb189de14227d1c4a30d7d3e662768e0092ff0db41c946ad89461ab24a4c97f026625227c2c2cd05d2381272cc2ed1cb23e0a7b2cce51af53c1e27883c29d83075c7ce4ebd831e061a704c4151c113a0627384e9116526ae1b989aa9cd70b343c64497892e) (q (ReplayFast.packedGroup 6 0x16e0708041010e0ff452b805b14ce408c18d8a5880b7021c1fe8391012e29641f1805a812f010404383fd14ae0c6c070405b86b2010404383fd14ae07741598a0b01c2010c05e839106fa062c01c805b1456011436d8159021e39bc526405b810e0ff401c8d2714aa1234505804114ae0e441be84c909a211bc04b8f51044e090c2f0872d0c5601ac0e981eb0326294a020c0870722133c6b48285029a021c15983fd07220df407080390a6a14dc02080bf0e962d1c5318a93008a01dc78b8d670bfa03a432b842b08162d240be810880830a140a6808705660ff41c8837d01c2075c5318a4f008228ac35185f11aca1a14309818d00b60f441bf83a314c11a8e04383fd08de3c4c731904314c10106109808707fa075c52982b314c61a8c0708237100e295452c8041039a045c6e08a610bef0d5c7e341d7810e038401c81d7008a01dc7a48d6683af0a140a680cd0426021c15980e1007217dc7bf81d70e1a084c04383fd019a00e47bf8285029a2a1c1598a930a6e149c14184c9099e11bc6e0806b078e07c40f18a8515222a5c1d189048e1b036c78241d781c2044c51c8a2f148628cc0eb8dc11482010c1ab877a8bef038408980470096247c79b808707220df40708a79145a0d5c3864285819a084c04382b307fa038401c84c9099e14dc29382850e7217dc4038f7f0e96011c02583c7123e24b453c8a2d14da29d41d182710e8924b679b80e0923f03843a58f3714f5233e1ab854a914f0d642a545f7810e1ce4070811304260ff455980f50bee0acc45388a995fa0c5c58a48a79d52038239cc08707fa0334070803914ba1ce40238f7f1b691ce6070808707fa29745268db501c2043c04383fd0566298c066839106fa00e44038f7f009629841ab873883b32b1c10981d890433aac045477b81b6175a2cac0470b291dde05e80b7142d1d76021804115a51d2e05f8f028e7328ac5308a630e1b0e8c30d46a3805a00bc52944738992133c76a80a302fe0f0a1dccae706362bf2070c08701c2116c1dc439785d21e32070c0e1072e2aba1e4c1f31a590e5e043845d07fa0e4401c84c9099e11bc2398471072e114c48d83c31492011403b8e7b005214d429b816902ca03a2120c4c9206e143a070c08707921a8c043845d08de0e7469980e108a60902368cb4b07462cfa35ec2f301ed1a8e237839d1a662a941d183a7154e2aac236847106760df41598a111ea217842fb83fd14a205647aa817314d5183e2368471067611bc1ec8d328bcb0ee404343c9810e0f242f2845d0c1d1a660b581048c1f117c5a645ef8c5e17ba2f3c40b0806183a2f2c46d08e22a9c159833b14220df473f43b9899e0ee21e4c4cf079e021c1dcc4bf072311b4238833a86ff02d42378d33073a0f442f3867c856711b4238839085032d3c59d840314f9091617a80f684832d241d18b3c81c30e941d38b38810f0ee452f8087151e03840a18aa281c30a045998087151e038451f83b914be02c40a48a1f00de09040a9ce830111021e14082451662054c0708a3f1666102c0438535099e046421280730772297c264846f165e0e4c1e48f15074a1a642f4886b132a26fc270860d030e05541c2837f02420b8c58682b319d9021e5988a1f01c204640438a3f00e61794599840b04821a466bf811e8bcb287c0708a3f1662113c6e08b2f206a2cb41d18e7e81c30384599828188a22cda070c245165e038405f869081c3179453b8281008a0ee452f80e1151e274c348c153154517961228b2f008a0ee452f8b31006a037c2bf8d67166601b403b8a1f206a02ec04585e50d0a3c7c6e08b2c848b116c59b415396620ee452f84cf0a6a134429b814f028605440c7842507322a3c5868153058a091481a8865166e1164599840b059a25822cac0df1acd15fe06f900289ef0114070423783c608dc348447b83ba3a52230c06f011102361c3808c877303ac80c432185e61e3216fc0bf03190a06237847108060d3c59640ed81b203b2122c461166d0906037846f08e23ce41ce83a7069a2cb2043c0d7151e036c06e8a5f14ee00d40238086836f0bb445441538a4e342209dc0b1017a28da07bc0f705be071480b40f782a60b8c26484d1036e09044108247048a03dc09d86bd0a6e059c3868835058e0a5c7378a71051e2b22122c4c909a20912120c1b702a60b8c26484d11abe0904122c0450092091a120c15302760a0481d81b705c6357c07b8d070d7a1324268846f05ca23d44c982d1052e2bdc1288241048a2b8468d83131cba05a454e428182a60b8c26885371a8d06de09d82eb02a503de09d815305d603dc0a982e31abe208207bc15305c61324268846f01ee346c81540f78d7a14dc29382831f9604ec0a982e3099213440db8049038a091407082c701ed06de35e85370a4e0a0c7e5813b02a60b8c26484d10482091c02280e10d6a03de07b8d67013e059e17288588277059c09d8251115d059e237895508da254c0a986bd02ce1b44581830f15d5059e0a982e30992134416f8241115e04ee3bc877d02a60b8c26885371d420b1c09d884682a7149c1dc859508da059c4a9895b050206dc1dc86a30942375436a86a11f3a066c35e8b2107f213440a942818772059c3bc877d0a4e0b242bf828112b506de1dc8b2102ce13dc1dc816708de25542368953036e34fc4ac41b78772) (ReplayFast.packedGroup 6 0x1b4c34d856d0aba1de2080c0370072153c24440f989ba33ea078c3831ea103a6292852f080102b603780af02a6202a04fcdf70ae9025e024804509aa132c12340878dfa10dc37c40798df210d4381406d826e099c6ff405b8bf63c32026c4cf0731004e020832d2031004602b8041016e02c402d80131dee28242838237144e285403c8a21064a12340088a0d009a283c06e806d06920f2c775406d80f22884201844f14490136020807914420c9427b81af141628942018f470bbd004605b801300b63bdc2838a270162282411b8a1500f22884246804d008a39bc008404d808211b4237803700da1f82008c013016e016c0588a09046e285477b8507144e01e4510848d09a214dc2378a0f0022013450d82c50f1a0ac47988a1c80db11dc509404d802200d42ca8013016e016c0588a09046e285477b8507144e01e4510848d008211b42378211142611dc026817b1115013629684c909a214dc236846f143a0b1c3c6888b02fa027c2db82451199004605b8013141e016c0588a09046e285477b8507144e01e4510848d015a010429684c909a214dc236846f02ae084450984770022040450e82c70f1a222c0be85b70d7a2532008c013016e016c0588a09046e2854509819300823bdc2838a2708ee282c06d807914421234192804d00ae00c4236846f00da00442e2888b0cea18440be8f110692047c2188a24802702fc009805b0e96085458a80ad010e0c34592408780ee11bc2388239069e11ca009c0b100263704520804100b6141c523846d042628cc23b8033015a11bc0438a2d038a28d424687e31efe28e4145894c810f010405880131b822904192805b0a0e291c1098a3308ee00cc02b80ad008e3dfc0358a3903c628d424680550cce0cca02ac19300ae015431786250d2e06ec7848299094d01e61d98fee8027004c2938041065a011403c85350801004e022803300ee359c02d82370a0e084c02680ad0a5a14dc2378013010e2d5c053822304721ad40748fef012e3b9c0788ff515622aec55c80f7091a0e5a04bc0d70082133c29a846f14d229b45378a790ff6064c19281d30f1a109404b862881e30104074847700ee02b404380a700b62d5c01982370a5a14d429b846d08de149c2ca8ee7084e3fd46e080f701e2299452a80f914c103c603b8b570a5a02b40538ff501ee14dc2938535084e010423b80450066359c06b823708da11bc0788271042a2c6c5668b1101f326e424689e881e3014c02a846d01e217cc2fc85890c463c240d08a8515b2002c4dc811e81d3016c03b8013008a00cc6b380d7046e141c109805315022b6c561859514ce03a407885f90c46395a043c013008a00cc03b8d6701ae016c11b8507042601340298055008200c41d98087167e2a0456d8ac3064a16540c98a6701d203c42f985f90b82188c68e40e994ce084c5618271042a2c7a043c05b042601dc009839d076a0ecc0568087046e010429684c909a214dc2378a85150629a45488f110326040424686730b6e0b1c546878d0c5e03dc17a81d2810f016c109850700ee01140198d6701ae004c1ce83b50766021c29b85270a5a14d4213823700aa02b4020832d0992134423780f9020216dc16380e901ee028c111811b15a211dc8208f1115721234339878d0c5e0bcc0de411b88da22042198876820305ec11c80a281f30104236846f14da1fec23b8ef113d103a6050805b042601dc02280331ace035c1ce83b5076614dc293852d0a6a109c11b818b00a6132426885b7030a0b1c07b859501d229845698abb01f2188c2fc80f104e2085458840f99ef60102074c045006601dc6b380d700b608dc109804d01d2116c56e40e980820c94237848d1e221e34336809715720bd417988aa812f0104018846d08de064c23b85c3023627a2043c5370a4e14b429a842700b608dc026804100621344236846f15b22b0454a8a7f167a2d540c9832508ee1234788888b13d219b40bd85c3058e046c4c1401380b601dc02280331ace14d429b80fd01d2055410980d7012e08dc0298057015a010407c80a7073a0ed41d9801315b22b4c1928403010e0402009c0d700b6014c056813b1dd603fc145801303de2c042018afa8277016c02b80550c0e180430286250c1a19bc09d81d7167a2aec588840b03260484165819c83af010419283451e22100c2838b548277010454a8f33152103e602d8077008a00cc6b385350a6e03f4074823901f2035c02d8237008a014c05680ff02760a3c1458af903de35aa09dcacf05122b240f7801281f3016c11c822302aa011411b821300aa181c07c813b159e0c34566413b806602b4147828b1efe2be207cc62f01f20c3455c8f4f159d03e65668f4f156d025e02d823700a601540568abf15ae064c04b80a7044608e4593828f01c318b407f409781fa014c02b8041073a0ed41d982811676040419280878c0a19bc1a2405b8eee04ec022803300ee359c020832d0a6a149c07c84008083038402d8113005a0104043839106fa1794159877703ae077414286150c2e025c50b847b14410a1607080870bca0acc02087771b02016a0eec5e50c1e021a0ebc0e10bca01040c581d703ba140c1fc41dd83ae038402085c683af1794811845b16b9025e5af85f51041016e043846f1236021c1fe80e114c2016c0208a5709920c6c52c90230a19))) (q (ReplayFast.packedGroup 6 0x17ac04c8009001603821c6c3a501390b4e0578da308e50ade29082b6856b0d947f884291db1070e0f081c282a73cec0378152854b0b4c7c981fd04be38c40d68fb484ef02547e084be843f318462f848d18a507fe0f582a483471afc3538d2e805f00bc77a87f2805f068c3c6802f05a213443a6402f805e1e9c23f87df03461e343758608805f1bac0d1878d08fe1f7c017874d0a8e0e343db84dd0b1e1b5433c862d0852193a017c02f05a6097c0d6855118b5068e1c687b703461ca427582cd03ee0b9c23f87df043e1d340ff85150a320ad43288cfd08321e9a0ffc2cd08fe1f7c0d18729043e1d3417381f7071a1edc27586eb07f6147c13b86d5083207fa13bc47f0fbe1bac13b43fb859a11fc3ef821f0e9a1bac32a86d704ef163c26e81ff83fe1e9a10fc2cd005e00b42a383fb04b63bb20d1c02f005a068c3c682cd043e1d342a3825b04ee18ea10fc1a30f1a0b3423f87df03f2087a23fc4d91baa369423f421f8dd6087a0d1c6eb0c821d34169825f1bda1fe40d1864f8bf61f4a0d1c38d0f6e0b4c3758d0103461e9a320c02f0a8e0b4431d86d30c7a09cc3b6463b85a2151c2c78dd509ba1f7c16187a68c5b00ac0188fb6871b00ac018838d1ce21e9c26e813d0c5a1f4a1c6ce710f4e13740158641006218ec3e98365071a19dc34a847f0fbe1bac32783eb0f1a0b3c3a6447f805e00c42a2847e8c9f1bac01880410a6637c409487068c8318ec3e984291ce21e9a31dc03100823504735462d88520d942c88d61071907260e480270699005600a8d6a825f00540974617802a347a09cc0150271184600a88528c1f005470d41a3802a068a304c0150c750fae00a83ea8c0f0054715421f802a087a2fdc0151fb117c600a8f90840f005410345ed802a366a2f2c0151b2507fe00a81fe84c7005413145c7802a3dfa2dbc0151ee1168600a8eb886eb00541ba4595802a2d122c9c0151a7915d600a8d2680530054014406b802a01aa2a4c43710fd0216042837a8a670054299826704ca07f4715451386161a9c2dd44f788ca152412c86b889a30b4c07d81d3892637d40e944a7802a33721fcc04307f1126e05b8f7c80cf010c033448789b216820b3c2ed02cd12062658db688fb0bc4465447b821a3aba0ebc0c903ad11d60e68f4e88e702bc40544278aa6384a13fc55304fd05960b28dfa884b159c36c44198aee3f82208c2ed18990e0e0188f1a806b16f423e400d802a07c45a240059b463c52001c383000617840458005001a00d21fcc0bf119d0ac608680d908060ac477943e38d9e33e412d8eb309760ad21e5ce771b4d0e662b08fac872f03ec37843918f2e2004099877486ff0bbc377434998160e8c6074345809601146258bab0746311a141c55305050c3e2568d3885e7005479e42e18806274a033c35900cd0ace0588d98856317b4337809b001a0d12142c32506aa0cca123c35b006202fc08b85d0845f0c9479a41d7876602920e2cea51d360e6c10d84810a19070621b88748237046c622830f1881046e18d8640820303247494067805e392a032c6530caa172c36b84190972164201ccba7185e089c6184037802a011c035403580620e0c1ad8dfc80671b0c3678ff0802b075c019875300663bd43ab8037006636b439f8ef50eae0b3429f8015006a0f0201bc4d9038900d6369869b1f061cea00ac0330ea600cc25080370e9200d43ad8dbd002a019c251874f0382126a019cef5006a36f4032806700661cdc40482d10072128401b87ef1baa1b3468a83fb1b5a1e6201cc035100600e408087ec80733bd401a880905a2151c08d8dd4806f00dc01c84868067019c156822f006604043f28dbd00661cbc1688dd50d9a34541fd828480670b442a38067053e00cc23a8dd50da61a6c12384a1096215bc2ad856b1c4e1bea123c033053e00dc01c85bd18ad00ce01b8039048e121c123829f09de00cc01c85bd1db632645c387a307123282123c067020212c42b58e270e0908be77a822f02021fa2117cef50ffe0a7c2a18dbd0e6636b43ca83fb0c9e1a6c11742458d36150c14f8fc8845f3bd46f987f5045e12847c18772845f15ac6de801500ce070465241dd83ee08ba0e9c5531a1500d60e9803503ba3bd43ff8fbf04923bf420881fd0eae36bc3ca41dd83a613a401a82c905c207740fb864b0ee5077601a8db083a736f401a8ef50e6506be166815785ea074a01ac035006e055c2a98dbf02ae00e470c81dd09ba36f412281af0e2a1e2427482ef0a8a38142b1875e835f077426e8dbd1b8e0b6c01c8e191b7a3bf40d781f50a261c9a122c2c90821055e0ee84dd048a055c1238d5d05620b2477e81fd05a21cfa158c24702ae13a412281dd09ba38142ab82859b5a1e42123c5450a8e07120abc24503ba13746de87110a8e040439382d11baa35d4366872b19ca345423782471aaa139c38e8ed30e2a350439181570e41091e6de85570e5d09161748dbd05de36b438a41dd9b7a07746e987190e860bbc08087a309b236f438c84e9006600dc71c877f03fa086c168824907761d8a0eecdbd006e00e43048dd30e321e8c177854509b2104416482d31cc21dfa0ebc2db0821074e0fb8512838b04043a441bd836a36ea0ddc2d11c0906be01a80371f7e09f412482951b8506762b182cd2015055e219859282770d9421486468237) (q (ReplayFast.packedGroup 6 0x13242844117846e0104196873b0992133c29a90370a1e24ec2de845101ee107c08b8aa715560d6c1c089810d02197c6e083c3154a0c941d08f3f0866265208bc46f08e20d3c7b281e7039611bc23690371e3224ec11b8041006225543ae83b90702260434086650baa0cbc08b832515f508de2378471155200444c18993069e2d3c5a88041168e0d6c2648b3b064a0e8428683d50fea19f42468d6515ae28f411b8223013a29124c9c45116a5260e236846f206e2ba478c831b15fd26061c083d692f30124109878892e703542e3496f85961d623c4c041065a11b4237903f0f112596109816092ab01041aa835b1671252621b84330f65251e39a87f703ba1dd249dc011154e030454d47c7891a1f1a485c0631ec922b64ac82e51321226e4108823053a20c23fac357068e38341ea47a78fea26da1cac5571d9e15c21c7c35b1faa0f5a10dc57307c213b46dc8511072a3d1410d4329871e0ca2107c20f09ad1cce44d829f115918c631887a70e6506de17481b691b7236c14e890a8c631e9c4834567852e0a7c49f44e58ace1394318479993220b9c469429b85ea1e6414d468f87d21a3a482c90511ba0a7448942b78ac20ada2b2c5650ab6280a318c1b505d6096414b8630920b0a7c482493584a224b627985728a27139c1a18513044e0eaa15bc563056d247e29f89230a8e281a482c913052e251a467c18901c6061a362c53f0ad906de17781b6856f155c49f40658a2e0ba403286c51a760ada466c8e302662482465c5571d7522ae4d08133125d131621b8f5e856f0adc262468f86ce1a3a453c4f311170944287487788220a5c74b400b8166002a429c4cb0a110eb61d6902e90171a946a943118622202a410c29f052e210a405c81305ca2042404ce3b0356185a349c693059a0b44412480784f60ab2257c4af00d508c611883068d4b1334286430d8d4a31dc1868c789007365c73147ff89b215147c546e387d20d9c37147fb8a821fba3fcc5430fdd1fd64b489b3026624d23f9c53f1ab11fbe2ab8eb50add1fa63f488948d271a4c42b47ed8996143a3f4c857026621123f2c94b00ea26023f0c04107120e0451142418992090428447df8aae0ba412d8e5119d11f4e6068c15091a2fea3e5cccf19b2123463947b793ea25244fc47a7853a0a7c46c47a3940e264c03a895a8f3319547b04795808a012c1e2425384a6095403547919d3614321cac3950a1d1e263fe87e28467361c119423b87462eea118c2310476135a3bfcb99044e2fd229bcdcb11c114ce29b8532800702ec0014005817e00122a4c39d0a91023605d808c8b6711142d946eb89b21baa1c6c0b50719070621a81c0845f0d5411741cd839a3a1228ec2cd0a391dee2208fae8d7b043435e4779839a3de224ac0b103190c4617582e7106d0a2663c8bfd051231d208dc11b0621072624a81c881c301cc07042b186b20ac23bbc0bf1e091dce7e98d870845100602580290b260c9c200469d939a1a7421a843313751a764e0843713a112ae255869d137225e409989428d3b1a744f744ab938a275c21889ea849f38ec255891a835706ac692424d849e0934035476d817e02c45e345e780e2179a3b1cdf719d11d7e0aa871c8eb73a74802475792de0b2c4844677831e04222cdc6770b3625923a9c0b501822ed23a5c0b9017631fa2d9c2fd0b6616d42988e3c8df71d2c63646d58daa1bea3a7c113021e2f5a3a6c0b1016e2d923a5c28b18191d263a48c868dab02f436a474998c6123463e4743851e0a2c64b471d86321c72121c63b0485182e305811e80170444005473f820e060a39dc4cf0725002e145800a8707045c1c1473983e2190239bc3ef07ea383c8044727841a135a386c70d0e4d1cce14b893a82cf059c41b82e9108d1cbe27e82428e5b056410a815a8e4f1c9c5e8811117b51cae0108fb88e1b044c38647298092078c0354705817e1c12393c115022604345fc472386b60cca320c0450c811c861558e2e8e3b30cc63b831718e91c6674784008e2b1c5466a835919951c561af835719a11c460f481ef04f91bee37d8ba5015e2dc2215c40b08550b4e08782d28e1b045c0878bd48e0f0114061806a8e0b02c45e446d981f61b6471740f581ea019c2fc46fb816e02c45b146f1832201aa188cc7518660c4463c46eb9baa151473443198492379418c831518811b6e00f81068db307ac2c642638092098a36ac0b301722d8235ec0d902051ad611480ac84c7098c01481970b191a9e02188a68d47044c69880f48d2f02f405c8b7281c7038c083469585161dba142ce9905090be60ef82f885ef20e417b8814813f14fc168829f013e0f02005c22700150ac61d382b0811325cc0444685976a0e8c63e467792ca0e941d08bc480070d6c001467588823c9a339c0d305e519be26a84cd087a1f2a00ac04500290f1e26784c9078d19b6064804505e5193e06c8eea8733096c165854707311906063806a8c7701240f3806a80f301e443f462d8e4a1dac23e87d48aa339542c745218a8e0b3c6b9451f8aae25b228cc1f705ea0ae2224c4491d3d0b0616485a6826f099c09b82c08a2b0bb42b182cd04ba10447c086cd0d1111fe0f681f3050510667ee87f083f707ec7ae43fb805602e42a543e3858a3ab429b82670c0d073e16783e281c3037408f400f83be3b02005c1cf001e) (ReplayFast.packedGroup 6 0x5de2018c7d064e3d3208ec3fd1eaa2fa207ec10f190602c424a86130c2a35945af80fd16fe01bc79d8f1d073a0e9c63d8e0318f903f605880fc800330cc0878c8318fe118c16f861516be17d40008c19023a2ed47a98b7f029205345f48c7701b211ec780826904e231d40ff8c54823b043c64182df0c3219c405f8177047e047473d8b7f070e0f5a08ec23f021e320c16f86190ce202fc1ce83d1070e2dfc07ec1491e6e2fa2000cc33021e320c63f82df0c3219c4231842f017e2bcc08c81231e1600045bf840f081a04745da80c3047e03f47b78e7b077a00441ce815b07a20ff41c08c7a823b02fc4e98f0b0ad2037408782df0c2a198c30985891aca2bc45768f1300e60acc7318c7d080a047427581f7073a380c1a5868b0d0e097463d8323098e1ae41c0835b08f20cc207ec46301fa05fc63c8289051e3f9463140019866043c641819318fe0b7c3098589183202fc785812316fe1864231803f01fa03840008121176a08fc2a581cb05c2110c21d8441110a04cc44442e19cf605fc15582888327306406e8c331906113c642840b03262dfc24d80710c15064e2278d89190630cc60c844f190a033c0c9830f05c2185c63e430f8c4630ca0c9c3dd089e321460c8c3301fa064c187818506a239ec63e8bb501620b820c9c44f190a0f74187835118fa0b8420181930776062c28546358e9601c4045c3871cfa022a311c0bf016231fc00a8bb4847f0d5c1ad8c7d077e31ea0c9c0bf016231fc5da83b7047e3b520c5c1f103e631d40f68c5503ce318c0c5863518f60e245bf81930c4617e43af86428327064c3598eb117d118d61fe86348d67055463b826b1cad18d60f881f318ea07b462a81e718c6064c5f48eb103e207cc63a81ed0c6a3152321cf7717d118d631185f91eee0ff45f4422f97962f0c1178bc886930d245ce45f185ae07f46a285cf03d21bc416b81fd1a8a173c0f480951f6617c460b412d84ce04b46f845c989e617b4126850e8b7f0f947144123870e048a216c06b03e610b227ecc0f193a0a2c63744fb97660a2c5cf441d89f633fc20e897a894b0f74220846283bb1cf40ee875086830d042528e5e86130c24677424b863a075405e824b0c6a3c5a1ffcd1519ca0b3421a8d82877702ac4d185bf05cf02ac69a89a2810b3e4c1ff83f101090b6614b82d10a8e0eec18e84b31dae196a055c85d0156269416c88ab12bd0b6605589a51f2a23e416b854705a21b04460892f09d235ec1dd86df049218f47f18f8e8157268416c80ab1fee257a16cc2d905ce257a16cc2d919c10b9e77a80ab93460b9c46084fd05fe24bc17280aa85cf268c166853f05ce24bc14e855d04ba0f9c7c6847d0c8626744cf829109523ef2055c2cd0a7e0a742ae825d07ce190c32d81f90b920a42040ce11010202aa2b3cea10acd17be2f7847286270c4c5be831b16e90c4e5bd8b8106262dca32fc5611b8a10cc1f48cf48c9b150c14f83948c1f0d5c30d434f9d460d3a2b3c1b70acd181e1a58caa841f10cc41541c190fe083c43f81c1086621a22eac2d111ad159e45782e5117d14d6453841f1bc2355a296c2ed107d149e2998fea810302041dc44d780fa3dca267c98700ea254a107c1c110d50046008820e8463004411844c980221c9a25ac0111af1082e008820a81cf004407342098022082223bc0111ecd02a600880a888e30044303446f802235c2236c01113bd020e0088082884f00444e3441f80223e1a1ffc011084d0f8e00886b2847b004411e43cd80221b221e3c0111a510ee600884d6875b133428443a194020d0c4f1438f8fca27da1c1c4f3096901060fe8040865321f421988868537151c2a288fc84c7098c7cb423399e600440638232850321ec697886e8483155c2b0887a846f155c2b741d98aae334a0a9c56711b5045e274829a81ef0eb41e24065859a0192057c0af02a501ee166864c80f30b2c3ef404d80f60ca2020c58507c5004e16d860e8023004422f845d04810046020832d01ee0124025890b00f2116c009811706fa013455781d900220ffc3c4411781ee01e42278237022e116c0208383071228a403c80f708b6242c264804b12f2142a11bc4c90096133c02283cd1216011c5408a47167e36745aa41179216012c024804708de2d4456b8b3b05021f1a03cc0f71216012c022804700820cb426484cf0a6a11b423885270e760f1c28485bd046e114408b841f20120e0c3f0838102922d240c18078870711b423787ab0f52128c3d24117808a012c1e38041065a1cec4858b4b148e0e04368879c81ef0e0c264811708b6113c1f283dd0a163fbc6c58729099214b42d780f7099e14d420f8041065a11b42378b590ffa40fc4dc89e88707045c22d903720710046008804116860e0c582411788de11c41a78117046e0104196873b0992133c236846f071e2ab45538aa50702142422883c315560e844cc89970946266a1c7c117046e0104196873b099214d423684710a4e00441dc8463201216f42868d8b049a28f41c787e1070203340aa85c711510e3e26784c9078601041968b350e7611b4237838f169611dc55e438f808226043408665065e0e3c1928b3e88ef11dc56a89ae871f03dc2678535083e0104196846d071e2cf482089b9134d0e3e2678535083e0104192838f13b22b0434e83a109461fd21dcc11708a2))))) (q (q (q (ReplayFast.packedGroup 6 0x20343ba87eb09ce0a743fd41ff853e0a7439e41d18b7a3bd40ff822f03a208ec3e784351a0202ac11f83450f9214fc2ab87810dbe1b7434d86cf0ae215b42508d0f0f8a0c5c6ea423f831e1bf211dcef503fe07441b38431047634bc36f86dd0d3635b476f845f008a012c023834901ba04641a281830eda3c147858b950e1213fc1cb423b9dea07440ff8045008e10c40248063100a156c123823f0efa0aac14e823b09f908fe21883e906ce0184022804700c61014343870f1ada08fa123c06100c6063c387423f9dc2060a117c1d1101a10d41b38045008e1f3469783e90dba1c2c6b6818f1a22106a0ffcef503fe20343ed8f29026a0e4210bc3430fed07fe77a81d103fe1f743e184370e060114023818f03060464094807b0f0d07fe77a81d100c2018c10881ff0d9a33943878d2f0df907fe794813507ee383c0ff87af13e220120ffcf290422012c02283c5010e07fa108c045008e063c15d41ff823204d403d83f683a3011402583c50f821efc0e887b30cb23ca40438119026a01ec3c141d1808a012c1e287c10f761ec421981d083af063c37c41d18a7e38943b34197853a0a5c00d41938ab6073c3618ce8831716f40bfc18f1a4105f621e84230842132c2978eca82bb10f46a6815c82ef326c65184031805057621e85bd19e210741fa834d1d9616d429782a708423e847fc8c9b1946300c201812b10f905562778426827f19643494139a05240ca091d0291249040e1289021032e086207ec759059a1d0204ec8f3114a238c48689090b9a247200dc01b013a34d4490409d81fa027448940fd81fa23c400d81031246048c47f84dd085220c416686890d9a34543de85371145048e0818923006a20c2081c0fd11e223843aa84870a2a246421488ff012a184207ec2d71aee006c2cc89210eaa20c40c7815d054e1c74066821301fa14f42a28919090a12240f88e7281fb006c2cc892101fa248c3aa8d7711c2080c45184e90d061b74367820712263fc47cf88fe81fb006c41880e5825216ca065c373135613c423b8dc8803703942ce801b11e2027448987550be223fc41886c1019624846808527120d0396491883100363fdc47840cb803604fc478401b80363bd4490401b813a244c2de8923003623fc214851511c1027632c88308037006c4898ee31061006e77a89210eaa17c44788e71120e02542de892307fe0f84366839b00360ce448c401b8eaa17c473388f08007000c8188bbc800f0a1407740038092011c5cf84fb0006001c00d809d172d006e07d80070092011c27d873c800f032c5d88007042e084c5df83150001001e134801b01962ec40018049008e13ec5d981d1173e04440258bc501ca2d9401580fd172e1af41368605177e084400080b907f61a9c1aa8bcf000e2f0a07ecb650006012402384fb173e04440258bc5179603f45d781431742179c06e8bcd020618045af808d08ae2f2207ec0fd062e2efa07ec0cb17620a5410882be8197000c0238b9f04de09ac5cb8bbf02a205540a58baf0e9a274c5d04003808e2e7c0258bc508062f3422780cb0bf2011c5cf80031eaa2e5a001cbc9008e2e7c0258bc500922ecc0e8811101ca0ff45e1822f0cc6000c1238b65029e2eba065c04b178a2f24024804709f61b9c5cf8403179a2ecc0e8811107f2114c5d7409d9bbe1af204dc501041501b605f8f3680871adc04e40238516043c7324015808600c41aa8f4a8003005404d8c3300022ff40898f2b17d100560008bfd002a038c60c4015813630cc0008bfd1906032c2278c85081601b408e8bb5002a05ec63c802301fa063430985890c4e048417484388047005404d8c3300da04740118bb481fb30cc05b8b7f00022ff40bd8af3075e0edc008830c802b00045fe80cb013630cc2278c8500da04745da801503960324641840b02322bcc6f080fd0ee60f641d983b70dfe1c0442f8c7d0316321c1ac8f4b016e2dfc0088df902b504760588803092901b664180cb089e3214205809b186600045fe839d00da03f45da8073092a184c2c4810501ae047a07ec0c9014a007c082406d873a03f4011c00117fa026c065844f190a320c2058de902f631e40648047020e008c00f81391ee61ef4036811b05e615d43a484f9128a0c844e440fd873a032c2278c8500022ff45da83a71bd231f2065c09b1866320c0008bfd18fe118c05f812305be2dfc30c867101960e7407e817d0d0a380c63d838106b60f5a07ec39d020a39ec012834b0d09032e04d8c33190631fc16f86131aca048c5bf80bf08c604640008bfd15e6398c5da817d01860ef42bf8f6f01f9026e2298c8508ba31fc0008bfd1906058c60c840b01962fa406d810902d22ed43a98073074a1a4404d40cb80022ff40c78df8800300040658be91906047460c80dd08ba31fc2298c85081618d40a78b7e8197320c086811d1832037407785fd0cae117463f8453190a102c743842b0c6a100c1be838116fe31f463d80cb0c2e093c404411d82862fa406c810d08ba05145bf8c7f190603bc2fc85e3011901f67458f52800301f4227800081fb00440ad407d9866320c6428463032603f45da811d18f601f45f4814916fe126c1c4861516be38ca03ec07d021e03647828e91016e17cc5bf85ff029a177c201830d18fa05d40eb411d81fa2ed40bb83fd023a2fa42f985ff0c9d) (q (ReplayFast.packedGroup 6 0x3a00bc01700750066633828b1919005e69a84f50b02003c00b801d008a011c03183dd07c213bc00c80e51c4e11140c787bd0422060c6ed82ab0a4a15546be837b02320b8c1dc81f5013a0924283809b04123afc242802f029603f40bc80970e2e1e342728760812f151c15c814104b61954291809707d232043b441798e82077438940fd85a203f20a5c79712de251a04ec4ef001e0f7400b801d07c20064222821106f616041dc81f51afa0b8c022818f008e060c08c8e270a62018c15587bd01ca34d427a83cf0a1612842588deb07ee1c74164814b057203a4328832d0cf21aa4144814107161fdc3ba873515de02720a0c9050c59006669a817d003204d40bc401982fa13bc00783e107ba006400b801d06f60f1c0a0417d89de003c1f083dd002e00740d9817d06f60f1a0d9cd3502f31c2c38486f319021bd204bc7d707d21f22030c04b0092025a01dc00f089e091c01d800f00c2011402380630f9e1c3c4028211030614fc3ee811907d20ad41f087ae81ef1f541a187b2812f12a424e403b9a6a2032007c1d100960114007803b02f206cc07b837d03ae35f40ff8213012e40bc3dd876719021e0a109c42f0426111c22582710df9084e3b3871f05e21e0a0ffc53b0b61075e030804b008a018c0ff902f012e075c6a8837f0e1d075e022804b03fe40bc04b837304da075c3cd871709d204ec3c241d783fe1e5421782e9100a36843e740f7836600ec00780f703ae07fe3e082ef0e3e025c23682e90f05075e025804506d240bc3d7809705de1c6a07bc00f03a235f407b836908961bda07bc1d1007603dc37c41b3801e074465d803b03662fb40258cb906ae011400180b503ae1a041ea41d7808e3d0460441b3801e074465d804b19720d5c02280030076075c0d983fd1969075e05a83d30cfa19fc6b28b5f1cc63d446108149171506ce1c08cbe82f300ec00781d11a6a011402587bf205e025c0bc8775009231ac0238c0900c60aac3a141798e6a0bac3ba403b801e074401d80450006012c0b7822d02f2229c3774179809601142cd8445008a000c025816f031e406c09483f705d20b943be416f99760e8c65c40f7888a063c231402f88ca119c3f1400f83a2003c0258045085e166c1e281d708c5003e0e880f7001e00bc69a87be805f003c0e8802f058100ee02280030096012463683a318e1003e00781ff00c2018c387804b03a2011400780f703fe1f042cd816f02f201140e887c10096312438288050a7e1bb42bb8049008e1f3c2ad82130fba0fa401d8b41181a31b461184051e160a34343403b808a07443828003009200ec02383a3067e30446388c25021e0acc78581b31e95084e02580450f8210fc2cd41ff81ee07440ff84490df2012c022843d0b3507fe0e880f7042607fc3dd87b30a7e1be417e876719821e0a0ffc1d1008a012c2cd84450e121bcc02280030096018c15581fe84270114001804b00c61f243d882ab0ed207fe14e82ba81ef003c0e8879501ee110411d880481ef1e5469a84411019003e0e8800f0f2a34d411f82e306d20114025902f06e613c40ff8045009640bc1b9836905c6391429f80f70942155c36f869b0ade084c3d086dd1ada0d8427887950b3a110c12e8edf02320a12109c2950dba1b3c6ad85a7053e0b343a384930f0d07fe3eb87ab1ab6309c2d185550831003e0e88d35001d00be0e88d34801f0744022800305c60124023823119d61b8436f86dd0d3607fc15f826b001e00bc1d18c1118e20a2c3ba402f8096012402386fb0ee9003e2ab86a103a20b8c109800f09421b12007c4e70af2012c02480470e2a127401787e308ca1364007821f18221a54638421f808a000c02580490076011c05a83a3073e303463686fb0d5e0444115849684271aa40e880450006012c024803b008e018c2458341092212c43e98111055a1ba413f82e1199602d417c85d30bc218940e880450006012c66580b5009231b42888779043e084c2308b8c85c30e8c2468c7084ff09fc72f42ad89461ab413fc3a319a909ae0e881ff057e0b8c67586dd0d9e1b8435088010fce375413582ad0fe109ae16482950096012424e84ed093e12842988f9d033609ac13f801a83ff07440ff82c190020b0415fc04b008a0afc00142c1853a1dd20ffc1d11da207fc3f8853f05820a743b742c189ce0114001804b0fde0aec2508511050e18ca0ffc1d1008a000c02581ff055a0afe81882ba855b074415688a70e610ab60e880450096166c384816f189205e42af84e705c60c5c1568e0502ae151c3c98f9300350ab618d855f05c612ec36581b50ee10a3e784861d08e907fe1718ceb0dbe1a6c0e880450006012c031828f09420a1c15681ff0577327c1d18c9a851f157c36242318b3a0b8c3dd87bf1c8a1b8436f86dd0d421aa434d86cf051e1ed476887b90462229c38f8dd70ecd08c676887b9094214444298509099a012c02484a10f962b7c36e86cf0f7e1eec346823105821e72118c68d0f3a356c3d9843f0d6208c2147c557009601246ea828f0942128c24e87b8851f0b2429f856f1f3a0a54135819b1d6e1d12144c2e70f521afc3ce428591160c2418342718e121bdc6d0870284db1f743c382f50e490976217843b0f860da46ad879e847f110c385423b885e10ec1b487dd04761f3a0e8c45103a108ee6d087ae845f) (ReplayFast.packedGroup 6 0x36c0848169147600f403985c10cc20162003c0e315122a7c7958a5b020e035c012805b000a2c2c0278007161e37a41ce811d147605ec0508b07026e0d3c2b34007809e1194003405b9bf2042c0ad40058212038c544811301b6026454f800515c6016c58980c11e09026602d8b13000a2b8c235846902c605ac0b6816915122c1c58c8a3b045200f4039838d020e17a406b80df0b8600b452d405b800a2b8c06a8a9f0bca058c0e58a89021205ac0b48b07147608a40598073013217ac310862b00b62b2c0f281e115ea2ad4088805081ab001457180bd020e035c06f8f0514b50346067800e80b711ac23381b9044a089c583817b147500de18d8af4800b001402d8af51e56296c05580e3039607a454480371569016e0f780d4800b001457a8b13009e11ac234805b163a07c439c80431476033401e8a19005601bc0838f2b01ae066452d405b809e11ac23481df06be016c55a81e9001e19040668a3b143200f40158ea700de170406b810680b7077c0718f2b1512296c01bc05b022100160f780371626034406380cd153e28ec50c800502270ff452d4005805601bc01e804f08d611a40028b1902e62a2406d819881ab035401b411188d6119413781a0805f078c01740f3817e02f45898ae303c602aa02cc46908ca1c8c22e8b12809f013c54f810f14e6044c028cf2b14b5013e027816314e604340a18a5a809f013c57a81150222296c7958a72809f2a2402c8a5b021a29cc06d8051009e11ac23482a704d204240b48a3b00e617042f980f280b3014c028804f08d611a40a78b17143201c402c820714e603741084207829e28646fc80df0d3205a45838a3b0c661ad45714059829e2864038805300b23a34235846504d209ec10342118b82177478e820987fa2c2a103c1a11569022e03880bb01150806168896d1bee169a0d3c45b027304bc28641238272048a0ccc5c51dfd057616b8f8e81373bd404d41358862212a04dc5bd026a1ef40ae853f01363fc47e788368137026c3de884e82bb1ef442a41358b7a1ef442b409b826a14a404d815c826b04d404dc0fb0aa6026c108820104c2069c0cc82831ac60aaa09ac44910aa209421e8f29026a20da0ffc1ff116a22ec77a88bd0a7e081c45f85bd09de019410488b1042222dc3c788b30316204a108c0fb0aa610f439b420985b603ec2b98edb001a3eca103c8bb1dea22f429f81ff116a204c32c88b71a92004c45841ff840e22dc0ff88bf1176227414f85bd1dea22f44098035054e22c42148ca0840f22ec0ff88bf0a5222f409f843d113a22d42ad8e0f11621d8c2d341ff840e22dc45d889d116a156c09e88b3086e07fc3c04207840e3bd445e4207916a10cc45d889d053e150c2ad82d11b3e22c47388e810fde3b7425084d91a1e22e20ffc6df0d3633a2022c021003e023c02240af874e02ba0eec2350431075e094804083a313bc1e341bb885e0b247ac41b38a8e13740dd41358b0e09a409a86930b4e1f643694003800610b20d6c0030be1060e00185c882fb000c2934041800601020bcc00312e5052e00186728283000c257412f8006094a095c003049903f6001836a81ef000c37840e5800614ca055c003094d0036001800c813b000c1e4409b800604ba009c0030025021e001860880f7000c238406b800617ea032c00307d5018e001820680c3000c2f6404b8006171a024c0031e1d011e00185b6808b000c2d04043800639ca01dc00306e900be00185948053000c2c94017800600a2007c06b0007005c00783dd008a000c2198087086e19643d94003808a010c00783e107ba000c017879d089e3ca43d98da10f7500be0228043001e0f740018017079e018c2738d2f0dc219ec01d8f29008e0d8c68083a901ee00bc155876b19460a743eb4047800600ec7948045001e0f8400b83cf00c61e841b38ec90f5200bc155876519460a743d540458086003c1f083dd002e1ec41dd8d010f86196437e4043801e0f7477a80170f7e011402185571001011621b87cc8087003c1f08ef50f5a0f743df8363002e139c2ce83cf009601242cf86e10cf60ea440087cd008a127403084a1045d00762ab833480073bd401d8003008e007408c801700ca1ec421a804302521bf2032c01d0232005c3e18211026a021c021401d801e0f643e6801d085202aa023c00f07ba011c09481350006046400b859d001e070438580650f6610a41f0879c80cb005c69786dd1ada019476f870280cb003c1b3836307c21e82023c03b008e0844032807b0e15025e2ce830480f700ec1088017010e046403d86f480cb04f4023c0170232003c1ee894900ca0ba403d87db008e1efa032c7870dc61e0a023c68f0b75011610b87be80871e1403d87cc8077113c0074003801e113c001401d827a1f0a001c00f08ba005c001801d05da1bca00ec003002e167400e8703026a0c140258047197a301c65b84030df9007600186fd002e003c2b083e90af60f7437c400382520fdc095811900063bd432a86d70ca6172c00b800f009601146e683e1003a1f6c3d084dd0d11007620b803a800727cc1718003002e0124723874705ba0b6c3ed82cd0a3a145428c8c650fa20a3c0d68c588007007400b8045008e000c6278cd7182602c421a810f031a184c6b280431ec500ee03287be805f012c02485030939005e00b801d88b6))) (q (ReplayFast.packedGroup 6 0x3ec12f89650b1900fe12f80fb1a5616340f58060805b00fc01680ec80e3226c1538ca080db04bc287405f8b7a13540c1812b00d2407c052863b0e5d01766d582390151012602f8f93054e01247ba854d00be3ab40fe82c504ce403c047852b1f2614c40a7853900ba117c2d7845d08020f0c79781c10b3618c4651404988ba403c22f80490a21017e0a2900e80bb0174807404983da012202ec1451ca5016e0cb85d51f410166194889880af089c169405582de2f02029c12f0a1501462b083e91c121b342c884b30972191a027c5bd0ae5011e3bf8bf6808b0b5c0eb403d89e6040a01bc583019500c616d8044805f161c09f402b85da0b62011c5bd0949006621b85128017114c22e8988800f0064621800700150066657845308ba32b40118c0500122fac00c85f30bf217fc2c486270bc63be40c7802b028a02345c4402b995e32c40048023180a307c0af840b01c204845df82af1cf60e741728439012e329a00cc023180a00240d8400b804630140048f3717d50026004800b07fa32a4004814f171201c465780370046301406e802b195a00642ee8589006100660118c051e3a014c05c80ff18ee00ac6568009004630140bc802f003100de300860d0046301406e802b195a00240a78b8900e232bc018c11f0816115c658402b8012114c6578023180a00ac60f80dd001232c4205814f01162e22015c1430011002e0a18c1e8013310c0038023180a043c6578009195a0ff4654835b0702186c005839d06460c94303400b86b60cbc331867f07ad00262278c43000e008c602810f031a184c30a85ff16be002c785800901fd002e0158cb1004630142018cab0016310c0878007031a185401f80371e96072c30b83fd195232bc2318f21019e2e22005c031001500de0118c0507fa03ec654835d1966337c79180188057008c6028c43021e001c0c6861516be184c2ff89d31dd6002660f8009029232bc5c48f1d0015001e05f80071959008e071867718863cac5f58c1f01b6008c7958beb183e036c33b8c430eee32b2011cf05000f02dc0588b89000e2efa005c3fd1951001e03b80c30016028c0538101076a32ac6588007029e05a45f58f251809001e00380c300ee002c0538001076e142c3368318801707e40038219055207b43834007964608341f182511da9001601580071616002c0118a5b000a29cc22e844f153e2c642018f37161e02c470183b3147500ae011803714b5008e00382088017001c585800b005a044a005c0071616002c08980232039002e5898023153e002c0a48a5b000a01b4539400b962600145398a8901ba00ac51d8073001500ae0118a9f000a29cc5448b13017e001c585804f097a130c01e8071143200ac3068b1705be3c2c3098627008e2c3c1df8e0316320e7420584390c960482023cb1300462a7c02780bf000a29cc01f85f703961c1a01ec00514e6037401f846b08d2170c015c61500462a7c589804f05bd008e589800514e600fc027846b08d2008c54480dd007a286401580710b8217cc0288a3b018a003c0238e8914b501460028a7301ba002a023c46908d6001453980231512037401e8a19005600fc03885c30c522c4c05d804f00d2072c2e8805506be2c7201ec03d029e296a01ec00716162c5c024800514e6008c54480dd009e03bc2fe8657006e114c58c840308562c3c1be8e3b049e06aa01bc0051d0e29ca011c023162e0014539814314b60364589803f009e11ac23380bb00fa03bc51d85f3018a05942ed800f0446072c0dc85d715960d7c31d8b1c8047051450c400b816a001c585800514e600fc005839d0746380c587400b88d611a46a74007800e11a4232833300462c4c01b8a9f01a6003c0e5800b14b60d741aa803d163a2c3c314814b1e5a187c57a8111156900de0028a730016296c06c800708d2119478280570665008e003846908ca1c8a005c00708d211940058b1d06ba0cca005c00708d21194199846b08ca01741ad835516262c3c0058a9f007a034c3148f2d0c3e067c55a400b808e2b8c0058a3b0cda00da005c04715c600145398023013a18ec57a800b1595008e2358467019e28640118acb044e17bc0dc402387be36cc0138f42800f199c33086690c5e35942fe800700ba0d6c1ae835516262c74587802315c6014452d80550192033c51d8a1908e63cec1118227073a072456540518bfe014202ac00514e611ac233809d0c762bd43248aca80a300145398ef908f609a414b8f2315e9008e003835d163a0d6c0238b12800f001c54f86610bfe0014539805914b6014405e80bf01e601545718b1315962a240bc802315e9014602c8a5b006219a40028a73007e013c02f81cb00a22b8c0ed81d515ea201c55a4051800a29cc01f804f0cd200c402f81cb01562c4c02886411475014633285e10cc219ac018805b161e014406680f11431016e234846707460d1a02cc6690bfa0014539804f1d21015605b8149143101463348667000a29cc01f804f08ce119430b81cb00be02d40608a3b15c61ce4394804b03d22c745658af500aa2ad201ec00514e6119c1ad835d06aa2c4c58e8b0f01a618ec0a58f2d15962bd40e68ab4800f19a42fe800514e6001c7aa8a5a800f1984018800514e600fc2358469029e050c50c8a8900e203742e0400580a2001c0b18a89000a2c2c018846b08d2) (q (ReplayFast.packedGroup 6 0xc0d6802f05a200fc2de8ff71a6e35bc0e8842f010a0a9c416815d023232820aec2d10036016c6d0815282af09546c8412585da208a08cc429104d03462688002805f000c164806280070b2401780d107de019407d85530e6e1144229844f02c23ecc048871900061c4428840d1859200bc07e812f00c2117422d871d0352034207ec06501f6154c0978fd1006200a480480fd01221c6400181a91f9903f60b0815f031e1caa014c0fb07e20fcc1318028806700cc716402f85a2006c16682d1104a055c09185570a7e0b34168802f059205744738f9f1ce202541f08ffb04ee046409288e91ba206dc0cd80fd086a1e041968c69034a1b842c58f5b1b1d05760ab81230a7e0b34168802f1a9223aa0abc2cd05a200bc0a288eb104a062c01a88e90f1e05720a2c53f00350426180805481ab0f7445340d3859a07dc0d784e909b2192c00940bd839e1b7416784c119b633da015c0b913ca00ac4ba8163017a006c290893e817b02e44f280d3005625d40b180d5118e055c26c84dd017903560158975017227940b1829313ae121c49f40d3805625d416681628017110406a83dd0046003400540bd93ae33f41dd40b98b7a00ac4ba8163059a001c16d802b12ea058c16680b9085e33c44ee887b1d3a231c49f815308f902e643d8445054e054c651402b90f6063c0948fed003602e44f28163017a231c17784e9127e0adc01581b30492173c1dd40bd8d8221ea05cc05505fa21ea040c2fb00a901f6254820680ab01542de87bd0b0214d2039c83d1902213202ac5bd00aa1114106818f08c6233c26b8f7300e31b6c0c240559f8614ec2de8d7d087a350c106807100e604241a8807d197232fc6228c09021e02e46798d1918d6034c040842907c232ec02a860e817301cc2de807d188a3f0c6be84ef021230240878cbf041a350c1a88cb9087a14ec0388001009e02f40c68619010231ac0e181c718ba019c661408181a610a441c8815036a218203ecfc30a760c42039c5bd08a635f2038c84f10ea220c40d886b107e0d441a182f1197100fe29d82fd0b7a16b40388109007e15ac03982a700460d4444d817680e314ec17d808102ca0bf42d685bd00fa0514153889b170e01c46518bbd0d56117464f40818a6237c2039c2d500e500fe01f82fb0a7500fe2c0856b0b7a07bc2d682fd0b5602e41e3808106a608440c188c30b36075416b82d1007e2282108c5bd03de16b417e80b90b0216ac2b58081078e0d4c1088213176631b463983a710d1084e43c81b5107908460e38d19203d02e62c0856b0b7a07bc2d682fd0b5616fc1e680b883df3fdc0f785bd1a460a9c0a98c96841b16f433a41ef90320bac41e41d58a620b5c70a85a9000d00be01788ec81bf155c36986df1c160f02058c9270776259c058896303aa25ac06f854503de04f44b0820988663892058c9670162037c29f81d512d60a1c2508e5909521e32058c8e701be14fc0f781d512d613c41ee802b0492143480084a10161081e276854f09063494762901083df07544b5895d09ce037c4b3853f01390756424815d82ba11244b0415d888a0eec2de818b19e225743c6843106860d446674143871e040608084d1122d04060a18101071e06b44d684dd05a2151c2c786d30dae18f432e894b02a30a5c139831d033609240ae4143871e0b8c6a88888809309647ef400981f605440a1845d08be00240c781d500da063c229804902560c22036c4ef00d9002622f800881a3088470b89ed01a1016677a805883db3bd4628405b9dea016a091cef5024507ae77a891e83d33bd41d041e59dea1e9a0f1cef50f45078677a87b683bf3bd47d341db9dea23320ebcef50fd1075677a869283a73bd43ab41cd9dea23120e4cef51f4106e677a89c283633bd44ff41a19dea24aa0cfcef51149066677a887c83073bd4464417b9dea26f20b9cef510e105be77a890882db3bd440f416b9dea21120b4cef51395058e77a89e282ab3bd44c7414f9dea25da0a5cef511e504fe77a888682773bd44ad41379dea215a093cef51125048677a8a00823f3bd44ab411d9dea234208acef5140d044e77a88d482233bd44f3410b9dea2812081cef5139d040677a89f881ff3bd447140f39dea20ca078cef5121903be77a891481db3bd448e40e19dea219206fcef512d1037677a888e81b7099c00b40d98cde055206bc13d110903562de8ecc81a73bd47d540cf8b7a001a065c1970e65032677a8d950f45031677a889881870ba442440c1832e004a05dc57919ca38742ec40b38166216205cc3dd0c063732006c4630fda003442940b380ea211a058ce590f1902ae14f87f88153339c2d140a599822212051cef5112902862a78017066e3b94007409d85da0a741ca4099859a14fc2be84b71a2e0f0204bc1271f8901f616a814303a5004e49e8ef512a2210403e844512a6110c49c84e7087e250c09d8931035a004c494839911bd01f604b8943108201f44a9818b1c4e00d44a789390a4a24c42188da10b72254203ec07d086621040c7894f1b4224c46c480991ce224e204cc56109ce34bc32f86df06861a6c4a686c509da12840d340978cb22102045c5bd09de10f409e85971e5216d41bc82bd00bf017c180407d9dea254203bc4bf012a3f6a039c0fb00e500b6086802c80e7097c695803f00e6144423f82aa80e7) (ReplayFast.packedGroup 6 0x39c431840bb832e235c14f89328173022c0a981c91136062c31883ed016b151c0a240b3816604a40c7800309a2032c15381fd008a04b416b809702ae30d460d80a7176e0acc087810717fd02ce6a8811d05fa044c17181fd02fa37bc0e6864d033d027613280da8117000c0e4404985960122043c00301bd00be017810880e7075c01340638006074a027c4ef009d01762b0856480a3000c1e0404985da21da021c18b0eb50106001857707d210cc6c280bb0dbe1b342a840218042028a01bc19503b6052a018c3dd089e3dcc0c3402f8b7a00ba013c009018900960128027006e088c018806512b20454001899103d6163c1f386d30d9a196c31e8d15008100c601b8223022a000c01289fd0a8a375436986cd0dae18f468a865d0062010600d8115000626444ac8fa5115a3434710827304960122018c037005303ec2a98fff03f2094416d81570062086401481a90e3100de0138115004a264446987991c72006c03289fd1f1a2562013c11509ba13644da82c313f90096268811500060a9c7d281ad00d60b5c4da8101004710a46454021912e000c0158021110a008c14086dd0d9e37544468e0710c613742c7854700ca006a011c02b01ae0086001843300a210a443182c3111a1364738805b080e000c010854900460f042ad8da10d9a33944c58867035a02ca011c021080e152444b85611a02139c4318edd05861514446402189de01542de802300420b8c005853f00060f0436986d70d36197403984311b42009405883e11fd220da012c5bd0016008c01080730862368402a8c81060216f449a8838804716f400580b90862008442a83e90006210c7f38545111a0b0c43184291c46390a010c5bd0049001e2de8006801b14fc00580030b7a22242ab800d00b6139c010852d1c09008626e84d910be021c440400d89e2009c26e846f10bd002e010800b0046003402d813d09ba009e29f80030b1e1b4c34d8041107d0036005802300420034013884f190220fa013c023004b000c003c2d7000d003626e800d09ce009468281bb00c5009627384dd004a139c2ab84dd0a7e3e14426400d80d600340594025886e000c7ac40238016008409f813d004613b40cc8009018a016c69786df0d361b8433d86dd09ce0d8c0f685830aae15e401280dd08ca136c2a086af03ea0ee41bb834b004e409428440278012031469786df0d360f9401385410aae4092013d01f0e521272012c009018a139c7688d1309520f3c1d4833d09321274292848502d63b140bc8235063d008e0cc8009018a016c69786e10d5219ec36e84e706c607b42c18579024e119c0d1878b06860c2c25083cf07560eb442983b906a213cc666816d070a1b1a005c0210016038409f83e106da3fcc2c180370332016c0118e0701b9008e00480c51a5e1b843548fa3024e13b4264857280170084011885f00160f840108025004e016c0e0844d1c062d6c231859b046624b4727402787c237641ed81f11f760334021402586de21d4444855707c2016c69786df0d361b142508fa91db5002e42f83e10a7e13bc02a804f1f620174250877b00060094013808b0ad6002a045c05b10ea156c25086ff0e02220c1a8834309c6123c5e28ccb05420a8c05a835b1b19009e277804f07c2015402e877b00b6000c7d884a1198e2f0c37583a5074622046648cc51da20ec2012c32d0dd60ce444040238046009406c83e106da3fcc4bf832d0006001c10a83e10a221284375868d112100960118867131a00fc41c8c810161008e0118003000e155c29f82d705b6030c0588f89104d008e1f080951fe5008605188850042218c06c83e106da00dc44b802305021b743678dd50d1a2232010c8850042008c0038897014613742c1814700b6009442a81af103a0c1429a402589ce028c16a801b0056090426240238006028a010c0a3001b000c045800680170e4c1cd8481019a1ca2004c5bd001204dc01f8d6f089e01b2004c5bd09de02742208d3707ba002c0118525001a0084012802700121004783409d855e16f402a830109de16042df82a904a2107c0fc8d87048502164138d011059016e0b9886f0a7e016c42d80030b4e1b4c34d8e2d1075016e0b9800307c221bc434855b02e60214439805b201a205c2798935025611442868e0f09420704362869b01bd02161f085bd00d9016e36e86cf0dbe1a6c2ab81730a7e3754813886c808314fc716403b8dae1b9467b403385fe0152017c03f1a6d000e01d8003005e0b24020402f85a2034400d802f0066000c0d68129024a0214413403b8006134402d802f0066000c0d682d1003600ec14d88d711ee10d4712405b805e00cc2ce8003035a0b4416482a5007a006c01d805b013900ee168801b005e00cc00182c91a0200ec46c409d8a7e0a940d688f7086a139c3f784a1002f04b400b403b8a7e340421483cb113e080c414402f806600bc16880d10036237429f803b1206139c04e40179bce06ac19b80f7002e04c47e2403b8066167400182c9007604b40fe858500f600f60fe8265040a06940fd81dd1fd500ee019802f05a2034446e82ed120a000c0d6801b0b3a04b40fe85850592243c72d891102fa12d42788e35008200ec1b88149067600f40df80e9047a127a042c4dd0852083c3f94033800606b401782d1010a0404268801b120207ac01988e4810b)))) (q (q (ReplayFast.packedGroup 6 0x444a040418022245a01fc01113a900f600888f4807700444ed403980220a9c0458ca2805300a400340358022001406a83068067006c1658154805f0e1c011402d8372040c0888431028500a601481b68047008c00280b08047004401189b500ea24da014c2ef0165008e00280290162008c01685210266006a016c0290162235c0118399077500a6011802905b602c428b82e91266155c04c82570db21c82014c0b1004604cc24380651361009e16d865901f9008e2ce800503c9008605a858e802b19640034011800e389c2b585bd03160d440c78035088a118c0088f2b07fa018407d81cb01760a9c010812f0046009c5b78b7b17062e1408786970029009e6018c9b016e043c00a8c98804730fc5fc8c3d187630e45b9840307120eea010c1490085004600384450b7a01540c7846307ca389c2b5818b06a200440ac816102e205d401082a705563b0c2ba804b04f209a40e586d50046009c6158c2917e62f645d182b11859009e36a8027005a00a45d68ba91732043407a402d96da2ddc5bc8359005900a603780ad0112011a013cbdf16ce2e3c0578bdc80471a8c011874f031a1864013818d0c2a187c72b402797ce019c5f2402396d22f845f18bd300ae2e42010c011000e063c0b082db000e16f402a818f002205640ba8171088a118c27780bb0e1a04bc03080530daa079c013818d0c2a2d7c010846117263cdc5cd402196d63cdc5b74011800e11142de818f1c4e062c01a8033004613bc2c08ed5005200440a68021009a03a2010c0210e39004639f815b1bc60042014ca4b0555003e256800e804f2dcc5d380390159008e4c680550b5a00fc27785811e5204f42cb80830892017a010c20b0992058200bc00b001b063c003400589a200147fb8006800b008c05a8017001a155c0358579035a0b5c0018005000e1b046a88129004e063c05d82a700423fac1718c1b09d2232c0ad82571c0a1b7c07586bb09ba18f413a840d11f5008e00b800d0aae008c8068007004f1b040594023802e00342ab86df0d36008c67480fe80471b7c003801705da191405d800d0aae07f416b86c101663fac12b8291036a008c047812f0439008e3608feb0a620b5c0948ead008a1a6c2ab809d00460f1c2768ce901d9008e0e684cb0656380432680ec801b005c16b801b001a001c3608129008a02cc08f8feb1d5a35ec29886df0c8a06f409084ed00fa38041e38e750656023c04e400d816a005c0d680030046009c00386c11fd6003449982570ac601041dd402785ae10a40104023800602d40358017035a26a426e858f0d9a339400386c11c9202ca010c2a70176322a00bc017022a065414f8007022a07f416b8157025a1b04094818f0166025c0ef8feb02763ab412b8531013a02840d8842502163e64276832b078d005e16b802100d6050c21480bb002d00860d68901136a24dc14c82590aba01ac01089ad016a15dc16b82a7000600140038129031e056c60d80eb081a18e2010c1ad136a240416b89370532005e1538003191500361718d5105ed002e0c28006801304a4003c029002e002c0048003001a001c41a400d8052005c00d800b00d600240068023010a209c02d842901ca0f7471f8029002e006c2ab8009016a000c1718f9b0042203c27988231cda3fa2011c1ad0015008601480170036155c00480b50006403427486df1c0a1a6c26c84dd105e409c4134017801600240018007002e208401482a700160024001806b05ae06b40a1802310cd005e00b8029054e20840058009016a000c2bb855700d60b5c0d68005001a322c214883904b20bb401d8f9b02a2102470f4017802e167401040179086002c0048897002e207401384dd035a218a013c2eb001600a400480b50006163c36986d70c7a016200bc0810017005c01e88590016026c0588251009d002e00b803d10b2215400485bd005e213400581351b42009c058403d802e213400b885500da10dc219805b027a00f2036c0090052005c41288550006021c34d851f094201b436e86cf1baa169c4288d0f016101b62ce81671b0900ee004854705da000c01d863f00b319740a84029802e13444268009002e134442a853f0052216441b829d00b2016c09e8209109d0166004801709a2215429f802910b2000c21b84e70fde3d6425084d91fad00f6004800d109d009e1f0806c803b096c2a3800305d2007200bc03d002e009c0048c81014a00aa01ec03d080e16f4005403d8012005c01380031ae601d444b4027804e0024411803d108e0e6441e403d907a009c411800900aa0b8c0c98842804f019401380298012000c16d80ce804f005c0048027007a01d442380d30052204201ec0090006375436688970012000c2088842804f002400180131ae6224200bc009016a002429f854500ca2232004c01701ba01cc0b5803d001213440794009804e158c2bc84f70dba002201ec07303320fa4035813e8013009c17685630d063aec273816d00b611b41b98009004e0bb402c869e802f030403982a501e607f42c2800902d6009c1768563025a00f403d805b09ce355436f869b002e12844b680a281830b5c03940bb811602e44828449113502e604580b9017600d444d408b91363e940e480b50cb2241404580bb1a92054a045cfa50cb224140e480b502a6022c15b84330586030426c8edd09ce) (q (ReplayFast.packedGroup 5 0x115400e8f2b04d20a9c396811a803b11541ee826901760a9c008800703020aa400280551daa30745c08c011dde30da005c00b000e1b6c0184011802a009401084a1003a017c008817b09ce02ac015401d804a1284001803307ca00ac00e84a9006e1b0c36785a704aa02440e28022806f147c03a896c803b0094019802b032201a425884ed0b7e1284228809f003a136401d4033804a00ac0108033009e063c2178025006e007614f80030942147c032801d0d86008c36783e11b12375428281ad012a07144b840378282003c01d8f6d009500ce0018025094200dc015829f0066027c26c82c3007500de0018547004a128401184dd0b1e1b4c366869b082a00ac100851f0a36352c01f4025804209a4012801500720114027803708c6141c7918bf0806f008401b80150072013c0228023004a09a40c88f23001e328c1a8805b053e333c02481e902d101262a384dd1b3e000c03980611db900e61348025031e00e479188a7000a010e0978047023500e601282690086113c01c4043804200dc00a8023094200440218058806f0f8401284bf025e1fb2012c0370942008c00a80270a8e00942b08d49000a0122012c015004e008c25080250087156c1004037835a001c32c802704d200dc03380250a0a140c25080950736071419686eb00d500de01b80070cb2009c28285030042128413480950b4a0e6c0e282c9065a1bac05d801300ae00cc2908984806f140c26a84be8043008402180228043008425080370a8e01742148ff108261b4c122802480bb008401b84a1000a04f4039856100930e64100897c8043008401bc13d004e00da010c0211ce2008a021c00706de3ff404984f1088636a4007891a80431284015800304d202ec26e802100ca1b4c34d8e79008500de0bf8006806714fc11b87ef0d8612cc76b402780be009c05d800500ba01bc01b807b00f2158c72682590dbe19147208dbb00fa05540198049022e02a4087863680fb017c01b8079205a393203cc05f023e01e40d0407b80be10cc02f802b00f2053a013c007031e0b6c6818129004d01d62ac804a80cb14fc0ec85a680c3139c27089be80bf001402f4051800a018400a805080c303ec16d8061025e06a47ba827d149607cc0d3405185b603f2013c45b004d00b636784dd00a203e421480151baa008403289ea802300440164037802200da012c011004901ce008814280df0044064406d8022059a035c011099d019e008812280bf00440f1405d8022078202dc01100b90166008869c80af004425540558022159a029c01100e9013e00881c0809b0044472404b80222782023c01106050116008844c8087) (ReplayFast.packedGroup 4 0xcb43ff88ef1ae6004a004c051016a0054004800700a2006c00180b5025e005c27883dd0a1a02e42508064802f001c680800300a223a46b988d88023025410d400b807a014c0264009800e0104476819d11b9001e002800b00220e0c13480bb054e00240058055191e004464a835f1922001c64b8459186e02fc00b837d012a0f5c5c0867f16be023200bc269054e02ec02a80091922325c003842f004600540138003085200b403986dd017a38dc0ff4007800e0026002800b00220e0c0234007801609a405d82a70022007400b8009101600ac003818f025201546488c93191e2ee401086ab029a0c4a004c017004a00740048007031e061400f8585058e14ac29880e68013005c00e8009003f002c13480bb054e004400f8ed500aa1e446488c8f005e2e0200fc00b00220e0a00bc01d0016004401880c7002e0e0c80340178016007401880c70022005c00f8383014d007e0c78070802f2d5c00f8105002d00c60158007031e038c0c44025803a002c13480110d4a01fc012800900573af4003402580fe135426684d304160084036818f119d008605d82a71926323c5dc8c89074a018a00ec4f10016004409c400b801a002c13482a70022116c00381290552010a005c45b000a002c00882a9008d002e006801d08b60044154800a803b))) (q (ReplayFast.packedGroup 2 0xc013800d025e0014791811b001205fc01a4009800e014400a800301de017c219801b0aae009c097800d000a3c8c08d82e30b461b8435484a102de1afc07685bf001d001600a8003025e009c2854003800e000c028801b000a002a001c005000e014405a8003025e002401183e10586025403b839b0336) (q (ReplayFast.packedGroup 1 0x440038051000603c4003801500a2000c077802306ca04bc013800100be001426f84f309e213b46e28029033e05bc07686e10cf60062002c01500a2) (ReplayFast.packedGroup 0 0x540978003004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21006 : (runProg 6 (evenMask 217) (s21006,get4 s21006 0) p21006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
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
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h106 h108 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21006 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4724 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R Z5866 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7239,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3424⟩,⟨⟨(R u65 Z214 65),(R Z5030 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1337,Z6226,Z1337,Z1337⟩,⟨Z2602,(R Z7682 u110 110),Z2602,Z2602⟩,Z3691⟩,⟨⟨(R Z515 u15 15),Z5362,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6522,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u120 Z2895 120),(R Z4091 u15 15)⟩,⟨⟨Z752,Z5565,Z752,Z752⟩,⟨Z1935,Z6830,Z1935,Z1935⟩,(R u121 (R u117 Z3142 117) 121),Z4376⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4936 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z6002,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z2344 u110 110),(R Z7369 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3491⟩,⟨⟨Z327,(R Z5199 u107 107),Z327,Z327⟩,⟨(R u32 Z1412 32),Z6310,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2666,(R (R Z7729 u64 64) u110 110),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5415 u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6566 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u57 Z2928 57),(R Z4218 u107 107)⟩,⟨⟨Z888,(R (R Z5677 u107 107) u124 124),Z888,Z888⟩,⟨Z1982,(R Z6931 u64 64),Z1982,Z1982⟩,(R Z3233 u64 64),Z4484⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4960 u15 15) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1177,Z6074,Z1177,Z1177⟩,⟨(R u112 Z2435 112),(R Z7443 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨(R u4 Z353 4),(R Z5249 u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1496,Z6390,Z1496,Z1496⟩,⟨(R u53 Z2729 53),(R Z7795 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩,⟨⟨Z651,(R (R Z5480 u91 91) u107 107),Z651,Z651⟩,⟨Z1771,(R Z6649 u64 64),Z1771,Z1771⟩,(R u57 Z2948 57),Z4260⟩,⟨⟨(R Z964 u91 91),(R Z5729 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2022,(R Z7008 u64 64),Z2022,Z2022⟩,Z3317,Z4552⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4997 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),Z6142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2500 112),(R Z7566 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3632⟩,⟨⟨(R u65 Z418 65),(R (R Z5324 u91 91) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6450,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R u53 Z2817 53),Z3884⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5524,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,(R u57 Z3011 57),(R Z4316 u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z5810 u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z7082,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3375,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4730,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1103 86),Z5954,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2296,(R Z7264 u64 64),Z2296,Z2296⟩,Z3430⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z5035 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1347,Z6253,Z1347,Z1347⟩,⟨(R Z2611 u118 118),Z7688,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3719⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5371,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6534,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 (R Z2906 u118 118) 120),(R (R Z4112 u15 15) u124 124)⟩,⟨⟨Z756,(R Z5578 u124 124),Z756,Z756⟩,⟨Z1942,(R Z6847 u64 64),Z1942,Z1942⟩,Z3177,Z4398⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4941 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R Z6026 u64 64),Z1137,Z1137⟩,⟨Z2356,Z7404,Z2356,Z2356⟩,Z3500⟩,⟨⟨Z332,(R Z5208 u91 91),Z332,Z332⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z6334 u110 110),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨(R u120 Z2693 120),(R Z7747 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3789⟩,⟨⟨(R u78 Z628 78),(R Z5425 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1692 65),Z6594,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2933 121),Z4233⟩,⟨⟨(R u86 Z901 86),(R Z5684 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1998,Z6939,Z1998,Z1998⟩,Z3244,Z4496⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4967 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z6098 u64 64),Z1182,Z1182⟩,⟨Z2443,(R Z7473 u64 64),Z2443,Z2443⟩,Z3579⟩,⟨⟨(R u68 Z367 68),(R Z5283 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1500,Z6406,Z1500,Z1500⟩,⟨(R u117 Z2742 117),(R Z7816 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3866⟩,⟨⟨(R u78 Z683 78),(R Z5486 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1789,Z6662,Z1789,Z1789⟩,(R u57 Z2955 57),Z4290⟩,⟨⟨(R Z969 u91 91),Z5746,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2027,(R Z7026 u64 64),Z2027,Z2027⟩,Z3331,(R (R Z4612 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5003 u15 15) u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,Z6170,Z1288,Z1288⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7602,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3641⟩,⟨⟨Z436,Z5329,Z436,Z436⟩,⟨(R u32 Z1557 32),(R Z6478 u110 110),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2821 53),Z3950⟩,⟨⟨Z736,Z5530,Z736,Z736⟩,⟨(R u117 Z1900 117),Z6734,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3015 57),(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u68 Z1008 68),Z5823,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R Z7117 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4922 u15 15) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1113 86),Z5970,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2308,(R Z7282 u64 64),Z2308,Z2308⟩,Z3446⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z5046 u15 15),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1363,Z6266,Z1363,Z1363⟩,⟨Z2635,(R Z7701 u110 110),Z2635,Z2635⟩,Z3739⟩,⟨⟨(R u4 Z554 4),Z5392,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1612 32),Z6542,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u120 (R Z2911 u118 118) 120),Z4190⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5585 u124 124),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,(R Z3182 u64 64),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4949 u15 15) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,Z6042,Z1157,Z1157⟩,⟨Z2412,Z7423,Z2412,Z2412⟩,Z3540⟩,⟨⟨(R u4 Z339 4),Z5223,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1450,Z6350,Z1450,Z1450⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7767 u64 64),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3806⟩,⟨⟨(R u78 Z633 78),(R Z5448 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1735,(R Z6614 u110 110),Z1735,Z1735⟩,(R u121 Z2938 121),(R Z4244 u124 124)⟩,⟨⟨Z917,(R Z5695 u124 124),Z917,Z917⟩,⟨Z2008,(R Z6958 u64 64),Z2008,Z2008⟩,Z3259,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4973 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z6110,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z7487 u64 64),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3594⟩,⟨⟨(R u68 Z377 68),(R Z5310 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1513 32),Z6418,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2748 117),(R Z7832 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3875⟩,⟨⟨(R u78 Z690 78),(R Z5497 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6694 u110 110),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2981 121),Z4296⟩,⟨⟨(R u4 Z978 4),(R (R Z5793 u107 107) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2052 u48 48),Z7038,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3351,Z4628⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5010 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1305,Z6190,Z1305,Z1305⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨(R Z464 u42 42),(R Z5337 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1564,(R Z6491 u64 64),Z1564,Z1564⟩,(R u120 (R u117 Z2835 117) 120),(R Z4060 u15 15)⟩,⟨⟨Z743,(R Z5553 u107 107),Z743,Z743⟩,⟨(R u117 Z1909 117),Z6781,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4360 u91 91) u124 124)⟩,⟨⟨(R u68 Z1015 68),Z5830,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7160,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3390,(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4928 u15 15) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5989,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2320,(R Z7342 u64 64),Z2320,Z2320⟩,Z3472⟩,⟨⟨(R Z302 u15 15),(R Z5056 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1398,Z6298,Z1398,Z1398⟩,⟨Z2660,(R Z7711 u64 64),Z2660,Z2660⟩,Z3754⟩,⟨⟨Z599,(R Z5405 u124 124),Z599,Z599⟩,⟨(R u32 Z1620 32),Z6557,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 Z2918 57),Z4206⟩,⟨⟨Z859,Z5658,Z859,Z859⟩,⟨(R (R Z1975 u110 110) u118 118),Z6902,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z3207 u110 110),Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4954 u15 15) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,Z6058,Z1163,Z1163⟩,⟨(R (R Z2425 u15 15) u48 48),Z7436,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3563⟩,⟨⟨(R u4 Z346 4),Z5229,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1471,Z6366,Z1471,Z1471⟩,⟨(R u53 Z2724 53),(R Z7781 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3835⟩,⟨⟨Z638,(R Z5458 u91 91),Z638,Z638⟩,⟨(R u106 Z1755 106),Z6630,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u121 Z2944 121),Z4252⟩,⟨⟨Z940,(R Z5719 u107 107),Z940,Z940⟩,⟨Z2014,Z6983,Z2014,Z2014⟩,(R u120 Z3292 120),Z4536⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4978 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1239 57),Z6126,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2490 112),(R Z7527 u110 110),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3614⟩,⟨⟨(R u1 Z389 1),(R Z5316 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u78 Z1536 78),Z6438,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2758 53),(R Z7852 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3880⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5507 u91 91) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1828 4),(R Z6706 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z3001 57),Z4308⟩,⟨⟨(R u4 Z986 4),(R Z5805 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u112 Z2058 112),Z7068,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3357,Z4642⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5024 u15 15) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,Z6206,Z1325,Z1325⟩,⟨Z2577,(R Z7659 u64 64),Z2577,Z2577⟩,Z3675⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5354 u107 107),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1593,Z6498,Z1593,Z1593⟩,(R u117 Z2845 117),(R Z4080 u15 15)⟩,⟨⟨Z747,Z5560,Z747,Z747⟩,⟨(R u117 Z1917 117),Z6791,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4366 u91 91)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z5837,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7191,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3417,Z4705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4726 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R Z5867 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2207,(R Z7247 u64 64),Z2207,Z2207⟩,Z3425⟩,⟨⟨(R u65 Z218 65),(R Z5031 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1338,Z6238,Z1338,Z1338⟩,⟨(R Z2607 u118 118),(R (R Z7684 u64 64) u110 110),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3692⟩,⟨⟨Z517,Z5365,Z517,Z517⟩,⟨(R (R Z1601 u91 91) u96 96),Z6526,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u120 Z2902 120),(R Z4092 u15 15)⟩,⟨⟨Z753,Z5572,Z753,Z753⟩,⟨Z1937,Z6831,Z1937,Z1937⟩,(R u121 (R u117 Z3148 117) 121),Z4380⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4937 u15 15) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6006,Z1129,Z1129⟩,⟨(R Z2345 u110 110),(R Z7382 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3493⟩,⟨⟨Z328,(R Z5205 u124 124),Z328,Z328⟩,⟨(R u32 Z1413 32),Z6318,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2668,(R Z7731 u64 64),Z2668,Z2668⟩,Z3784⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5416 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1659,(R Z6568 u64 64),Z1659,Z1659⟩,(R u57 Z2929 57),Z4222⟩,⟨⟨(R u86 Z895 86),(R Z5678 u107 107),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1984,Z6932,Z1984,Z1984⟩,(R Z3234 u64 64),Z4490⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1178,Z6078,Z1178,Z1178⟩,⟨(R u112 Z2436 112),(R Z7452 u64 64),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3574⟩,⟨⟨(R u68 Z361 68),(R Z5259 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1497,Z6394,Z1497,Z1497⟩,⟨(R u53 Z2732 53),(R Z7796 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩,⟨⟨(R u78 Z679 78),(R Z5482 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1782,(R Z6650 u64 64),Z1782,Z1782⟩,(R u57 Z2950 57),Z4266⟩,⟨⟨Z966,Z5730,Z966,Z966⟩,⟨Z2024,(R Z7015 u64 64),Z2024,Z2024⟩,Z3319,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4999 u15 15) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),Z6146,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7577 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3633⟩,⟨⟨(R u65 Z424 65),(R Z5325 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6453,Z1553,Z1553⟩,(R u53 Z2818 53),Z3885⟩,⟨⟨Z732,Z5526,Z732,Z732⟩,⟨(R u53 Z1874 53),Z6719,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3012 57),(R Z4322 u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5814 u107 107) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2071 112),Z7083,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3376,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4731,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1104 86),Z5958,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2299,Z7275,Z2299,Z2299⟩,Z3441⟩,⟨⟨(R Z250 u14 14),(R Z5042 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z6254,Z1349,Z1349⟩,⟨Z2613,(R Z7693 u110 110),Z2613,Z2613⟩,Z3721⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5387 u107 107) u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u32 Z1608 32),Z6537,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u120 (R Z2907 u118 118) 120),(R Z4116 u15 15)⟩,⟨⟨Z758,Z5579,Z758,Z758⟩,⟨Z1945,(R Z6855 u64 64),Z1945,Z1945⟩,Z3178,Z4400⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4943 u15 15) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1141,Z6030,Z1141,Z1141⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7408,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3501⟩,⟨⟨Z333,(R Z5217 u91 91),Z333,Z333⟩,⟨(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),Z6338,(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2696,(R Z7753 u64 64),Z2696,Z2696⟩,Z3792⟩,⟨⟨(R u78 Z629 78),(R Z5429 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1698 65),(R Z6598 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2934 121),Z4234⟩,⟨⟨(R u86 Z903 86),Z5685,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2003,Z6943,Z2003,Z2003⟩,Z3255,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4968 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z6100 u64 64),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2447,Z7476,Z2447,Z2447⟩,Z3589⟩,⟨⟨(R u68 Z371 68),Z5290,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1501 32),Z6409,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u117 Z2744 117),(R Z7822 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3868⟩,⟨⟨(R u78 Z684 78),(R Z5487 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6666,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 (R u106 Z2978 106) 121),Z4291⟩,⟨⟨Z970,(R Z5750 u124 124),Z970,Z970⟩,⟨Z2028,(R (R Z7033 u64 64) u110 110),Z2028,Z2028⟩,Z3337,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z5004 u15 15),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1299,Z6174,Z1299,Z1299⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7604 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3642⟩,⟨⟨Z440,(R Z5331 u107 107),Z440,Z440⟩,⟨(R u32 Z1558 32),Z6486,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u53 Z2822 53),Z3954⟩,⟨⟨Z737,Z5531,Z737,Z737⟩,⟨(R u117 Z1903 117),Z6737,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3036 121),(R Z4340 u91 91)⟩,⟨⟨(R u68 Z1010 68),(R Z5825 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2097 57),(R Z7136 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3385,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4923 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1114 86),Z5974,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2316,(R (R Z7289 u64 64) u110 110),Z2316,Z2316⟩,Z3469⟩,⟨⟨(R u78 Z269 78),(R Z5049 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1364,Z6270,Z1364,Z1364⟩,⟨Z2639,Z7702,Z2639,Z2639⟩,Z3745⟩,⟨⟨(R u4 Z557 4),(R Z5394 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1614 32),Z6545,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2914 57),Z4192⟩,⟨⟨(R u1 Z814 1),Z5586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6890,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3183,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4950 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,Z6046,Z1158,Z1158⟩,⟨Z2413,(R Z7433 u64 64),Z2413,Z2413⟩,Z3543⟩,⟨⟨(R u4 Z340 4),Z5224,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1455,Z6358,Z1455,Z1455⟩,⟨(R u53 Z2721 53),(R Z7768 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩,⟨⟨(R u78 Z634 78),(R (R Z5451 u91 91) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1736 u42 42),Z6618,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2941 121),Z4246⟩,⟨⟨Z922,(R Z5705 u124 124),Z922,Z922⟩,⟨Z2010,(R Z6970 u64 64),Z2010,Z2010⟩,Z3260,Z4524⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4974 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z6114,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7500 u64 64),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3595⟩,⟨⟨(R u68 Z378 68),(R Z5311 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u86 Z1531 86),Z6422,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u117 Z2750 117),(R Z7841 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3876⟩,⟨⟨(R u78 Z692 78),(R Z5498 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1817 u107 107),(R (R Z6698 u64 64) u110 110),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4302 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z5794 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2053 u56 56),Z7039,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3352,Z4629⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5011 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1310,Z6193,Z1310,Z1310⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7631 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3649⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5338,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1566,(R Z6492 u64 64),Z1566,Z1566⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4064 u15 15) u91 91)⟩,⟨⟨Z744,(R Z5554 u107 107),Z744,Z744⟩,⟨(R u117 Z1911 117),Z6782,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3077 u44 44) u64 64),(R Z4362 u91 91)⟩,⟨⟨(R u68 Z1016 68),Z5831,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7188,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3412,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4929 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5990,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2321,Z7343,Z2321,Z2321⟩,Z3475⟩,⟨⟨(R Z303 u15 15),(R Z5193 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1400 32),Z6302,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2661,(R Z7717 u64 64),Z2661,Z2661⟩,Z3756⟩,⟨⟨Z619,(R Z5409 u124 124),Z619,Z619⟩,⟨(R u32 Z1623 32),Z6558,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z2921 57),Z4208⟩,⟨⟨Z864,(R Z5660 u124 124),Z864,Z864⟩,⟨(R (R Z1976 u110 110) u118 118),Z6906,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3209 u110 110) u118 118),Z4420⟩⟩,⟨⟨⟨Z88,(R (R Z4955 u15 15) u91 91),Z88,Z88⟩,⟨Z1164,Z6061,Z1164,Z1164⟩,⟨(R u112 Z2429 112),Z7437,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3564⟩,⟨⟨(R u4 Z347 4),(R Z5232 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1473,Z6374,Z1473,Z1473⟩,⟨(R u53 Z2725 53),(R Z7786 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3837⟩,⟨⟨Z639,(R (R Z5461 u91 91) u124 124),Z639,Z639⟩,⟨(R Z1761 u100 100),(R Z6638 u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2945 121),(R Z4254 u91 91)⟩,⟨⟨Z941,(R (R Z5722 u107 107) u124 124),Z941,Z941⟩,⟨Z2016,Z6989,Z2016,Z2016⟩,(R u112 Z3293 112),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4991 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),Z6129,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7530 u64 64),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R (R Z5318 u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6442,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R u53 Z2759 53),Z3881⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5508 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1831 4),(R Z6708 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3002 57),Z4310⟩,⟨⟨(R u4 Z987 4),(R Z5806 u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u120 Z2059 120),Z7071,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3359,Z4644⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5026 u15 15) u107 107) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z6210,Z1328,Z1328⟩,⟨Z2581,(R Z7666 u64 64),Z2581,Z2581⟩,Z3684⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5355,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1594,Z6506,Z1594,Z1594⟩,(R u117 Z2846 117),(R (R Z4086 u15 15) u107 107)⟩,⟨⟨Z748,Z5561,Z748,Z748⟩,⟨Z1919,Z6818,Z1919,Z1919⟩,(R u57 (R u53 Z3122 53) 57),(R Z4367 u91 91)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z5856,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7226 u64 64),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3418,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4728 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),Z5868,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2210 u44 44),(R Z7256 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427⟩,⟨⟨(R u65 Z219 65),(R (R Z5033 u15 15) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1339,Z6242,Z1339,Z1339⟩,⟨(R Z2608 u118 118),(R Z7686 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3696⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5368,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6530 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u120 Z2903 120),(R Z4098 u15 15)⟩,⟨⟨Z754,(R Z5574 u124 124),Z754,Z754⟩,⟨Z1938,Z6832,Z1938,Z1938⟩,(R u121 (R u117 Z3149 117) 121),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4938 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z6018,Z1134,Z1134⟩,⟨(R Z2346 u110 110),(R Z7387 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3495⟩,⟨⟨Z329,Z5206,Z329,Z329⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z6322,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨Z2674,(R Z7732 u64 64),Z2674,Z2674⟩,Z3786⟩,⟨⟨(R u78 Z626 78),Z5417,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1663 1),Z6578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2930 121),Z4224⟩,⟨⟨(R u86 Z897 86),(R Z5679 u107 107),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1986,Z6934,Z1986,Z1986⟩,(R Z3235 u64 64),Z4492⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4964 u15 15) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1179,(R Z6086 u110 110),Z1179,Z1179⟩,⟨(R u112 Z2437 112),(R Z7460 u64 64),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3575⟩,⟨⟨(R u68 Z365 68),Z5266,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1498,(R Z6398 u64 64),Z1498,Z1498⟩,⟨(R u53 Z2735 53),(R Z7802 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩,⟨⟨(R u78 Z680 78),(R Z5483 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1787,(R Z6652 u64 64),Z1787,Z1787⟩,(R u57 Z2951 57),Z4272⟩,⟨⟨(R Z967 u91 91),(R Z5740 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2025,(R Z7021 u64 64),Z2025,Z2025⟩,Z3323,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5000 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),Z6158,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7593 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3635⟩,⟨⟨(R u65 Z427 65),(R Z5326 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1554 32),Z6454,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2819 53),Z3886⟩,⟨⟨Z733,Z5527,Z733,Z733⟩,⟨(R u53 Z1879 53),(R Z6730 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3013 57),(R Z4324 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5815 u107 107) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7100,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3380,(R Z4682 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1105 86),Z5962,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2302,(R Z7277 u64 64),Z2302,Z2302⟩,Z3443⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z5044 u15 15) u124 124),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1355,Z6258,Z1355,Z1355⟩,⟨Z2623,(R Z7696 u64 64),Z2623,Z2623⟩,Z3733⟩,⟨⟨(R u4 Z548 4),(R Z5388 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1609 32),Z6538,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u120 (R Z2908 u118 118) 120),(R Z4118 u15 15)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5580,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1949,(R Z6868 u64 64),Z1949,Z1949⟩,(R Z3179 u64 64),Z4402⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4944 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,Z6034,Z1146,Z1146⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7409,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3503⟩,⟨⟨Z334,(R (R Z5219 u91 91) u124 124),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6342,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u120 Z2699 120),(R Z7758 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3799⟩,⟨⟨(R u78 Z631 78),(R Z5430 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,(R u121 Z2936 121),Z4236⟩,⟨⟨(R u86 Z908 86),Z5686,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2005,Z6944,Z2005,Z2005⟩,Z3256,Z4508⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4970 u15 15) u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1209 86),Z6102,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2453 u107 107),(R Z7478 u64 64),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3591⟩,⟨⟨(R u68 Z372 68),Z5298,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1504 32),Z6410,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z2745 117),(R (R Z7829 u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3873⟩,⟨⟨(R u78 Z686 78),(R Z5494 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1814 u100 100),(R Z6670 u64 64),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2979 121),Z4293⟩,⟨⟨(R u4 Z973 4),(R Z5751 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2029,(R Z7035 u64 64),Z2029,Z2029⟩,Z3339,(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z175,(R Z5006 u15 15),Z175,Z175⟩,⟨Z1300,Z6178,Z1300,Z1300⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7617 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3644⟩,⟨⟨(R Z461 u14 14),Z5332,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1560 32),(R Z6489 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u120 (R u117 Z2833 117) 120),Z3970⟩,⟨⟨Z738,Z5537,Z738,Z738⟩,⟨(R u117 Z1905 117),Z6749,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3073 u44 44) u64 64),(R Z4349 u91 91)⟩,⟨⟨(R u68 Z1012 68),Z5826,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2099 57),(R Z7144 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4925 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1116 86),Z5978,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2318,(R Z7292 u64 64),Z2318,Z2318⟩,Z3470⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z5054 u15 15) u124 124),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1394,Z6282,Z1394,Z1394⟩,⟨Z2649,Z7703,Z2649,Z2649⟩,Z3749⟩,⟨⟨(R u4 Z560 4),Z5395,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1617 32),Z6546,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2916 57),Z4198⟩,⟨⟨(R u1 Z823 1),Z5655,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u118 118),Z6898,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3205 u110 110) u118 118),Z4414⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4951 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,Z6050,Z1160,Z1160⟩,⟨Z2415,Z7434,Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u4 Z341 4),(R Z5226 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1469,Z6361,Z1469,Z1469⟩,⟨(R u53 Z2722 53),(R Z7775 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩,⟨⟨(R u78 Z635 78),(R Z5452 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1744,Z6622,Z1744,Z1744⟩,(R u121 Z2942 121),Z4248⟩,⟨⟨Z935,(R Z5706 u124 124),Z935,Z935⟩,⟨Z2012,(R Z6981 u64 64),Z2012,Z2012⟩,Z3261,Z4532⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4976 u15 15) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z6118,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u112 Z2488 112),(R Z7511 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3596⟩,⟨⟨(R u68 Z379 68),Z5312,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1532 78),Z6426,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2751 117),(R Z7842 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3877⟩,⟨⟨(R u78 Z695 78),(R Z5502 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1822 4),Z6702,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2999,(R Z4304 u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z5795 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7042,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3353,Z4632⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5021 u15 15) u107 107),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1311,Z6194,Z1311,Z1311⟩,⟨Z2560,(R Z7642 u64 64),Z2560,Z2560⟩,Z3651⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5339,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1568,Z6493,Z1568,Z1568⟩,(R u117 Z2843 117),(R Z4068 u15 15)⟩,⟨⟨Z745,(R (R Z5556 u107 107) u124 124),Z745,Z745⟩,⟨(R u117 Z1913 117),Z6784,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R Z3078 u44 44) u64 64),(R Z4364 u91 91)⟩,⟨⟨Z1023,(R Z5835 u124 124),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z7189,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4934 u15 15) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5994,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z2334,Z7344,Z2334,Z2334⟩,Z3488⟩,⟨⟨(R Z306 u15 15),Z5194,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1401 32),Z6306,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2662,Z7720,Z2662,Z2662⟩,Z3776⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5410,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6561,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u57 Z2922 57),Z4210⟩,⟨⟨(R Z885 u22 22),(R Z5674 u107 107),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1977,Z6914,Z1977,Z1977⟩,Z3211,Z4472⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4957 u15 15) u91 91) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,Z6062,Z1165,Z1165⟩,⟨(R u112 Z2430 112),(R Z7440 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3566⟩,⟨⟨(R u4 Z351 4),Z5233,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1476,Z6378,Z1476,Z1476⟩,⟨(R u53 Z2726 53),(R Z7791 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3841⟩,⟨⟨Z640,(R (R Z5475 u91 91) u107 107),Z640,Z640⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,Z2946,(R Z4256 u91 91)⟩,⟨⟨Z942,(R Z5723 u107 107),Z942,Z942⟩,⟨Z2018,(R Z6991 u64 64),Z2018,Z2018⟩,(R u120 (R u112 Z3298 112) 120),Z4546⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4993 u15 15) u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1248 57),Z6130,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z7538 u64 64),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R Z5319 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u86 Z1544 86),(R Z6446 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u53 Z2761 53),Z3882⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5521,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1834 4),(R Z6710 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3003 57),Z4312⟩,⟨⟨(R u4 Z989 4),(R (R Z5808 u107 107) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7075,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3372,Z4648⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5027 u15 15) u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1335,(R Z6218 u110 110),Z1335,Z1335⟩,⟨Z2582,(R Z7672 u64 64),Z2582,Z2582⟩,Z3689⟩,⟨⟨Z493,Z5357,Z493,Z493⟩,⟨Z1595,Z6510,Z1595,Z1595⟩,(R u117 Z2847 117),(R (R Z4088 u15 15) u107 107)⟩,⟨⟨Z749,(R Z5563 u124 124),Z749,Z749⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,(R u57 (R u53 Z3123 53) 57),(R Z4368 u91 91)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z5861 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7237 u64 64),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3420,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R Z5872 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2295,(R Z7261 u110 110),Z2295,Z2295⟩,Z3428⟩,⟨⟨Z225,(R Z5034 u15 15),Z225,Z225⟩,⟨Z1340,Z6250,Z1340,Z1340⟩,⟨(R Z2609 u118 118),(R Z7687 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3718⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5370 u124 124),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1603 u96 96),Z6533,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u120 Z2904 120),(R Z4101 u15 15)⟩,⟨⟨Z755,Z5576,Z755,Z755⟩,⟨Z1939,(R Z6838 u64 64),Z1939,Z1939⟩,Z3158,Z4392⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4940 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,Z6022,Z1135,Z1135⟩,⟨Z2347,(R Z7396 u64 64),Z2347,Z2347⟩,Z3498⟩,⟨⟨Z330,Z5207,Z330,Z330⟩,⟨(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),Z6326,(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2690,(R Z7740 u64 64),Z2690,Z2690⟩,Z3787⟩,⟨⟨(R u78 Z627 78),(R Z5419 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1689 65),(R Z6586 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2932 121),Z4230⟩,⟨⟨Z899,Z5681,Z899,Z899⟩,⟨Z1995,Z6935,Z1995,Z1995⟩,Z3237,Z4493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4965 u15 15) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,Z6094,Z1181,Z1181⟩,⟨Z2441,Z7471,Z2441,Z2441⟩,Z3577⟩,⟨⟨(R u68 Z366 68),(R (R Z5282 u107 107) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1499,Z6402,Z1499,Z1499⟩,⟨(R u53 Z2736 53),(R Z7807 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨(R u78 Z681 78),(R (R Z5485 u91 91) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1788,(R Z6658 u110 110),Z1788,Z1788⟩,(R u57 Z2953 57),Z4284⟩,⟨⟨(R Z968 u91 91),Z5742,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2026,Z7024,Z2026,Z2026⟩,Z3327,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5001 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1280 121),Z6162,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3639⟩,⟨⟨(R u65 Z428 65),Z5328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1555 32),Z6470,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2820 53),(R Z3914 u91 91)⟩,⟨⟨Z734,(R Z5529 u124 124),Z734,Z734⟩,⟨(R u53 Z1885 53),Z6733,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3014 57),(R Z4328 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z5816 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2083,Z7105,Z2083,Z2083⟩,Z3382,(R Z4684 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4921 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1110 86),Z5966,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2304,Z7280,Z2304,Z2304⟩,Z3445⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z5045 u15 15),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1358,Z6262,Z1358,Z1358⟩,⟨Z2634,Z7699,Z2634,Z2634⟩,Z3735⟩,⟨⟨(R u4 Z551 4),Z5391,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1611 32),Z6541,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u120 (R Z2909 u118 118) 120),(R Z4120 u15 15)⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5584 u124 124),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,(R Z3180 u64 64),Z4404⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4946 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,Z6038,Z1151,Z1151⟩,⟨Z2401,Z7412,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u4 Z335 4),(R Z5221 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1447,(R Z6346 u64 64),Z1447,Z1447⟩,⟨(R u120 Z2705 120),(R (R Z7765 u64 64) u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3803⟩,⟨⟨(R u78 Z632 78),(R (R Z5445 u91 91) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1734 u42 42),Z6606,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2937 121),(R Z4242 u124 124)⟩,⟨⟨Z914,Z5693,Z914,Z914⟩,⟨Z2007,(R Z6945 u64 64),Z2007,Z2007⟩,Z3258,Z4512⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4971 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1211 86),Z6106,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R (R Z7485 u64 64) u110 110),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3593⟩,⟨⟨(R u68 Z373 68),Z5302,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,Z6414,Z1507,Z1507⟩,⟨(R u117 Z2747 117),(R Z7831 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3874⟩,⟨⟨(R u78 Z689 78),(R (R Z5496 u91 91) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6690 u110 110),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 (R u106 Z2980 106) 121),Z4294⟩,⟨⟨(R u4 Z976 4),Z5752,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,(R Z7036 u64 64),Z2030,Z2030⟩,Z3341,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5009 u15 15) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,Z6182,Z1302,Z1302⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7620,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5334,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1562 32),(R Z6490 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4056 u15 15)⟩,⟨⟨Z741,Z5540,Z741,Z741⟩,⟨(R u117 Z1907 117),Z6753,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3074 u64 64),(R Z4352 u91 91)⟩,⟨⟨(R u68 Z1013 68),Z5827,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7155,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3388,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4926 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),Z5982,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2319,Z7304,Z2319,Z2319⟩,Z3471⟩,⟨⟨Z281,(R (R Z5055 u15 15) u124 124),Z281,Z281⟩,⟨(R u32 Z1395 32),Z6286,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2659,(R Z7704 u64 64),Z2659,Z2659⟩,Z3750⟩,⟨⟨(R u4 Z563 4),Z5396,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1618 32),(R Z6553 u110 110),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 Z2917 57),Z4200⟩,⟨⟨(R u65 Z840 65),Z5657,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6900 u64 64),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z3206 u118 118),Z4416⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4952 u15 15) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,Z6054,Z1161,Z1161⟩,⟨Z2418,Z7435,Z2418,Z2418⟩,Z3548⟩,⟨⟨(R u4 Z345 4),Z5227,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1470,Z6362,Z1470,Z1470⟩,⟨(R u53 Z2723 53),(R Z7778 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3833⟩,⟨⟨Z637,(R Z5453 u91 91),Z637,Z637⟩,⟨(R u106 Z1746 106),(R Z6626 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2943 121),Z4250⟩,⟨⟨Z938,Z5707,Z938,Z938⟩,⟨Z2013,Z6982,Z2013,Z2013⟩,Z3263,Z4533⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4977 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1235,Z6122,Z1235,Z1235⟩,⟨(R u112 Z2489 112),(R Z7521 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3613⟩,⟨⟨Z387,(R Z5315 u91 91),Z387,Z387⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6434 u110 110),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R (R u117 Z2752 117) u118 118),(R (R Z7850 u64 64) u110 110),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3879⟩,⟨⟨(R u78 Z699 78),(R (R Z5506 u91 91) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1825 4),(R Z6705 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z3000 57),Z4306⟩,⟨⟨(R u4 Z984 4),(R (R Z5804 u107 107) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7052 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3355,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5023 u15 15) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1313,Z6202,Z1313,Z1313⟩,⟨Z2576,(R Z7651 u64 64),Z2576,Z2576⟩,Z3674⟩,⟨⟨(R u78 Z472 78),Z5352,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1571,Z6494,Z1571,Z1571⟩,(R u117 Z2844 117),(R Z4076 u15 15)⟩,⟨⟨Z746,(R Z5557 u107 107),Z746,Z746⟩,⟨(R u117 Z1914 117),Z6786,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4365 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R Z5836 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2128 121),Z7190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4935 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5998,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2342 u110 110),(R Z7361 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3489⟩,⟨⟨Z321,Z5197,Z321,Z321⟩,⟨(R u32 Z1407 32),Z6309,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2665,(R Z7722 u64 64),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5411,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6562,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u57 Z2927 57),Z4212⟩,⟨⟨(R Z887 u22 22),(R Z5675 u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1981,(R Z6916 u64 64),Z1981,Z1981⟩,(R Z3232 u64 64),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4958 u15 15) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,Z6070,Z1175,Z1175⟩,⟨(R u112 Z2431 112),Z7441,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3570⟩,⟨⟨(R u4 Z352 4),Z5234,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1495,(R Z6386 u110 110),Z1495,Z1495⟩,⟨(R u53 Z2728 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3854⟩,⟨⟨Z641,(R (R (R Z5478 u91 91) u107 107) u124 124),Z641,Z641⟩,⟨Z1770,Z6646,Z1770,Z1770⟩,(R u57 Z2947 57),Z4258⟩,⟨⟨Z956,Z5727,Z956,Z956⟩,⟨Z2021,(R Z7000 u64 64),Z2021,Z2021⟩,(R u120 (R u112 Z3304 112) 120),Z4548⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4994 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z7551 u64 64),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3620⟩,⟨⟨(R u65 Z415 65),(R Z5321 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u78 Z1545 78),(R Z6448 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2806,Z3883⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5523 u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1837 4),(R Z6712 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3010 57),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z990 4),(R Z5809 u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u120 Z2066 120),Z7079,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3373,Z4673⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5028 u15 15) u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1336,Z6222,Z1336,Z1336⟩,⟨Z2585,(R Z7677 u64 64),Z2585,Z2585⟩,Z3690⟩,⟨⟨(R Z514 u15 15),(R Z5360 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1599,(R Z6518 u110 110),Z1599,Z1599⟩,(R u117 Z2848 117),(R Z4089 u15 15)⟩,⟨⟨Z751,Z5564,Z751,Z751⟩,⟨Z1926,(R Z6828 u64 64),Z1926,Z1926⟩,(R u121 (R u117 Z3136 117) 121),Z4374⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z5862,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7238,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3422,(R Z4722 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21006 ok21006)
