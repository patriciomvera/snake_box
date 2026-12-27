import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s11827 : Store4 := (node (node (node (node (node (lf 155653) (lf 104466155454618) (lf 8523800663) (lf 8322318380)) (node (lf 1140973581) (lf 1630279) (lf 3375405) (lf 1008926169741606988)) (node (lf 51131384569883) (lf 1777753) (lf 3424627) (lf 84669039607834)) (node (lf 15637749925) (lf 6510223393) (lf 837765192095219740) (lf 990910671452045372))) (node (node (lf 1155205) (lf 4094009373) (lf 136905641107641) (lf 9150593962542034059310)) (node (lf 1543675923) (lf 13490512069) (lf 3522875) (lf 9372062995410194464846)) (node (lf 12819112087) (lf 14832853147) (lf 3506559) (lf 5903624713299868942348)) (node (lf 105015240155303) (lf 128108608413863) (lf 1144016568389681180) (lf 105015240155303))) (node (node (lf 335897) (lf 12819325111) (lf 1024121) (lf 1008906380411404342)) (node (lf 1677910037) (lf 51132458639373) (lf 3424597) (lf 9371954913417183887446)) (node (lf 2617548835) (lf 53332555702301) (lf 100064484229174) (lf 8117261028144852451348)) (node (lf 3825508373) (lf 7449927759) (lf 981902372551442460) (lf 3825508373))) (node (node (lf 1138699) (lf 4094107697) (lf 3293455) (lf 9371927876426256826426)) (node (lf 14563942553) (lf 14430134467) (lf 3457381) (lf 123153624629344)) (node (lf 1384489) (lf 2089185) (lf 1144031962022789206) (lf 8117396142730743578656)) (node (lf 3825655849) (lf 2007251) (lf 139646433460252) (lf 3825655849)))) (node (node (node (lf 1335429) (lf 499771) (lf 17114800375) (lf 819750798014988334)) (node (lf 3288604689) (lf 7896134315035445444742) (lf 3522861) (lf 136347764326476)) (node (lf 33537319477261) (lf 103971162662587912732344344) (lf 3219847) (lf 96763667513392)) (node (lf 3154485291) (lf 123709890961569) (lf 981880382318559260) (lf 3154485291))) (node (node (lf 122887) (lf 8389107757) (lf 1121530463204868280) (lf 8264979114614571089974)) (node (lf 10403094675) (lf 14564270277) (lf 3178821) (lf 1008926169741606996)) (node (lf 10403111055) (lf 68725987057755) (lf 9060712476) (lf 693631312455745548)) (node (lf 1450033) (lf 1908841) (lf 123151745384476) (lf 1450033))) (node (node (lf 1187975) (lf 17114325179) (lf 3195139) (lf 1116992771468492854)) (node (lf 2214797333) (lf 1695823) (lf 3277145) (lf 1117010363654537302)) (node (lf 88255274378863047984037892) (lf 68725718556701) (lf 102263507484730) (lf 7969822183543728963604)) (node (lf 34638441930775) (lf 15638077617) (lf 1008926169741606940) (lf 34638441930775))) (node (node (lf 9597722763) (lf 466993) (lf 3211543) (lf 9371954898024021098554)) (node (lf 10404224881745549475850) (lf 48933972254741) (lf 3539303) (lf 9371981940512506298464)) (node (lf 7046766631) (lf 2089179) (lf 1117015860944044039) (lf 8117423164328507850784)) (node (lf 101717040758936) (lf 135256306499762) (lf 6711509036) (lf 101717040758936)))) (node (node (node (lf 1597579) (lf 4094124077) (lf 17114783959) (lf 927837189072076846)) (node (lf 11879456911) (lf 4899528773) (lf 3473717) (lf 9371909873022863589454)) (node (lf 51129237020685) (lf 1117015867454570648) (lf 3473789) (lf 104460248924220)) (node (lf 26941055082509) (lf 811075) (lf 95665833492508) (lf 26941055082509))) (node (node (lf 1171591) (lf 4228341815) (lf 1007675) (lf 9371873831031705026614)) (node (lf 83572884127876) (lf 15638143177) (lf 3162439) (lf 123153624596564)) (node (lf 1564827) (lf 51133398294557) (lf 8926101548) (lf 6493992581253686394892)) (node (lf 450611) (lf 16712016103) (lf 113255335444508) (lf 450611))) (node (node (lf 1646725) (lf 17114325167) (lf 3547567) (lf 9371873833230728282170)) (node (lf 5972959257) (lf 14027448519) (lf 3440987) (lf 9150593986731289870426)) (node (lf 88859811120682653817520134) (lf 15034196186) (lf 8926298188) (lf 828744798835245078)) (node (lf 101717107957911) (lf 958515) (lf 1035951066443415580) (lf 101717107957911))) (node (node (lf 79174300680324) (lf 1597507) (lf 3178785) (lf 1116994970491748410)) (node (lf 18143888236565) (lf 1761367) (lf 3359083) (lf 139646433460324)) (node (lf 7046832169) (lf 1144037465285902542) (lf 136348368339064) (lf 7010591501604692099110)) (node (lf 136351858360472) (lf 8389566549) (lf 117656066375724) (lf 136351858360472)))) (node (node (node (lf 7158066364012550996100) (lf 68723570860061) (lf 2039929) (lf 9371909855430677545006)) (node (lf 14026940557) (lf 7047028805) (lf 3391803) (lf 1008919574550937678)) (node (lf 85837127663781805736280076) (lf 12765696388745191374922) (lf 3383707) (lf 118753900298300)) (node (lf 1433647) (lf 13134604255219359170596) (lf 100063880069148) (lf 1433647))) (node (node (lf 204807) (lf 8523341879) (lf 17114775742) (lf 8265123229802647207990)) (node (lf 10256632912558071889926) (lf 51132458688581) (lf 3457357) (lf 981902374833176662)) (node (lf 2214830097) (lf 53332555767885) (lf 139646903238700) (lf 828740400788733966)) (node (lf 12282388643) (lf 811083) (lf 119852807913500) (lf 12282388643))) (node (node (lf 1384601) (lf 516153) (lf 3293449) (lf 963872583160873018)) (node (lf 10805780629) (lf 1008921229322158224) (lf 3318163) (lf 9371981937213971415130)) (node (lf 6715398561535624495238) (lf 17114603739) (lf 8926298196) (lf 8117396139432208695322)) (node (lf 9076653869361651925142) (lf 811059) (lf 8322318364) (lf 9076653869361651925142))) (node (node (lf 9961448974183116652550) (lf 97926681079912863791333380) (lf 3162407) (lf 119852807913548)) (node (lf 15944730714125) (lf 119311441748119) (lf 3539307) (lf 76972458213388)) (node (lf 12416524455) (lf 6510321697) (lf 123151745122332) (lf 8117423173124600873008)) (node (lf 94905178124558541550600218) (lf 958549) (lf 123152013983788) (lf 94905178124558541550600218))))) (node (node (node (node (lf 155659) (lf 12752216218) (lf 8523800631) (lf 139646433263660)) (node (lf 2214731791) (lf 56630687948871) (lf 3440941) (lf 119855089664076)) (node (lf 18143888187405) (lf 53332287348821) (lf 3252619) (lf 87967574491168)) (node (lf 12416589993) (lf 15101305041) (lf 927837185984806940) (lf 8117540284307098763344))) (node (node (lf 1220741) (lf 8389107757) (lf 136904835801273) (lf 1008901982364893230)) (node (lf 1812111379) (lf 14564270279) (lf 3350935) (lf 1144027563506499662)) (node (lf 1319063) (lf 120960977617050) (lf 3539327) (lf 666609714691473420)) (node (lf 97318524477583) (lf 135255501365446) (lf 113254932774940) (lf 97318524477583))) (node (node (lf 598041) (lf 140200551866551) (lf 1024097) (lf 9371954895824997842998)) (node (lf 2214797335) (lf 12249052440094493458444) (lf 3424599) (lf 1144031961552814166)) (node (lf 11208532131) (lf 68725987057693) (lf 100064484294710) (lf 720657308266528788)) (node (lf 11363716799950966112292) (lf 8523735119) (lf 1008923970718318620) (lf 11363716799950966112292))) (node (node (lf 1006739467) (lf 499761) (lf 3195157) (lf 8486511182484352008250)) (node (lf 14564139161) (lf 14430134419) (lf 3539301) (lf 1144037459110953056)) (node (lf 2751782949) (lf 1794263) (lf 119855693725786) (lf 855771894291857440)) (node (lf 3825655849) (lf 2023635) (lf 1144009971319816236) (lf 3825655849)))) (node (node (node (lf 1138823) (lf 4094124077) (lf 16712130791) (lf 8264979110216524578862)) (node (lf 5436088337) (lf 8486430125394151096454) (lf 3522863) (lf 139646433460300)) (node (lf 51129505521677) (lf 103972048137830297584074776) (lf 3375485) (lf 101161714024504)) (node (lf 3959791659) (lf 123709622460577) (lf 1008901980485435420) (lf 3959791659))) (node (node (lf 188423) (lf 8389107741) (lf 1024123) (lf 837769594571014198)) (node (lf 5704491029) (lf 15638012101) (lf 3195205) (lf 119855089664084)) (node (lf 1269911) (lf 53332555816989) (lf 139646903238684) (lf 8117261023746805940236)) (node (lf 3288719405) (lf 13282128667113555558440) (lf 6711509020) (lf 3288719405))) (node (node (lf 1187973) (lf 12819292335) (lf 3416479) (lf 1144014369366966326)) (node (lf 3825410069) (lf 44535523106831) (lf 3342681) (lf 9372062999808240975958)) (node (lf 92370051022980) (lf 68725718491165) (lf 102263507550266) (lf 8117396136133673811988)) (node (lf 31339772698647) (lf 15570960560) (lf 119855089664028) (lf 31339772698647))) (node (node (lf 10403029131) (lf 466977) (lf 3326231) (lf 1144016568390025274)) (node (lf 12550627467) (lf 51132995510293) (lf 3178857) (lf 1117015861212676192)) (node (lf 3825541157) (lf 1761487) (lf 1117015861950873696) (lf 8117504229121800667168)) (node (lf 136351858475176) (lf 8121131093) (lf 8322121772) (lf 136351858475176)))) (node (node (node (lf 1335443) (lf 4094124061) (lf 17114783927) (lf 9371873826633658515502)) (node (lf 14026940559) (lf 5436416071) (lf 3424567) (lf 8265123242996786741326)) (node (lf 51131384569877) (lf 1117012018962432152) (lf 3506557) (lf 107758783856700)) (node (lf 11068316686594672508964) (lf 811043) (lf 1144009971319816220) (lf 11068316686594672508964))) (node (node (lf 1237127) (lf 4228341807) (lf 14020088513050675216444) (lf 8265105215404137693238)) (node (lf 10000416900) (lf 5302231115) (lf 3342663) (lf 1144037459110920276)) (node (lf 1237135) (lf 68725718605901) (lf 8926167084) (lf 828739301277106188)) (node (lf 483379) (lf 1117020816129196200) (lf 981897974504865820) (lf 483379))) (node (node (lf 1253521) (lf 516157) (lf 3383707) (lf 1008908577555513402)) (node (lf 10805780631) (lf 13893165199) (lf 3473755) (lf 1008926171620704346)) (node (lf 88859811120685952352403462) (lf 15034196186) (lf 8926494796) (lf 990874387568099350)) (node (lf 105015777091735) (lf 974947) (lf 1117015860944044060) (lf 105015777091735))) (node (node (lf 9463480452) (lf 4765294659) (lf 3211553) (lf 1144016568390221882)) (node (lf 18143888236557) (lf 48934106488855) (lf 3391851) (lf 1117019159747559526)) (node (lf 7046897705) (lf 1843297) (lf 1144050653720461432) (lf 7010591507102250238000)) (node (lf 1531963) (lf 1024117) (lf 1144031961552699436) (lf 1531963)))) (node (node (node (lf 172037) (lf 499757) (lf 66528306077785) (lf 8265123225404600696878)) (node (lf 11879587985) (lf 5973352521) (lf 3440955) (lf 1144027563506303054)) (node (lf 10805797015) (lf 12765696388745191374874) (lf 3408255) (lf 120952923586620)) (node (lf 26941189316623) (lf 13134604253569890156580) (lf 1144014369366392860) (lf 26941189316623))) (node (node (lf 204805) (lf 8523341871) (lf 1040509) (lf 981884782647132214)) (node (lf 10256777027746147745798) (lf 42336231399437) (lf 3490125) (lf 9371927891819419615318)) (node (lf 6509830173) (lf 68725987057749) (lf 95666437718062) (lf 990869989521588238)) (node (lf 12282388627) (lf 811051) (lf 123151745450012) (lf 12282388627))) (node (node (lf 1646745) (lf 4228259873) (lf 3326217) (lf 9371909862027747311674)) (node (lf 12416393365) (lf 5839167571) (lf 3514795) (lf 1117012562677792858)) (node (lf 8486285992611741450374) (lf 1843419) (lf 136348368306260) (lf 990876586591354906)) (node (lf 9076653868811560468630) (lf 679987) (lf 139646433263644) (lf 9076653868811560468630))) (node (node (lf 9961593089371192508422) (lf 97926681115941660810297348) (lf 3211559) (lf 123151745450060)) (node (lf 33537051025429) (lf 14564384919) (lf 3285391) (lf 78071969841166)) (node (lf 15637749927) (lf 6510288977) (lf 8321859612) (lf 990893079265771576)) (node (lf 94905178115550791936065562) (lf 8121147479) (lf 1117015860944044076) (lf 94905178115550791936065562))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12550815898) (lf 7986798679) (lf 139646433460268)) (node (lf 5435957263) (lf 98531217785703672605851654) (lf 3457325) (lf 1144034160575987788)) (node (lf 33537319477269) (lf 66526426882133) (lf 3449251) (lf 90166597746724)) (node (lf 15637815465) (lf 15101272273) (lf 95663149137948) (lf 15637815465))) (node (node (lf 1351813) (lf 8389107741) (lf 1121531563521802424) (lf 9371954891426951331886)) (node (lf 1812127763) (lf 15638012103) (lf 3522881) (lf 117656066375764)) (node (lf 1319055) (lf 53332555817045) (lf 123154362794012) (lf 8117234002149041668108)) (node (lf 104465417232526) (lf 135255501365414) (lf 5637767196) (lf 104465417232526))) (node (node (lf 598057) (lf 12819325103) (lf 991329) (lf 100063880446006)) (node (lf 3825410071) (lf 12249052438445024641036) (lf 3178841) (lf 1035945570361720918)) (node (lf 3020202019) (lf 68725718556749) (lf 100064484622390) (lf 8117288049742616723476)) (node (lf 11363716799950966112276) (lf 8523735087) (lf 117656066375708) (lf 11363716799950966112276))) (node (node (lf 1812045835) (lf 499745) (lf 3326229) (lf 9150593969139103825978)) (node (lf 1269787) (lf 51133264076869) (lf 3408231) (lf 9150621011627589025888)) (node (lf 3288670247) (lf 17114554575) (lf 1117015860944044037) (lf 972865486348320800)) (node (lf 8120639543) (lf 2023603) (lf 100063880069164) (lf 8120639543)))) (node (node (node (lf 1204363) (lf 4094124061) (lf 16712130775) (lf 837765196524503086)) (node (lf 5436219409) (lf 8486466154191170060422) (lf 3375413) (lf 1144027563506171982)) (node (lf 51131384602653) (lf 1117015867454570696) (lf 3416479) (lf 101163324637240)) (node (lf 3959808043) (lf 827491) (lf 95664222879772) (lf 3959808043))) (node (node (lf 319495) (lf 68723570745373) (lf 1040507) (lf 100063880249398)) (node (lf 83418980732527781374738436) (lf 14564335817) (lf 3293509) (lf 1144034160575987796)) (node (lf 12819062927) (lf 51133398294605) (lf 139647037456412) (lf 720652910220017676)) (node (lf 97318457376912) (lf 108807751456828358694338600) (lf 8322121756) (lf 97318457376912))) (node (node (lf 1253509) (lf 140200551833775) (lf 3449251) (lf 8265069188806141919290)) (node (lf 5972893717) (lf 12322920481182758551622) (lf 3359067) (lf 1144031961553010774)) (node (lf 1368103) (lf 15034196186) (lf 102263507877946) (lf 990873288056471572)) (node (lf 34638307581975) (lf 958563) (lf 1144034160575987740) (lf 34638307581975))) (node (node (lf 24740957888523) (lf 401441) (lf 3195163) (lf 1035930177198932026)) (node (lf 14698373275) (lf 102762974726248130400632852) (lf 3309929) (lf 9372063005305799114848)) (node (lf 7046766629) (lf 2089175) (lf 8926494820) (lf 8117540257918819696672)) (node (lf 136351858475160) (lf 991349) (lf 113258019799084) (lf 136351858475160)))) (node (node (node (lf 1597587) (lf 8389107771) (lf 16577781943) (lf 95665833803822)) (node (lf 10805715085) (lf 5436416069) (lf 3522871) (lf 981897976786665550)) (node (lf 51131384569869) (lf 1117015867454455960) (lf 3539325) (lf 108858295500860)) (node (lf 11068316686594672508940) (lf 57731139018789) (lf 1008906378532012060) (lf 11068316686594672508940))) (node (node (lf 1368199) (lf 8523341883) (lf 2089087) (lf 963870384137617462)) (node (lf 10201768068) (lf 6107537483) (lf 3375437) (lf 139646433460308)) (node (lf 1564823) (lf 51133398229021) (lf 119855693643820) (lf 855760899175579660)) (node (lf 3959873587) (lf 909387) (lf 1008919572671741980) (lf 3959873587))) (node (node (lf 1384593) (lf 4228325425) (lf 3178761) (lf 102262903570490)) (node (lf 12416393367) (lf 1712209) (lf 3490139) (lf 9371954915616207143002)) (node (lf 127005875298467) (lf 1810650) (lf 139646903238732) (lf 720660606801412122)) (node (lf 101717107859607) (lf 974931) (lf 123153624596508) (lf 101717107859607))) (node (node (lf 9664831620) (lf 13356277955) (lf 3244321) (lf 981897974504865868)) (node (lf 33537319477275) (lf 65426915254295) (lf 3457387) (lf 1144040757646032998)) (node (lf 11342766245) (lf 6510321753) (lf 139646903238780) (lf 8117396151526836600880)) (node (lf 94905178124558541550665770) (lf 7852564565) (lf 119855089664044) (lf 94905178124558541550665770)))) (node (node (node (lf 303109) (lf 499741) (lf 8121032793) (lf 981880384600621102)) (node (lf 14027071633) (lf 7047094345) (lf 3473723) (lf 9371981930616901648462)) (node (lf 1319067) (lf 104576584816600607743361050) (lf 3441023) (lf 127550328954940)) (node (lf 34637770711055) (lf 108203214782563847118798918) (lf 1008908577555300380) (lf 34637770711055))) (node (node (lf 204817) (lf 69823216705583) (lf 1040505) (lf 9371927874227233570870)) (node (lf 10256777044238889312262) (lf 51132458688525) (lf 3457359) (lf 9150593984532266614870)) (node (lf 10625756950164750401552) (lf 53332555767837) (lf 95666437783598) (lf 5903651739295679725588)) (node (lf 12550824099) (lf 614443) (lf 8322187292) (lf 12550824099))) (node (node (lf 1646761) (lf 516145) (lf 3162383) (lf 8265123232001670463546)) (node (lf 14563877013) (lf 6107603027) (lf 3375461) (lf 9372063002007264231514)) (node (lf 8486322021408760414342) (lf 1843415) (lf 8926494804) (lf 8117360113933724549152)) (node (lf 1515577) (lf 111830139851395718072385586) (lf 136347764326428) (lf 1515577))) (node (node (lf 7600842263877932630150) (lf 109964384813188) (lf 3309863) (lf 8322187340)) (node (lf 51129237069845) (lf 119311441649815) (lf 3482023) (lf 81370504724500)) (node (lf 11879653541) (lf 53332287299617) (lf 139646432804892) (lf 8117423177522647384120)) (node (lf 94905178124557991190806554) (lf 8121147447) (lf 123153624596524) (lf 94905178124557991190806554))))) (node (node (node (node (lf 1138821) (lf 104466155454618) (lf 7986667575) (lf 8264961095818015064110)) (node (lf 2214731789) (lf 98531217821732469624815622) (lf 3506477) (lf 123153624596556)) (node (lf 51129505521685) (lf 66526963769429) (lf 3187075) (lf 91266109374502)) (node (lf 15637881001) (lf 123709890961617) (lf 963865983540641820) (lf 15637881001))) (node (node (lf 1613957) (lf 4094009373) (lf 1121531562716496056) (lf 1144009971320455214)) (node (lf 10134659219) (lf 14027399365) (lf 3547567) (lf 1144031961552699476)) (node (lf 1564833) (lf 53332555817037) (lf 8926494748) (lf 5903651734897633214476)) (node (lf 104465350049934) (lf 135255433986214) (lf 119852807847964) (lf 104465350049934))) (node (node (lf 79791760605869320014184452) (lf 140200551866543) (lf 3162371) (lf 1144014369366769718)) (node (lf 5972893719) (lf 12249052440094493409292) (lf 3227993) (lf 9371981935014948159574)) (node (lf 6778363941) (lf 51132995575837) (lf 1144014369836744758) (lf 828743699323617300)) (node (lf 1499191) (lf 7449731119) (lf 1144031961552699420) (lf 1499191))) (node (node (lf 1812062219) (lf 3825606689) (lf 3162391) (lf 1008908579434659898)) (node (lf 50031738724379) (lf 51133264076821) (lf 3457383) (lf 1035951067919859808)) (node (lf 3825541159) (lf 1794255) (lf 1117015861816655968) (lf 990879885126238240)) (node (lf 991289) (lf 1728691) (lf 1008908577555300396) (lf 991289)))) (node (node (node (lf 1335435) (lf 8389107771) (lf 17114783975) (lf 8265069182209072152622)) (node (lf 9731956877) (lf 1646665) (lf 3424565) (lf 963883578277150798)) (node (lf 33537050976269) (lf 1008925627905540248) (lf 3441021) (lf 990893079735795768)) (node (lf 24741897609229) (lf 843875) (lf 1116988373152940060) (lf 24741897609229))) (node (node (lf 581639) (lf 1564735) (lf 1007707) (lf 927841587118587958)) (node (lf 83572884127876) (lf 15638077641) (lf 3342661) (lf 1117015860944044116)) (node (lf 1269903) (lf 68725718605909) (lf 95666437472300) (lf 8117288045344570212364)) (node (lf 1466419) (lf 13282196222757233557544) (lf 139646433067036) (lf 1466419))) (node (node (lf 1384581) (lf 17114325175) (lf 3514795) (lf 927843786141843514)) (node (lf 3825475609) (lf 12322920480632667160590) (lf 3391835) (lf 8486511200076538052698)) (node (lf 56628540203047) (lf 15034196186) (lf 1144016568860000314) (lf 8117423157731438084116)) (node (lf 93696104730989123407855654) (lf 958547) (lf 123152013983772) (lf 93696104730989123407855654))) (node (node (lf 42334217805837) (lf 11806195463340117327904) (lf 3522845) (lf 9371981919621785370682)) (node (lf 981886983751221386) (lf 102762974726246480931749908) (lf 3342697) (lf 1144037459111149664)) (node (lf 3825606697) (lf 2089167) (lf 139646903238756) (lf 828752495416639524)) (node (lf 1116994424628641944) (lf 8389566565) (lf 1144027563506122796) (lf 1116994424628641944)))) (node (node (node (lf 1597603) (lf 68723570860077) (lf 16577650871) (lf 963865986091106350)) (node (lf 11879456909) (lf 5973286981) (lf 3359035) (lf 9371927887421373104206)) (node (lf 85837127663781805736280084) (lf 1794139) (lf 3359103) (lf 114355853721660)) (node (lf 11068316684945203691532) (lf 13134604255219359170628) (lf 1116992771199516700) (lf 11068316684945203691532))) (node (node (lf 1630343) (lf 4228309039) (lf 14093884496544902529086) (lf 9371909859828724056118)) (node (lf 47832446984211) (lf 6107553867) (lf 3440973) (lf 8265123247394833252438)) (node (lf 1564815) (lf 68725718605853) (lf 8926494764) (lf 990868890009960460)) (node (lf 12550856883) (lf 909355) (lf 113258019799068) (lf 12550856883))) (node (node (lf 1646737) (lf 4228325409) (lf 3260681) (lf 8265105217603160948794)) (node (lf 14563877015) (lf 53331750412365) (lf 3539291) (lf 1144034160576069722)) (node (lf 127005875364007) (lf 1835229) (lf 123154228576340) (lf 8117288053041151606810)) (node (lf 105015642742935) (lf 811091) (lf 1144037459110920220) (lf 105015642742935))) (node (node (lf 1171471) (lf 55531042086981) (lf 3195173) (lf 113258019799116)) (node (lf 51129505521691) (lf 12618104419557713788998) (lf 3506539) (lf 1144050653250683000)) (node (lf 11879653543) (lf 53332555800609) (lf 102258474057756) (lf 990888681219260464)) (node (lf 94905178124558541550665754) (lf 958565) (lf 1144034160575987756) (lf 94905178124558541550665754)))) (node (node (node (lf 565253) (lf 1024061) (lf 66527500640313) (lf 9371927869829187059758)) (node (lf 14027202705) (lf 7047159881) (lf 3506491) (lf 1117005965608026190)) (node (lf 10805764239) (lf 12765696388194831515674) (lf 3473791) (lf 5682263784414951669772)) (node (lf 91277957943850287122169894) (lf 108203214782563297027211302) (lf 102262903357468) (lf 91277957943850287122169894))) (node (node (lf 598033) (lf 105015911309487) (lf 1040481) (lf 9150593966940080570422)) (node (lf 14429905047) (lf 44535388872717) (lf 3490127) (lf 1008923972597448790)) (node (lf 123156108083344) (lf 68725987057741) (lf 95666438111278) (lf 693635710502256660)) (node (lf 12550824083) (lf 13355992208999971373098) (lf 139646433132572) (lf 12550824083))) (node (node (lf 7379454317793767374980) (lf 516129) (lf 3211535) (lf 981886981670387770)) (node (lf 12416458905) (lf 6107619411) (lf 3424613) (lf 1144034160576266330)) (node (lf 8486322024707362447494) (lf 1843407) (lf 139646903238740) (lf 828750296393383968)) (node (lf 466999) (lf 2023669) (lf 1144050653250650140) (lf 466999))) (node (node (lf 1187857) (lf 13423386756) (lf 3326247) (lf 117656066375756)) (node (lf 33537051025421) (lf 9076770979996205891734) (lf 3359091) (lf 82470016352278)) (node (lf 12416524453) (lf 6510288929) (lf 819750793317302300) (lf 990896377800671292)) (node (lf 12752216242) (lf 8523800679) (lf 1144037459110920236) (lf 12752216242))))))
set_option maxRecDepth 524288 in
private def p11827 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13e627c833309f5164621d8590873b0e3c1ce42cd85660b323f1c06b04050f760d883dc8b1f11142c747e187f216123efc18b03e91f760a181588fb703640584497892e11aa3ecc05d00b607a23ebc0df027d1f5604a83468fa7028c07c80ac8fa301ac038427584ea09f23d1c1b103be070a013c0270f45179e2f382230ccd1f3e0da84d88f97019c03d43af889211f41d747c785be0b6c35645778412086c10e85768607037405a42ed860602ac16d82ec8f770f141cd450d87f2077c0d881c5815607121f2c3c308020e6a103c2470a1a0f94103422d845a1eb61f8842883ef06cc10481f68f43104c3e54399828e0fdc1cc479b836214023c8c3bd03f90936209824c8f170b7418d428d84ee0a3228cc21901ce14623c2c3b906311b161f986c489ab039c26a450987e61422362c229085113b61e384ec8d570f74285467d836a07da28cc3cf03ed045e05581168a2f09d41444509845610a225dc2b30975141e0c181e88a0b0bdc26184d089ff036c05844fb89f610a21cbc00508bd0c9e19382b5072d132e16b84ca89fb12f426944f985be0ccc15a8318897710ac0c68219097513de16e84f5856e0c620a4c277029113be0c681fc89db062425b427b856a09ea26fc4310f591366215879089ab10c426a439d880a0e72265c3c10f09130608287c6894f10c428b448b80561eea0d0c03503410e5e21787a0850b03543cd427b885e122a0fcc43103f105261c68396803b00740a44279803e09e205ec01f04f502ee01580ba817300ac05e4079805602e2014c02900f101ee014807a82a300b40a84153805a054a056c01b015900be0178284850f00bc14343dd8a320f7224ac4a709291226253848888df129c23744b789fa13d2247c505091d12ce28284c0895f141426f44a3894612ba255c4a309dd128625184ca892f128c259447d89b213b223cc4d908f90016284800488db1424255445b8a1211b2171c50705c51166283847887bb13fc1ee43bf89f20efa22ac4f7077d011e22d804688931164023444788aa011a002c449000910de11e83c5085a039c0c6878a886712842538523073507d621881f483fb10c40fe41f7886207da0fdc43103f510a62158432873710b421b431f885e0c7a18cc42f06310c6e217831a863b10bc18e4399871a0e62146c38d07350a2e011828c82bb05ec0ae40af804602ba0acc03502b1056e01a815a806f00dc1454289806e0a22039c02100e502ce01180b280fb00c403e4427804612da03ac02100e902c601180b0829700940a5427d804e09f213fc02704fd0f9e01383e685c7111c00242e185c20b8c00c415782ae0e920c9c14703250ffe1ff84010d890f7e21383df08510d1e070813e865b0cb42d6867d06621a0a196c32d068e0cd4355432d8b7a0cb42e5445388a6125a3e2c4090871002600487c489231244242c4fd09091dc60a787708f9b06343cf4517831a145a1d2c3b108160e923e5c243087112f627e84bc8f931f1c39680f90ea91f1e07881030e511f1609781a6839f06c40ef81ce8f87012c02781ac89c313f427047c189be141428747bf81aa017a0d0c1a102b5131626284678a0e119a3dec4e709a51aa6354843b065e1b52354c43b0d6519ee194867a8d031aa41a286808cf70ccc197867a8f77028405d433986721eec343832d0d611eee19283270cf90ce6369868306721aaa3dcc2310c95124e28284928f6f0fdc280c5050a020f72281c47108bb141c22e44c7827a11d6263850308e91ed611a82390c551ece04e805e8f6310ec22186e28f5f038c02f44db86ba0d4226ac40105be0c6c26a84db093e14840fc83b7086d1eb60fc831f0f57128425384d68f53103c21c44c38a0a130a25fc4db097d1e9e25384a089cf13f427347a58f1a142a3cfc43104621e7a1cfc38f073d0e76141839c85870d0403782c28e9f1d3c08287688f470aac02f47a185be0c6222bc457008d114e229848089eb13d41df41d9836e0762266c51909990c460db87a0840306dc1208200861b0c3402d831083b7105c05f81da8a1b091c21c424d849a10e2278c45309e20efa25dc433077e142c28c84f0890f12ec26d8486889f113c26a44cf8a1a133a225c44b099d12e627e84b889170b74196831883b3105c05f81d888a31144245426184c2073a0cfc18d033d0e7e141839e8f4309040ff478b8f1610da3cfc1b503e913ee26685190a15115e27d84568f3b00940ba814302951e6e0e981e88f3300d40bb81a102b1118e231850908e502d601180b48f2f008c06d805e82bb0e84152815c82f3038c158817882bb00d40ae4179806a05e402f40af815202ba146c0a901b602ba0aec15d002e0a323cac037054a017a038c02100e111de2848476801300d40ae800900bd057e01a817702bd12c628384b0879f10ac24b849f08a6113c28584d506360f3c219444d828e089c2264793855e017a3c8c4330a16114c24b84ff03ea0eec1ee44b7814e02ca226c34704ee0fd4037838d0736137c2268483096e1e1c1de82c48f1f014c187478d8a32125a225c44b0a350b0e16b82b305851e2e3c481f889e70e341fb84f2894b114425247898a36126628684988f0f01bc0cb4517836607d2279c147073507b61df851b0a1a13ca0f5c1ed00b207aa1f3c275054209f2191c5190a2d081619183e704091e1615982830599) (ReplayFast.packedGroup 6 0xf341e983d909b1057e37580190cca127c107815f0f3e12ec31f415f8032199424f818d0c42174c00c866505ba09341f5863f0cfa1f9a0a2c2170316127c289833701ce10a41e881fa82730fbc199842881d70e34218818b08a902de11a8518803302dc00c820705b9006616e80190f4207aa00cc663049217ec31081ab0032071c0ef87730872103c372815f0ee102de21980b70dda092437585d3016e1bb407284390bf603ac2278513045a1aba075c4110d7a0b7c19b831a816f10d416e406d87820e7a00cc2370c4208bc2fd856b0ace15a42b281bd03fe08fc10181bf0c7e07ac0ef823904361bb41b680eb0256047409786bd0ba600643a8875f034a1ce413880b702721f940a087330ede01b417c8145072d08de11d86ed046e198e3d0863e89df0d2c28444bb88260b72219c0ed0da110861e2823b07350f6e1ed83d5047a10cc27743eb87d608c431f43eb849a08cc31043bd900a168411286728767092421c4307860e0d320c7c3bd031d06ee0c681ba858b0d2c25d4149868a05243e08428831f063c16242af855e0eca177c0ab07f20bba1eec66d07ba110c33143e9866e1ff21eec43b06c219ba009c00f002603ba17cc06300510b761fa86eb08761bb20f2c42105f20fa20e2c3eb038e10640f581e5088206c42f0821d038a1c34385848d07ba0b7416d86df06c61b320e2c21d03891e163628229028e1e1428747fd85be13d209fc05b027d0fd622287dc844308843fe411182060442146c3f5051905261fa814887c70fcc1f1480b86c20d321ddc4d109ae14043d383bb03f50d9635c83310b890b661b282d883eb114c0fa480980a60b62403c18d03e92016106820f0bc1200e10481c28cfb083433e47918932133c3c842cd85ae0b323f7c0c70fdd1e463c8831e9003200438743b58f4e148c24f844f05be0e6c1da831e8cfb039c33e47df81ce1f7a3fcc3c5078618423d2c18d03ea1e942144785891e070a16ac50f0a1614042668784858f0d2410c87ce835310c40c582b3096d0656037827709c212e42428149058e06541d482d503511e6e3c684dc8e1f0f0c1cd41bb856e1fe20dcc1b903750c8e19184808af301bc39a434d8fba0da41a6445b8f1a14621fec579044608842ea434d8fba110422d83fd07d6106419c834d0da61e8421782dd03ce07ac320870f0f36134413d45798bfa08942bc445b88821a1a1fec7dd0826110432086d30cce0ff422d4727844a083433345e78e4e179a22dc5950baa167422d85c887fb08341f582dd01ce0ff222dc3eb08b5183e1e2860e9003112c27a47ff8476182a307c3c30c1d1f7621e84410ddd1d2611a82330c491c9e107820b0bf90c16182874887fb0cc41fe41f78462039c0fb44df81ce137a22dc2dd065e116a1fec43107fa08c40da87dd0fe9043e087872689ef122426b43dd87fa0f72192c32509ed0aa6154827e88b7083c118845a8ffb06240d581948f9f06d41f882db0f9d1dd63b487748f0f0cbc3c3440b848a080a1d1c40b074512ee1e384ba8ff30f1c25b47cf880e136222dc3fd0f9d03a622d80e88f670b743d947698ff21de2281c5030279095612a82670ed11fee07381f88ff3095c3ae41f9846606340fc47f5846219f23d5c7ab03f106ee0dd80188fe70ef40fc47e38ef61fa43a6431d899a0c723eec7dd09361f7e18e83b90a011f7621884d109ae14043d383bb03f91ece15b831c8f370ff43cd419580de06523d7c74d0e6e040c3b341ad830606b2088c10f02221d9a3cac2b7063d166e3d1859a847f08fc0db478785ba0c720d4c1a9079519e621887f28b1f086c0d58189032516061c681470312089c27884810f0d01ce3f180728a3306cc10887de88c7032423142e781a20b9a245c0c30cf10e1619b851881a700cc0694377818e0dda13ac2ab04e906061528794829706040a540d7870a035a0f7c18703dd0e761e0839c845b0d2411641a18182122a0bbc1770341145e2c7858082eb05d43ee40d981b202ba20ac08f0fe90a8615085168827104c1278438874f10541d3417d83061eba0a0c17d0295023614d808d088d01d604c8074803b050400e4795874200da38fc0970fa1118e17584628d0302643e8467b830a1c7a2dec09900e1034e06987b2884b094421c43e38a1206c435543e187c20f8c21241b7836e07fa194c67b064a0cac19485bc8cf719ec2ea832f0b7519ee19b83310d6119e6078813c86430c841a841ef81c6108c0f745b9812a01c223ac0e308460ac418943b3830e017a144c063010201ea058c2a3051101a60348474815306043ca400b815202c2003c0070016017a17dc1870765035e15680d705f60c3a2d2c19d005111d60478070867f082411984a682b3093c1288158867311d419c868106760cfc33c44758cf60ce2196c32d08ea16941a483450b4d169623a85b9069619e223ac337065e0ccc2d2437785e602ea173c377020e0b9c09e8475061102c606e80b08f1f015c3c74463820e04f423180ac8f270a8416985168e3f027c3c944c189821c7c07a87228fef030405080788feb01a403e47f3896e12740fd47f181b202d23f7c0bb098a0c223f6c0a90165003600680708fd7030c05d47e981b602d21cac3f7072a070a3f3c3690da11f9604b8070837b06f40ff459381360d1a2c8c5910b25163e2c8859306c209242c587c50b1d)) (q (ReplayFast.packedGroup 6 0xdfc3b341fb887619a20c1c1fb055e179c3c0876704da09ac12f87770ef61dfc0c182850ea60ad435f86d30dde13542ea42b588760ad436082df05ea06cc1f984d883f707ec157c2af0cd107ee35486bf0da61bbc0d9823503f6039c2ea42bd856a0cdc2eb42b588761b520e2c43d0bc104560e28761038a04543ba42af8876199a139c2b30b01091e201824683d308cc40341d9869208b40c2c2290579044e3c482ae821b09cc1488286820f02943f54095843a1432006c095001900760b1801c80f7020c03d41018dce0cdc36740fd86820432056c0c9015903d608980fd02021d1407a87408203041c080873c81fb044c07e81050309044e0898743020e1d32089c0fd0ece03c43ad400d801a1f6a086c5b10b6e0cbc2d9410b87121f52011c2b50045042602a81e881fb044c08380fd0ea903fe0cf862281e703cc07f8766820f041c08680f70e7d03ce084810b0e6e03cc3ad410981ea0434084418581f61d5a08ac25b0ef9043e16e81d905b2043c39e410b821603dc3944031830a00c2084c1090e5503fe39780ff0ead044618282fb02221c8408a8744860b0c140848105021a1c92182c7af020e042c39141118226044439742fb8e5a04443a142ed831619e202fc295017900c6018805e800f0a9c04c80070b790b860a1879885bb076408484c085b303ec07f872083b31f240ec42d58f1e0d1a160c58b033e1652133c3610b41084616f85050ff903be06f809d01dd05ee052829b07320c1c028405f8122017a01ac03502f6017a02ec44b0e1d013e10881b304ce14641d4849d09360f7c270848f03ba013a02cc05d00b20c3a15ec2bd0c0610ec30042bd86c217e422186008577110400c42b983660132140c28104c10146063830b098a0142040c0810a060be2157c23d0f750a3615a8335063109ee3d587b283eb0adc01140e981d2117a0edc78d0969070e1fb814703ea070c0ed825b08b6123212ac4430d99091e11c880081a708e41f240098012034a0bec00902f9090e004867a848300241704179801205e202fc00900bd08a61f784288417031403c41e5881a07920cac42b032900860d9802083eb082c0fa41fb880207ea0ddc42f0375088e1f9878483730cf40dc41c38422070a10dc32b0611085e1e283da842b02543eb420788560f8a0f8c42f05a9076e0d98802838b09543b441b987f20bb20c7c32709fa132a0aac4c705ad052600481b903b503be00482ae817f052c0aa82fa8177105c05f82fe8157004400a80ee80a3031c05d4033801200cc3df404b83921fda011c3f1065e13ec3c3402187e608543d240098042002412081c50013008400480230aea14fc2b687c507ee14dc10b858f028e086c2a684830486123c3d185448047008402580230abd012e0f8804b0ab2087c0c783690ac5012e0f880090f86012c29e80ab0a5d012e3e283f30096014410f82070a6605240c783a90a6a0f2c1ac82d8840f087c1f982170b1e051c055854b0906090c24787a30a8507c63e283f3001214c429d8551043e085c2c781470a92120c121848f0f4615020a7c2490f8900960a7806c804310ec0048021004a14fc2b685530a6e1f0c0d5852700de051c3984197847a063426f419584520e340a3819709e607c43628511090a065425b41f185720b0416e83be832f08a426e84e3095e13c4244850f032e0af436241958576065a0c7c32f07e213ec13d40ab84ee0d1436287c109e50026004843b0ada02ac2a98537089a149a055c39f0011013e1ca84f2809b0e343db4009801201342048424809b157c2ba802387e215bc29c82230aaa0d1413b84290a22138425c828d031e06542954009838a00242a782090ae6157c0268023009e07c40f380ab0e8d0766391874301e61cfa0e2c1c506c2155c222855a838b07140ec83610031076640581c5888a110c2b84009838a081c0e287a1048e0134025804f00a21ea400441c5838a15cc2af804d0046013c02881f10156079c0ec856106260c120e2c55f0a8e07142b94193871a13c42408192873f10ec2ae426384c616ea1cdc187004d0d961b28349065e17021ccc0a50fdd0e5e0c38796870310ec2e2437b88f211821a1c3430d260cdc34c434386860cac34a4341868219dc19b867486830cd41a5869486130d041a1868285af0c24183830a80f701ec16b813c85f3020417c433b86f616fc2f0833b0bad0dee1bd86b306921bba1bdc343067a1ad2199c05303d10b76244819684cf0e643cd851884af11042ef415b82f6056a0fac18b0366099c12b81f50325070e0d983f70316051c0c98491038502ae055852a859f0b3c1c0837f0f050b3e3b6837b0ed509c616e843f07ea110c37b4263869a0062126c36306a1076611f81d8848315cc220857483b307641b184da83b30d8c196824103b2012c13181ad049a1d7412f877884c70d743eb426187620e8a054c025015109761cb807a849b09b4131825d0ec5072e0e58150833f0f1c0da8231080e053c03684e509d2126422884950f9a09840cf42378a36126405b4217867e114c2c741fd856e1ff427e82ce83f70b7c1da879103fa146c1db839a837b0b7c3ca401980321b441b482dc80db1014036415582aa0e9a0afc5190f120f9200cc0190cca174c073815f089e06f435741bf846a100416f820d01ce0c7c1da87f2837b0cc43c541a587ae) (ReplayFast.packedGroup 6 0x2c619b86130bde1b1428884850b1e1a6a03bc5130a1101b6012802100da0d6c35c869500ee091436f8401047e18ec11c80d30a3a124c0e7814d034e04bc101407786b61ae430e86df08021a0c0df85f480eb179430481bf0c5901b6010843b06b61aec342834b09de143c25986ad0f8e0bbc13b86d680b30164146405d844e17c202cc4f70441013e3da87b8804b00841af802106c200841ad8059004a017436686a30ce61b7c02784d70f4e01b40fb864a80db19cc02784d101ce0b7c1de806d0dee0fec0ac406d82ae1bd420280e90de1017603a805d0cb2193c16f806d0c56065c123406d8cb20f0c09c824b02ae0f740cb828305be13d40fe84d300ee139c03681a680bb01d405b87b500ba1a3c31a840303ee1e24387405d8f6a017405840b780ea02dc3478235087a1b240ab83ff0e1e08dc2f840b7836202c610682350682135203ac6b90d2a197c11a83e50a36126432f80b70be900961ad814106b6086421d80b101ce01d4012869103ea1a9a012c0e7066e08641e781f7004901d605880e70876086403a8691056e044c0ab86c7071e0f040d982ed0be501d619b821900ea0fa42278513028a061203ac101066e08640ab869d080a1a6c1f981b300ea08a2058c43b06b61aec34b80b10c7a03fc35640b1831a055c36c83c10dae17dc0c581950d090166010835b01620164339864f0c1a197c32c82df080208ec40081978662195202cc0b100420d6c02c86270d9a1a8c36f804f09ae1e9c1de87fa80b3016407381a50d1e185c15b8217041a065a0d2c401034a06c6027844f0a4208d41f241a58c22083421b40598d72100402c418d88821b72058c02106b602c40a0c43b0cc2196c328833707d2113c28983bd045219aa058c35b043210ec05886190d221aec0c6833701ce08cc13d86a68163050410c80b1066e039c02783cf089e05143fd85e28163187c11986ad07e202c4342414184321a5c30987fb066e08643d385150f5a1a3209cc43d0ce1044e22086ca8203110435040b184320d2c05840ff84620b1a02cc0590c3901d628584cd0a1e10ac16f83370fbd01661098112804b18f43188647066e082c1f4402180420dbc0058021004a092403a4025801616d42e180210b3a00942e8805900eb1f141314025801600842ea8209004a093c12885950b161f343d38515001600841b485cf0b5204e42e44059849e094416040258f520082005c02500160084124807480171c9c012866700161b9c01083690da6039c0808641036a03fc00c836f0d7e1b4c16f84050d32069414184d309a2016427384c3073a106c17b40ff8f8a0dbc117825101fd040612780758f8a00641a686b0804b008401284090575009601083b30042002c03a8727088200643e2836f045e093c12880ff0cae19740a0864d0c5200943de87fc804b0f74012860a8017002c010810100320d34358800b00420aec080c7c507620da4098812707be0d4c3f480f480eb0da4010c15f00ea1bbc2ff86c1004204040e18509037a06c4100864283631b0436a82df03861bbc1f98407036207c20dec1c30daa1bbc284850b099a0b7c072831a82031bbc07686b3045a143c10086b305b610ac321840703620134371409587e608ac21482070a160ee418e40758202008403a8201012901d6080800b06a601d204ac43b0d7e1b4c34382df051a13442478094820300840768367085a102c307843b0201069635f86d3037a1a6204ac641012a1ac203ac11d00e9067e18c80f7063d05660d983ed00b310c41dd404f81ce06f2010c00b0fba006401086ef0cce08d433386e1009e17f2010c1fb0e4e1f7400c802108761b04359833b04210086215872707e61ec41c6802102ae10ec36086b30dd20b6c0ec81b3080a1aaa010c0590876189419d802080db053403641418692194a005c00b061904062fe86870d32188c13986e0816306941624059840a0502005c00b06d20dbc18087c5082608bc124825100b202c42e185b50b2a16742c5819f0ba102c6393810080b31f141d282610162005c02c8158820303fc32b864d0c52197433383dd080e072207fc0ff0d6e1afc0f9863281ff07e411e834302020cdc07f864083f308f416f80e70636135c3d381f90fea181a11ec6390c361b3c0cf86928017002c0af42118c8608c43e7420b889e144c11442058e921ffa005c2d500160d5c18180f4822708f408984a68017057c16a878f00161f441908110837f1084191822082bf057c2ea405d880201740df41f3836a0e120e4c337050608420a0c625046619a2007c7e5001e05020e2c1c90415070e15e86ee81e707142ee40e988620ae203ac07501e603a20afc43b0bad03a607482af03e603a42f3876700ea057c2ff81c30dc5057e21d83670d7e057c34c41f381d20abc074807503e610ec19d41f38d7e1bbc0af83670d31057e2fe823502bd06b602d8808830705c41d740e980ea03a4079c0ed040903a617d82f505b101d619c818300ea0dc4164876703e6097c135826d0efe1dec3bb8135026e04c412281ad0ea61cec3ad807f012e02943e5806701e603a203ac3fd06720a1419c82cf00ea099421f84430e5e1a2c2f0806f0c09060e0c182b505f70a1417ac43f07790ad615a818305ea10fc33942f583060b640c182b5041a0b7621f85e085b30dd41bc8764856b110c0c142858f02))) (q (q (ReplayFast.packedGroup 6 0x1c5c38e8077030e1c2400381910df1010e0e38393071e00f43838151071a028c213847f095611e437e801b00621c4c06a802d00761c6401c844900fe02ac38e841d075900c601884270df900c601d8719052e028c0e9871101aa00f438381c700720e4c1c8838f05d2010c25684a9094611e4258846502a2054c0b481650332067438e87090df600c415281290e2a1c0401787d30592105437c40a3807a1c1c01d8719038e0e4c1c7870b02ce054423d846d084e1bf40518713016f0a5c02140a3838e1c2c01e870702ce0e4c1c7815100761c6423f84ab01061c7421386fd03821c14155814b002e09f2041c38f071a107c0b9829f0759010e1c8838d05d202f201dc04301061c1c0ea803b0e15020e021816702c605a4041870b0e0a1c7417e81d103ca0ac405f408382ce05a4035c70b08ea1c72021c4270dfa006c0e3803907260e3c01e8707005a054422c80430e0604cc37d8083088e035c38b829505260a74389871504ea1c72021c1c707260e3c01e870702a211ec01684270dfa006c1c8811b0e02028c0218004807b07540eb870b04b21c4201dc16702d61c1c3ce8704807300e438180c30dfe032437e80cf00d61c2a01cc03902361bfc06080d90df900e601c870b018a048c37f40398e0200ec01c839307221fa437e80cd0182028c38c86ff007a13ac171804380ce010608f86fa807b00f40218041071e0e340f783ab0e3900f601e8719019a031c37e84270dfd00f601e86ff018202da01ec1c7007a01041c9838f0236048408f87010e221bec03380b90e0e05441bd85a48173075438580cb016f0c0c37e40b380aa057a039c3810b8e01cc1b085c280b3077c0f38596804b016401240b180b203ba055c0590735029e02c8396812b01640be407780b2090a013c059004d01ce22185c480b30044294805906c2110c292406f80220132035c0a709fd002e061837d0536002c17880b9098a0b5a02dc0e30fb20c3a02cc43b0a59015e05281cd00f101561b68020809f00442dd404d8b22104c2bf836d0b0e101c28b81b5009a162c21887e106de160c1b4858905be16341c6850109a20c942c2404d86c21642024c6c50af90056079801504ad00de0688154804b027c156817c802b10f421d85dc80270d6c1aa4011802a00940098311002201343e8811d05160d741b180568027005408e8011051600941ae836300ae004401b80130846005438f86810795004e00a8131023a0044145802506d60d741b18057002602ac3e8871f00d61a04024804d0482052405d8181079500de012835d016100560128011006e1fa4188801506ba013c0874037802a00941ae8363002207742bb833900a90056012835d0022085400a803680af0d440884037804a0d7404a40158fd200460128011024604ac1ae842701290046012835d00b600941b1836b016e00541a8833900de026c2c98057023a0f7c03b83b1006e004410e807100b101be012836b016e00541b1833906a201bc04a813104b201ca02dc02506ba016a036c1bb0939016e01280b706c60dac1a88339002a016c08e806d043a09a43bb405b804a0d8c19c835100b604c408a405b804a02dc1b58095002b109c0598303016a00541ef807700b60ec401b40b7804a02c61b68270812b093407a4077881a0f8417f40758742056a039c74f0efd01be3a58761020a1dea02cc73700b21d6a036c77b0e9603ec3ac405d86fa05ea02bc057027d016607c874c80ab0d443f1873701f21d6a026c0550665009610e804d06d2009422184450276013410d836f06e60d4c02c86c900ba1f1202cc37306a6016402ec1270ecd01663e287a90db61a7c344818f0de5013e3eb80df0211013602c802504aa009402c804d08861b7c345832709a212cc0dc86b4809b01640128255004a110c02c80250d16013c1b386a300ba189c302804d04410176076840a809f00941b9827106ce0164339868b004a1a8c0278627067e0f1c24e84bd09960b3414086f4809f016435186730d16009402e804f0c0a0b0c0ed851880bb0acc0ab86f509960f0437884bf01d6181202cc43f0049013624382c2804b00841af802106c20094036807700b201343668245043a0b7c3458335051a135c2378605040601bc03980e50e6a097c08c404d80ee01b40128059048a013402e85f1047e01cc31a80750cfd013612282df009a0cd404a82b7040608fc072862d063e112c069404d88020b7c122842f012a1ff4268823f03fe06bc02682470c890256122821d0bda08fc039862f0cee01d611c857880b301dc03680750d9a189c16f860500b21a2a03ac07700da0c5c3fc80750d1e185c04a83650d49025611d85f103120adc217809507aa0f5c0f6870e812b0adc21784f51002134c1e984ec80eb01dc0368025012a0cc430a8335062e03f415b840105be0874210823b0a36148c26784a5063e067c07285eb040206ac03a81df04dd0256200806d05be01dc01280950ffa200426b846f04760874123825f0c12080407281170c29025616f86110bda016433b4077804a02c4122806d066e10ec10180e5047e07fc0d780770be618dc0ef82230d8501de11f8337012a0fa42278076812b0b7c19b8631080e0252058c06d085e10ec05886910c32089415b83c70be606ac0c481930d8502c619b822b07e602c41f484f9089e144c36282290bd1) (ReplayFast.packedGroup 6 0x4002800306d2053c19c83510f4207ac02c877a800b0fcc10f857d000a002c00785db0a1e123c28884850002163c0a380130b350026008800900060052009c23f00dd003e02485e0801b00341018012801b005c0728011001e004c00c800d0bc216bc01185be803310ec11c81b70b31003e1b0800f08261f1400c8445088619c411886488033006400d84410462199a00bc0ed00270044000400f80260eca004c017016500060048001001202cc01082dc800302cc00b8409003a0024059801f009a15dc22180250002104c1b785990b6e0da40da800f0b95009622182dc803f007c010c0090009007e00480b3087e10942f0400986be0d74039800b003a007c2d585ad0b460fbc10784290a1613343fe85a706b2002200fc35d00e6007400f85b70bb20e3401083610bc100861e1823507ca147c0d4857a803f10ec1b085db06c210ec00e820f06ba01cc1f784f906b6173200ec01d0166099c21d859e803b110c2cf401386c2004a00dc4410c81004e20480130022005e22184450bb9004e2088020801f01b40f4400386e6000a006c0110b99002e1ad832c801310ec2d74007887e02ca002c4430165000e1b080548003000c3898001054e09fa000c0030e260004154871880031c5c0008703000a1fc437e400580061c4c00386ff0056006c050800505e20bcc00487150df60a8404282c90016019c08e870080170e4c1c8825c800b001c37f80a1003600ac1c98391034211a400280610b721be403180650df604bc38040018e2e0a6c045837d00021bf40018713000e1bfc00680070dfe0b9c0d0871b08d600e4250801305ad00260018713000e1bfc17882f30f261c52000c71700020df4045829b00061c4c00386ff0072002c09e8471096200241c8838f05e60a1a005c0130e3603dc3f6870080030df4045829b000e1bfc0158039009e0c1c007805d006e0b5c028870100161324000828b08ae078c385400f80061c4c00386ff001b0bcc004c3e70e29000e1c8838d0006002438c8297016e09e405e86fd05ca1c6c0078717057e1be4006870300260df41a783630041003e0048719000e1bfc1c7801d0e02029400780170e29007600180090e320e341c88297017a0b9438d80130641003e007801d05a206b200ec00300121c641c68391052e02f417283830e35005e1bb84970065003e00180090e3202dc05a86fc8013000c1c8838d06061bf40048717001e1c0c1c58017017a0bac1ab871a802f002438b800f0e06038404e83030dfa0a64148871d0e2a02c4054870b03821c12007c0090e2e001c37f83030dfa02840018391071a003c1b983870e360bac231803f0179003e0048717055a007c00386ff005600e41c6826b0e16038c01283150e12106421180890e3a0a640c1400987220e34001829504f20afc37c83030dfa017c175871b0012042c381400987220e34001829504f20afc37c83030dfa007c00386ff014200ac01c8393072201a437d800900e21f440308701000a03c4239845f00f5002604b8026800712b4254847908ba000c1478045052e0a5414c82910e321c5c38e871500121c2400786fd003a024c04c86fb0df20be4144819903360b243838181002e01d2007c467001d007600386ff07260e3c06e80a7006a1c2c0e58706801f001c37f87f7038e077c0f7870a8013000c14c871d052a0f2438b400380121bf400183030e31002600f84a300121c0c001871908da11cc25484670962001c37f802b00720e4c1c8838f01420b8c0d082f1001e011c014801d0df61c2403186f9012e00b43858025012a1c5c1518715059600ba016c0070dfe1fdc0e3816b02ce012c382870705c21c42007c0090e060224043808b0e121be438b80250e16070400787048053001c37f81a105e21fdc0e3802b0072011c00e870900521c440968701091607841b9805b0e1500a604880070dfe1fdc0e380a1038a07343858707034605e40ba871d02da1c1200ec16f02e201aa001c0090e06128c23280070dfe000c37e80a105d200440564003871e001c37f84a9096200cc38a801f09460024381801d0e02119c22e84ad08fa00ac01c802d00a6036c38580830e3a00c4023816b02ce05bc38287070e12050c1d0807502ee06640d187110df60714001802880670bcc0864031810e1f4437c402d803e12a425180090e0600740578700803b119c00386ff005600e41c98391020e029417882f300f20b8c38a81c700c2019c03286fb0df20b4c047807d026e1c4402b870703460574384871d011205c40234009803e12a400386ff00560e4c1c8811d024a1c0437d80a50011001e003870902460072013c26d0e110076381813504b61c42004c06705c5001e003870b024609ac381400781aa141c01c803b0e3200f438380a301aa074c38880310e26109c37e800702c205a40b2871d0e12009c03b809b0122025c38b87030df61be41be8103033a0202003c4270dfa006c0188713014600f4383802d00761c640e3803907260e3c0a88479000e05fc0048709003a1c5c14d8449011602140208702803b0a9c04f80328013028c003817f038e0e4c1c7803d0e0e054422c84270dfa006c018871303a61c44016803b0e3200e40468717054e002412d8702800f071c1c9838f007a1c1c0a8847b08ee00c438980a301aa00ec38c838d0e0a0074021829b053e)) (q (ReplayFast.packedGroup 1 0x1c1ad800580060024002814f0bc10016002835f000d001600185cb000a16dc003835d0b8a100416f8801045e094c006400580160ca2001c43b043e) (ReplayFast.packedGroup 0 0x110002000c00283690bc2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11827 : (runProg 6 (evenMask 217) (s11827,get4 s11827 0) p11827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h26 h32 h64 h78 h79 h90 h96 h106 h111 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u94 := (R (R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96) u126 126)
  have good : Claims4 f s11827 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1496 u94 94) u125 125),(R u57 Z3011 57),(R (R (R Z5181 u86 86) u114 114) u126 126)⟩,⟨(R u4 Z335 4),Z1765,Z3527,(R Z5680 u102 102)⟩,⟨Z662,Z2242,Z3837,(R Z6253 u94 94)⟩,⟨(R u68 Z1012 68),(R u64 Z2474 64),(R Z4770 u78 78),(R Z7759 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u32 Z1514 32),Z3094,Z5295⟩,⟨(R u1 Z389 1),(R u68 Z1848 68),Z3596,Z5751⟩,⟨(R u79 Z737 79),(R u111 Z2325 111),Z3885,Z6733⟩,⟨Z1160,Z2649,(R Z4825 u78 78),Z1160⟩⟩,⟨⟨(R u4 Z155 4),(R u79 Z1591 79),(R u64 (R u32 Z3277 32) 64),(R Z5492 u126 126)⟩,⟨(R u4 Z548 4),Z1942,Z3710,Z5801⟩,⟨(R u1 Z814 1),Z2363,(R Z4322 u102 102),Z7064⟩,⟨(R u26 Z1302 26),(R u53 Z2818 53),(R Z4868 u78 78),(R u26 Z1302 26)⟩⟩,⟨⟨Z175,(R u32 Z1617 32),Z3388,Z5565⟩,⟨(R u68 Z590 68),(R u121 Z2123 121),Z3780,(R (R Z5841 u114 114) u126 126)⟩,⟨Z970,(R u111 (R u79 Z2437 79) 111),Z4618,Z7440⟩,⟨(R u26 Z1396 26),(R u121 Z2933 121),(R (R Z4903 u78 78) u126 126),(R u26 Z1396 26)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 (R u26 Z1501 26) 32),(R u121 Z3026 121),(R Z5220 u126 126)⟩,⟨(R u4 Z351 4),Z1813,Z3534,(R (R Z5705 u102 102) u126 126)⟩,⟨Z666,Z2264,Z3868,(R Z6453 u94 94)⟩,⟨(R u53 Z1027 53),Z2493,(R Z4776 u78 78),(R u53 Z1027 53)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u26 Z1518 26),(R Z3104 u128 128),Z5424⟩,⟨(R u65 Z418 65),(R u68 Z1859 68),Z3632,(R Z5761 u106 106)⟩,⟨(R u79 Z742 79),Z2351,(R (R Z4044 u78 78) u126 126),(R Z6769 u94 94)⟩,⟨Z1182,Z2666,(R (R Z4842 u78 78) u102 102),Z1182⟩⟩,⟨⟨(R u68 Z160 68),(R u79 Z1595 79),Z3319,(R Z5506 u126 126)⟩,⟨(R u4 Z557 4),Z1977,Z3729,(R Z5814 u126 126)⟩,⟨Z887,Z2367,(R Z4374 u102 102),Z7123⟩,⟨Z1347,(R u120 Z2904 120),(R Z4876 u78 78),Z1347⟩⟩,⟨⟨(R u65 Z202 65),(R u64 (R u32 Z1624 32) 64),Z3424,Z5571⟩,⟨(R Z620 u15 15),Z2151,Z3792,Z5846⟩,⟨(R u4 Z980 4),(R u111 (R u79 Z2443 79) 111),Z4663,Z7457⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z5132 u86 86) u102 102) u114 114),(R (R Z1441 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u26 Z1505 26),(R u121 Z3037 121),(R Z5266 u126 126)⟩,⟨(R u68 Z366 68),(R u4 Z1822 4),Z3568,Z5724⟩,⟨Z670,(R Z2291 u106 106),Z3877,(R Z6533 u94 94)⟩,⟨Z1088,(R u57 (R u53 Z2524 53) 57),(R (R Z4782 u78 78) u126 126),Z1088⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u32 Z1554 32),(R u57 (R u53 Z3123 53) 57),Z5463⟩,⟨(R (R Z490 u90 90) u106 106),(R u68 Z1864 68),Z3642,(R (R Z5772 u106 106) u126 126)⟩,⟨(R u111 (R u79 Z747 79) 111),Z2355,(R (R Z4142 u86 86) u102 102),Z6794⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2697 120),(R (R Z4849 u78 78) u106 106),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u68 Z167 68),(R u79 Z1599 79),Z3339,Z5541⟩,⟨(R u4 Z564 4),(R u111 Z2008 111),Z3737,Z5820⟩,⟨Z941,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z4490 u102 102) u114 114),(R Z7238 u94 94)⟩,⟨Z1370,(R u57 Z2918 57),(R Z4884 u78 78),Z1370⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z1659,Z3469,(R Z5584 u126 126)⟩,⟨Z653,Z2189,Z3801,(R (R Z5862 u114 114) u126 126)⟩,⟨(R u4 Z989 4),(R u111 Z2448 111),(R Z4722 u126 126),Z7579⟩,⟨(R (R Z1446 u90 90) u96 96),(R u57 Z2952 57),(R (R Z5163 u86 86) u126 126),(R (R Z1446 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1510,Z3052,Z5284⟩,⟨(R u68 Z373 68),(R u4 Z1834 4),Z3591,(R Z5736 u126 126)⟩,⟨Z676,(R Z2316 u47 47),Z3881,(R Z6549 u94 94)⟩,⟨Z1129,(R Z2582 u54 54),(R (R Z4811 u78 78) u126 126),Z1129⟩⟩,⟨⟨(R u4 Z145 4),(R u32 Z1560 32),(R (R (R Z3259 u119 119) u125 125) u128 128),Z5481⟩,⟨(R Z514 u15 15),Z1929,Z3675,(R Z5794 u126 126)⟩,⟨(R u32 Z772 32),Z2359,(R Z4186 u86 86),(R Z6982 u94 94)⟩,⟨(R u121 Z1276 121),(R u53 Z2731 53),(R (R Z4860 u78 78) u106 106),(R u121 Z1276 121)⟩⟩,⟨⟨(R u68 Z171 68),(R u64 (R u32 Z1613 32) 64),Z3357,(R Z5557 u126 126)⟩,⟨(R u68 Z583 68),(R Z2078 u102 102),Z3756,Z5831⟩,⟨Z964,(R u111 Z2430 111),(R (R Z4566 u106 106) u114 114),Z7349⟩,⟨Z1390,(R u57 Z2927 57),(R (R (R Z4892 u78 78) u114 114) u126 126),Z1390⟩⟩,⟨⟨(R Z302 u15 15),Z1735,Z3498,(R (R Z5664 u102 102) u106 106)⟩,⟨Z657,Z2219,Z3809,(R Z5989 u94 94)⟩,⟨(R u68 Z1004 68),(R u64 Z2470 64),(R (R Z4761 u78 78) u86 86),Z7656⟩,⟨Z1471,(R u57 (R u26 Z2956 26) 57),(R (R Z5172 u86 86) u114 114),Z1471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z1497 u85 85) u94 94) u125 125),(R u57 Z3012 57),(R (R Z5182 u86 86) u114 114)⟩,⟨(R u4 Z339 4),Z1782,Z3530,(R (R Z5685 u102 102) u126 126)⟩,⟨Z663,Z2243,Z3854,(R Z6309 u94 94)⟩,⟨(R u68 Z1013 68),(R u111 Z2482 111),(R Z4773 u78 78),Z7833⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u32 Z1515 32),Z3098,(R Z5296 u126 126)⟩,⟨(R u1 Z392 1),(R u68 Z1853 68),Z3613,(R Z5752 u126 126)⟩,⟨(R u111 (R u79 Z738 79) 111),(R (R Z2346 u101 101) u125 125),Z3886,(R Z6738 u94 94)⟩,⟨Z1161,(R (R Z2660 u113 113) u119 119),(R (R Z4838 u78 78) u102 102),Z1161⟩⟩,⟨⟨(R u4 Z156 4),Z1592,(R u64 (R u32 Z3280 32) 64),Z5493⟩,⟨(R u4 Z551 4),(R Z1948 u54 54),Z3719,(R Z5806 u114 114)⟩,⟨(R u65 Z840 65),Z2364,(R Z4330 u106 106),(R Z7072 u94 94)⟩,⟨(R u26 Z1310 26),(R u53 Z2820 53),(R Z4869 u78 78),(R u26 Z1310 26)⟩⟩,⟨⟨(R u1 Z176 1),(R u64 (R u32 Z1621 32) 64),Z3413,Z5567⟩,⟨(R u68 Z592 68),(R u121 Z2125 121),Z3783,(R Z5842 u114 114)⟩,⟨(R u4 Z973 4),(R u111 (R u79 Z2440 79) 111),(R Z4626 u114 114),(R Z7444 u94 94)⟩,⟨(R u32 Z1399 32),(R u121 Z2937 121),(R Z5072 u86 86),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u32 Z1502 32),(R u121 Z3027 121),Z5228⟩,⟨(R u4 Z352 4),Z1814,Z3543,(R (R Z5707 u102 102) u126 126)⟩,⟨Z667,Z2267,Z3873,(R Z6493 u94 94)⟩,⟨(R u53 Z1032 53),Z2498,(R Z4777 u78 78),(R u53 Z1032 53)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u26 Z1519 26),(R u57 (R u53 Z3110 53) 57),(R Z5429 u126 126)⟩,⟨(R u26 Z459 26),(R u68 Z1860 68),Z3633,(R (R Z5766 u106 106) u126 126)⟩,⟨(R u111 (R u79 Z744 79) 111),Z2352,(R Z4046 u78 78),Z6775⟩,⟨(R u32 Z1184 32),(R Z2689 u56 56),(R (R (R Z4843 u78 78) u102 102) u114 114),(R u32 Z1184 32)⟩⟩,⟨⟨(R u68 Z164 68),(R u79 Z1596 79),Z3331,(R Z5508 u126 126)⟩,⟨(R u4 Z560 4),Z1984,Z3732,Z5815⟩,⟨(R (R Z914 u90 90) u114 114),Z2368,(R Z4382 u106 106),Z7124⟩,⟨Z1349,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z4881 u78 78) u126 126),Z1349⟩⟩,⟨⟨(R u65 Z206 65),(R u64 (R u32 Z1625 32) 64),Z3430,(R Z5576 u114 114)⟩,⟨(R u79 Z639 79),Z2154,Z3793,(R Z5850 u126 126)⟩,⟨(R u4 Z984 4),(R u111 (R u79 Z2445 79) 111),Z4664,Z7475⟩,⟨(R (R Z1442 u90 90) u96 96),(R u57 Z2949 57),(R (R (R Z5136 u86 86) u102 102) u126 126),(R (R Z1442 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u26 Z1506 26),(R u121 Z3038 121),Z5267⟩,⟨(R u68 Z367 68),(R u4 Z1825 4),Z3575,Z5725⟩,⟨Z671,(R Z2292 u106 106),Z3878,(R Z6537 u94 94)⟩,⟨(R Z1098 u54 54),(R u57 (R u53 Z2525 53) 57),(R Z4783 u78 78),(R Z1098 u54 54)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u32 Z1555 32),(R Z3183 u54 54),Z5474⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R u53 Z1874 53),Z3651,(R Z5773 u106 106)⟩,⟨(R u111 (R u79 Z749 79) 111),Z2356,(R (R Z4150 u86 86) u106 106),(R Z6829 u94 94)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2716 u114 114),(R Z4851 u78 78),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u68 Z168 68),(R u64 (R u32 Z1610 32) 64),Z3341,(R Z5544 u106 106)⟩,⟨(R u68 Z577 68),(R u111 Z2021 111),Z3738,(R Z5821 u126 126)⟩,⟨Z943,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z4506 u102 102) u126 126),(R Z7253 u94 94)⟩,⟨Z1373,(R u57 Z2920 57),(R Z4886 u78 78),Z1373⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R u1 Z1663 1),Z3470,(R Z5586 u126 126)⟩,⟨Z654,Z2198,Z3803,(R Z5866 u126 126)⟩,⟨(R u4 Z990 4),Z2454,Z4726,Z7634⟩,⟨Z1447,(R u57 (R u26 Z2953 26) 57),(R Z5164 u86 86),Z1447⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u32 (R u26 Z1511 26) 32),Z3066,Z5285⟩,⟨(R u68 Z377 68),(R u4 Z1836 4),Z3593,(R Z5742 u114 114)⟩,⟨(R u79 Z732 79),(R Z2318 u47 47),Z3882,(R Z6553 u94 94)⟩,⟨Z1135,(R Z2585 u54 54),(R Z4812 u78 78),Z1135⟩⟩,⟨⟨(R u4 Z149 4),(R u32 Z1562 32),(R u64 (R u32 Z3268 32) 64),(R Z5486 u126 126)⟩,⟨(R Z515 u15 15),Z1931,Z3677,Z5795⟩,⟨(R u32 Z774 32),Z2360,(R Z4206 u102 102),(R Z6997 u94 94)⟩,⟨(R u121 Z1277 121),(R u53 Z2732 53),(R (R Z4861 u78 78) u106 106),(R u121 Z1277 121)⟩⟩,⟨⟨(R u68 Z172 68),(R u32 Z1614 32),Z3359,Z5558⟩,⟨(R u68 Z586 68),(R u57 Z2086 57),Z3763,(R Z5835 u126 126)⟩,⟨Z966,(R u111 (R u79 Z2431 79) 111),(R Z4578 u106 106),(R Z7358 u94 94)⟩,⟨Z1393,(R u57 Z2928 57),(R (R Z4893 u78 78) u114 114),Z1393⟩⟩,⟨⟨(R Z303 u15 15),Z1736,Z3500,(R (R Z5665 u102 102) u106 106)⟩,⟨Z658,(R u111 Z2222 111),Z3823,(R Z6061 u94 94)⟩,⟨(R u68 Z1006 68),(R u64 Z2471 64),(R (R (R Z4766 u78 78) u86 86) u126 126),(R Z7693 u94 94)⟩,⟨Z1472,(R u57 Z3002 57),(R Z5175 u86 86),Z1472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z1498 u85 85) u94 94) u125 125),(R u57 Z3013 57),(R (R Z5192 u86 86) u126 126)⟩,⟨(R u4 Z341 4),Z1788,Z3531,(R Z5686 u102 102)⟩,⟨Z664,Z2245,Z3861,(R Z6361 u94 94)⟩,⟨(R u68 Z1015 68),(R u111 Z2485 111),(R (R Z4774 u78 78) u106 106),(R u68 Z1015 68)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u32 Z1516 32),(R Z3101 u128 128),Z5297⟩,⟨(R u1 Z398 1),(R u68 Z1854 68),Z3619,(R (R Z5759 u106 106) u126 126)⟩,⟨(R u111 (R u79 Z740 79) 111),Z2349,(R Z4024 u78 78),Z6744⟩,⟨(R (R Z1179 u85 85) u119 119),(R (R Z2661 u113 113) u119 119),(R (R (R Z4839 u78 78) u102 102) u106 106),(R (R Z1179 u85 85) u119 119)⟩⟩,⟨⟨(R u4 Z157 4),(R u79 Z1593 79),(R u64 (R u32 Z3283 32) 64),(R (R Z5497 u114 114) u126 126)⟩,⟨(R u4 Z554 4),(R Z1949 u54 54),Z3725,(R Z5809 u126 126)⟩,⟨(R u26 Z869 26),Z2365,(R Z4362 u126 126),Z7078⟩,⟨(R u26 Z1311 26),(R u53 Z2821 53),(R (R Z4874 u78 78) u126 126),(R u26 Z1311 26)⟩⟩,⟨⟨(R u1 Z180 1),(R u64 (R u32 Z1622 32) 64),Z3420,Z5569⟩,⟨Z599,Z2147,Z3786,Z5844⟩,⟨(R u4 Z976 4),(R u111 Z2441 111),Z4661,(R Z7448 u94 94)⟩,⟨(R u32 Z1401 32),(R u121 Z2938 121),(R (R Z5100 u86 86) u126 126),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1503 32),(R u121 Z3028 121),(R Z5233 u126 126)⟩,⟨(R u4 Z353 4),Z1815,Z3563,(R Z5716 u106 106)⟩,⟨Z668,(R Z2289 u106 106),Z3875,(R Z6495 u94 94)⟩,⟨(R u53 Z1038 53),(R u57 (R u53 Z2512 53) 57),(R (R Z4778 u78 78) u114 114),(R u53 Z1038 53)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1520,(R u57 (R u53 Z3116 53) 57),(R (R Z5452 u102 102) u126 126)⟩,⟨Z462,(R u68 Z1862 68),Z3639,(R Z5767 u106 106)⟩,⟨(R u79 Z745 79),Z2353,(R Z4048 u78 78),(R Z6783 u94 94)⟩,⟨(R (R Z1229 u86 86) u96 96),Z2690,(R (R (R Z4847 u78 78) u102 102) u126 126),(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨(R u68 Z165 68),Z1597,Z3333,Z5535⟩,⟨(R u4 Z561 4),(R Z1998 u47 47),Z3733,(R Z5816 u126 126)⟩,⟨Z917,(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z4414 u126 126),(R Z7133 u94 94)⟩,⟨Z1358,(R u57 Z2916 57),(R Z4882 u78 78),Z1358⟩⟩,⟨⟨Z236,(R u64 (R u32 Z1626 32) 64),Z3443,(R Z5579 u126 126)⟩,⟨(R u79 Z641 79),Z2159,Z3799,Z5851⟩,⟨(R u4 Z986 4),(R u111 (R u79 Z2446 79) 111),(R (R Z4686 u114 114) u126 126),Z7479⟩,⟨(R (R Z1443 u90 90) u96 96),(R u57 (R u26 Z2950 26) 57),(R (R Z5146 u86 86) u126 126),(R (R Z1443 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u26 Z1507 26),(R u121 Z3040 121),(R (R Z5275 u106 106) u126 126)⟩,⟨(R u68 Z371 68),(R u4 Z1831 4),Z3579,(R Z5730 u126 126)⟩,⟨Z672,(R Z2294 u106 106),Z3879,(R Z6541 u94 94)⟩,⟨(R Z1100 u54 54),Z2576,(R Z4806 u78 78),(R Z1100 u54 54)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u32 Z1557 32),Z3211,(R Z5479 u126 126)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u53 Z1879 53),Z3671,(R (R Z5788 u106 106) u126 126)⟩,⟨(R u111 (R u79 Z750 79) 111),Z2357,(R Z4158 u86 86),(R Z6839 u94 94)⟩,⟨(R u57 Z1248 57),(R u53 Z2728 53),(R Z4852 u78 78),(R u57 Z1248 57)⟩⟩,⟨⟨(R u68 Z169 68),(R u32 Z1611 32),Z3351,(R (R Z5549 u106 106) u126 126)⟩,⟨(R u68 Z580 68),Z2030,Z3739,Z5822⟩,⟨Z958,(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R Z4510 u102 102),(R Z7297 u94 94)⟩,⟨Z1375,(R u57 Z2921 57),(R (R Z4887 u78 78) u126 126),Z1375⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R u65 Z1689 65),Z3471,(R Z5655 u102 102)⟩,⟨Z655,Z2199,Z3806,(R Z5868 u126 126)⟩,⟨(R u68 Z999 68),(R u64 Z2466 64),(R Z4730 u126 126),Z7639⟩,⟨Z1469,(R u57 Z2954 57),(R (R Z5170 u86 86) u126 126),Z1469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u32 (R u26 Z1512 26) 32),(R u64 Z3069 64),(R Z5290 u126 126)⟩,⟨(R u68 Z378 68),(R u4 Z1837 4),Z3594,Z5746⟩,⟨(R u111 (R u79 Z735 79) 111),Z2320,Z3883,(R Z6561 u94 94)⟩,⟨Z1146,Z2634,(R Z4819 u78 78),Z1146⟩⟩,⟨⟨(R u4 Z152 4),Z1568,(R u64 (R u32 Z3271 32) 64),Z5487⟩,⟨(R Z518 u15 15),Z1933,Z3684,Z5799⟩,⟨(R Z780 u15 15),Z2361,(R Z4214 u106 106),Z7053⟩,⟨(R u121 Z1279 121),(R u53 Z2735 53),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u121 Z1279 121)⟩⟩,⟨⟨(R u68 Z173 68),(R u64 (R u32 Z1615 32) 64),Z3382,Z5559⟩,⟨(R u68 Z587 68),(R u57 Z2089 57),Z3775,Z5836⟩,⟨Z967,(R u111 (R u79 Z2434 79) 111),(R (R Z4582 u106 106) u126 126),Z7430⟩,⟨Z1394,(R u57 Z2929 57),(R (R Z4901 u78 78) u126 126),Z1394⟩⟩,⟨⟨Z330,(R (R Z1762 u106 106) u114 114),Z3505,(R (R (R Z5670 u102 102) u106 106) u126 126)⟩,⟨Z659,Z2224,Z3830,(R Z6129 u94 94)⟩,⟨(R u68 Z1008 68),Z2472,(R (R Z4767 u78 78) u86 86),Z7701⟩,⟨Z1473,(R u57 Z3003 57),(R (R Z5176 u86 86) u126 126),Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1499 u85 85) u125 125),(R u57 Z3015 57),Z5215⟩,⟨(R u4 Z345 4),Z1789,Z3533,(R (R Z5691 u102 102) u126 126)⟩,⟨Z665,Z2254,Z3866,(R Z6409 u94 94)⟩,⟨(R u68 Z1016 68),Z2491,(R Z4775 u78 78),(R u68 Z1016 68)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u26 Z1517 26),(R Z3103 u128 128),(R Z5312 u126 126)⟩,⟨(R u65 Z415 65),(R u68 Z1857 68),Z3620,(R Z5760 u106 106)⟩,⟨(R u111 (R u79 Z741 79) 111),Z2350,(R (R Z4042 u78 78) u126 126),Z6764⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z2665 u113 113) u119 119),(R (R Z4841 u78 78) u102 102),(R (R Z1181 u85 85) u119 119)⟩⟩,⟨⟨(R u4 Z158 4),Z1594,Z3317,(R Z5498 u114 114)⟩,⟨(R u4 Z555 4),(R Z1950 u54 54),Z3727,Z5810⟩,⟨(R u26 Z882 26),Z2366,Z4366,(R Z7118 u94 94)⟩,⟨Z1341,(R u53 Z2822 53),(R Z4875 u78 78),Z1341⟩⟩,⟨⟨(R u1 Z186 1),(R u32 Z1623 32),Z3422,(R Z5570 u126 126)⟩,⟨Z609,Z2149,Z3789,(R Z5845 u126 126)⟩,⟨(R u4 Z978 4),(R u111 (R u79 Z2442 79) 111),Z4662,(R Z7449 u94 94)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R u121 Z2944 121),(R Z5108 u86 86),(R u32 (R u26 Z1407 26) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1504 32),(R u121 Z3036 121),Z5261⟩,⟨(R u68 Z361 68),Z1818,Z3566,(R Z5723 u126 126)⟩,⟨Z669,(R Z2290 u106 106),Z3876,Z6517⟩,⟨Z1082,(R u57 (R u53 Z2518 53) 57),(R Z4781 u78 78),Z1082⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1553,(R u57 (R u53 Z3122 53) 57),(R Z5462 u126 126)⟩,⟨(R (R Z487 u78 78) u90 90),(R u68 Z1863 68),Z3641,(R Z5771 u106 106)⟩,⟨(R u111 (R u79 Z746 79) 111),Z2354,(R Z4122 u86 86),Z6789⟩,⟨Z1235,(R Z2692 u56 56),(R (R Z4848 u78 78) u102 102),Z1235⟩⟩,⟨⟨(R u68 Z166 68),(R u79 Z1598 79),Z3337,(R Z5540 u126 126)⟩,⟨(R u4 Z563 4),(R Z2003 u47 47),Z3735,Z5818⟩,⟨Z935,(R (R (R Z2396 u78 78) u102 102) u106 106),Z4418,Z7141⟩,⟨Z1363,(R u57 Z2917 57),(R (R Z4883 u78 78) u114 114),Z1363⟩⟩,⟨⟨Z248,(R u32 Z1627 32),Z3458,Z5580⟩,⟨(R Z650 u78 78),Z2161,Z3800,(R Z5852 u126 126)⟩,⟨(R u4 Z987 4),(R u111 (R u79 Z2447 79) 111),(R Z4690 u114 114),(R Z7512 u94 94)⟩,⟨(R Z1444 u90 90),(R u57 Z2951 57),(R Z5147 u86 86),(R Z1444 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1509,(R u121 Z3041 121),(R Z5283 u126 126)⟩,⟨(R u68 Z372 68),(R u4 Z1833 4),Z3589,Z5731⟩,⟨Z675,Z2295,Z3880,(R Z6545 u94 94)⟩,⟨(R Z1101 u54 54),(R Z2581 u54 54),(R Z4810 u78 78),(R Z1101 u54 54)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u32 Z1558 32),(R Z3237 u47 47),Z5480⟩,⟨Z509,(R u53 Z1885 53),Z3674,Z5789⟩,⟨(R u111 (R u79 Z751 79) 111),Z2358,(R (R Z4182 u86 86) u126 126),(R Z6844 u94 94)⟩,⟨(R u121 Z1274 121),(R u53 Z2729 53),(R (R Z4857 u78 78) u126 126),(R u121 Z1274 121)⟩⟩,⟨⟨(R u68 Z170 68),(R u32 Z1612 32),Z3355,Z5552⟩,⟨(R u68 Z581 68),Z2032,Z3741,(R Z5827 u114 114)⟩,⟨Z961,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R Z4562 u106 106),Z7303⟩,⟨Z1384,(R u57 Z2926 57),(R Z4888 u78 78),Z1384⟩⟩,⟨⟨Z281,Z1729,Z3489,(R (R Z5661 u102 102) u126 126)⟩,⟨Z656,(R Z2210 u47 47),Z3808,(R Z5872 u126 126)⟩,⟨(R u68 Z1002 68),Z2467,(R (R Z4754 u78 78) u86 86),(R Z7648 u94 94)⟩,⟨Z1470,(R u57 (R u26 Z2955 26) 57),(R Z5171 u86 86),Z1470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u32 (R u26 Z1513 26) 32),Z3072,Z5291⟩,⟨(R u68 Z379 68),(R u4 Z1838 4),Z3595,(R Z5750 u126 126)⟩,⟨(R u79 Z736 79),(R Z2321 u47 47),Z3884,Z6732⟩,⟨Z1151,Z2639,(R (R Z4824 u78 78) u126 126),Z1151⟩⟩,⟨⟨(R u4 Z154 4),Z1590,(R u64 (R u32 Z3274 32) 64),Z5491⟩,⟨(R u79 Z538 79),Z1937,Z3686,(R Z5800 u126 126)⟩,⟨(R (R Z810 u78 78) u96 96),Z2362,(R Z4246 u126 126),(R Z7058 u94 94)⟩,⟨(R u121 Z1280 121),(R (R u53 Z2736 53) u54 54),(R (R Z4867 u78 78) u106 106),(R u121 Z1280 121)⟩⟩,⟨⟨(R u68 Z174 68),(R u64 (R u32 Z1616 32) 64),Z3384,(R Z5564 u126 126)⟩,⟨(R u68 Z589 68),(R u57 Z2095 57),Z3778,(R Z5837 u126 126)⟩,⟨Z968,(R u111 (R u79 Z2436 79) 111),(R Z4586 u106 106),(R Z7434 u94 94)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R u121 Z2930 121),(R Z4902 u78 78),(R u32 (R u26 Z1395 26) 32)⟩⟩,⟨⟨Z334,(R (R (R Z1764 u102 102) u106 106) u114 114),Z3506,(R (R Z5678 u102 102) u126 126)⟩,⟨Z660,Z2239,Z3833,(R Z6193 u94 94)⟩,⟨(R u68 Z1010 68),(R u64 Z2473 64),(R Z4769 u78 78),(R Z7737 u94 94)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u57 Z3010 57),(R Z5177 u86 86),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11827 ok11827)
