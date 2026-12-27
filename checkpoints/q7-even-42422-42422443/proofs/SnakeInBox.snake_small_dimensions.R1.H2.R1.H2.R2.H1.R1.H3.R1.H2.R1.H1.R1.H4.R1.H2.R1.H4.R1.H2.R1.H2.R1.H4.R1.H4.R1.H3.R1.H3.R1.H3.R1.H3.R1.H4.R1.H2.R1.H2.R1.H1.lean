import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s24462 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98964973010996) (lf 999920076172542012) (lf 155653)) (node (lf 15637749927) (lf 136353804124246) (lf 15637749927) (lf 15637749927)) (node (lf 136904298930329) (lf 1135020364251758670) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548160517701820) (lf 6936669403027247153164) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812045835) (lf 1135026961187028997) (lf 1812045835) (lf 1812045835)) (node (lf 12416622745) (lf 1008926169741606958) (lf 12416622745) (lf 12416622745)) (node (lf 15101321433) (lf 1022401787203895308) (lf 15101321433) (lf 15101321433)) (node (lf 3309873) (lf 7305793436785970806798) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 117653516009500) (lf 1237015) (lf 1237015)) (node (lf 5973286983) (lf 981896874993221686) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1022424877619511318) (lf 2056429) (lf 2056429)) (node (lf 3424615) (lf 990879889018322966) (lf 3424615) (lf 3424615))) (node (node (lf 1237135) (lf 112162266251316) (lf 1237135) (lf 1237135)) (node (lf 1843401) (lf 1026938369496236090) (lf 1843401) (lf 1843401)) (node (lf 1859763) (lf 138003474677808) (lf 1859763) (lf 1859763)) (node (lf 12080021509) (lf 8191183119025716002848) (lf 12080021509) (lf 12080021509)))) (node (node (node (lf 1335443) (lf 112155286781957) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 15301853284) (lf 1450033) (lf 1450033)) (node (lf 121510733439131) (lf 1117019159478976596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3416479) (lf 6936723446222775697420) (lf 3416479) (lf 3416479))) (node (node (lf 918813498284261508) (lf 125353386295396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 68723570810909) (lf 1035926877187260468) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280612) (lf 1130484879860072462) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 6789095454835348815892) (lf 3359035) (lf 3359035))) (node (node (lf 5972893717) (lf 113258154016796) (lf 5972893717) (lf 5972893717)) (node (lf 5167996995) (lf 136347495596086) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 1130525562596212762) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 1843361) (lf 14630469686) (lf 1843361) (lf 1843361)) (node (lf 12544308436063486623812) (lf 7896134317226884448332) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 138003474776124) (lf 16980549861) (lf 16980549861)) (node (lf 14362001413) (lf 6789149506826970382372) (lf 14362001413) (lf 14362001413)))) (node (node (node (lf 1171591) (lf 113255335444485) (lf 1171591) (lf 1171591)) (node (lf 33538930286613) (lf 117653515976750) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553499295948) (lf 9150621006130030886998) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277077) (lf 990900779068473356) (lf 3277077) (lf 3277077))) (node (node (lf 1187983) (lf 14362001436) (lf 1187983) (lf 1187983)) (node (lf 13624713411) (lf 8412643138097551884340) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1130512367651176462) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440975) (lf 8191093040436098662420) (lf 3440975) (lf 3440975))) (node (node (lf 32437539397651) (lf 119855223881756) (lf 32437539397651) (lf 32437539397651)) (node (lf 14832738507) (lf 123153758814262) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 1022408385884373028) (lf 16040911055) (lf 16040911055)) (node (lf 3473791) (lf 6789194537325686030362) (lf 3473791) (lf 3473791))) (node (node (lf 99517145063587) (lf 16912449594) (lf 99517145063587) (lf 99517145063587)) (node (lf 122610110882003) (lf 1035940072937799756) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 999917872787210328) (lf 2039929) (lf 2039929)) (node (lf 1032197) (lf 8560118003799113007142) (lf 1032197) (lf 1032197)))) (node (node (node (lf 1187975) (lf 981902375571374166) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 981897974504865838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025162959) (lf 8486529217773582450784) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326241) (lf 8191029986742780477454) (lf 3326241) (lf 3326241))) (node (node (lf 12013723795) (lf 1135006070465789980) (lf 12013723795) (lf 12013723795)) (node (lf 56630687899719) (lf 981883683269722164) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 1022424877485293588) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391835) (lf 8191201126827155750932) (lf 3391835) (lf 3391835))) (node (node (lf 33537319477261) (lf 12080021550) (lf 33537319477261) (lf 33537319477261)) (node (lf 14966972615) (lf 112158642372666) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 1022425978204897318) (lf 811059) (lf 811059)) (node (lf 112155286536197) (lf 990882088712699936) (lf 112155286536197) (lf 112155286536197))) (node (node (lf 126455112851590) (lf 125358150811726) (lf 126455112851590) (lf 126455112851590)) (node (lf 9076798002144061472918) (lf 8265123242996786741326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 6124985642184786214924) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 9060728878) (lf 8560181059691454447664) (lf 9060728878) (lf 9060728878))))) (node (node (node (node (lf 286739) (lf 119855827861558) (lf 999920076843630662) (lf 286739)) (node (lf 12416589993) (lf 125358956118106) (lf 12416589993) (lf 12416589993)) (node (lf 1117012018962432152) (lf 1135024762163740756) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523849849) (lf 8559982881516640485388) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476770955) (lf 1026943867054456837) (lf 11476770955) (lf 11476770955)) (node (lf 16711622825) (lf 1026943867054456878) (lf 16711622825) (lf 16711622825)) (node (lf 15101304993) (lf 1022413881831981068) (lf 15101304993) (lf 15101304993)) (node (lf 3506485) (lf 990910674807488526) (lf 3506485) (lf 3506485))) (node (node (lf 10256777044238889312262) (lf 138546787074076) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7047159881) (lf 112158642372662) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 124809334931478) (lf 2056431) (lf 2056431)) (node (lf 3359083) (lf 7305658333195195957270) (lf 3359083) (lf 3359083))) (node (node (lf 999887088542466190) (lf 119858847760436) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5839167571) (lf 1117012562409111610) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 1022425979412856888) (lf 8389599349) (lf 8389599349)) (node (lf 1089590) (lf 8191201133424225517600) (lf 1089590) (lf 1089590)))) (node (node (node (lf 106501) (lf 125353386082362) (lf 106501) (lf 106501)) (node (lf 1450129) (lf 138555109113976) (lf 1450129) (lf 1450129)) (node (lf 9224371956933029609626) (lf 138546921832532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 6936768482219049484300) (lf 3178761) (lf 3178761))) (node (node (lf 9961448974183116652550) (lf 1135043453861691397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548465) (lf 963869282075623476) (lf 1548465) (lf 1548465)) (node (lf 9003074083391570215076) (lf 1130491476929937422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 8191048004439824875540) (lf 3506491) (lf 3506491))) (node (node (lf 10268893333) (lf 136347495596060) (lf 10268893333) (lf 10268893333)) (node (lf 13893214411) (lf 1008923970718318646) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 1130500274231050272) (lf 16980484325) (lf 16980484325)) (node (lf 3219847) (lf 1044956069896192022) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 16643981366) (lf 11208532131) (lf 11208532131)) (node (lf 12544308434414017740820) (lf 112158642438220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 124809335308356) (lf 8523817079) (lf 8523817079)) (node (lf 15033475168) (lf 990893084097576996) (lf 15033475168) (lf 15033475168)))) (node (node (node (lf 139271) (lf 1026933971449659397) (lf 139271) (lf 139271)) (node (lf 93091568025198314593337364) (lf 8456159278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701915) (lf 1135024762298269782) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 999920072951316492) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 15435874332) (lf 11879587985) (lf 11879587985)) (node (lf 8338874188302428700867) (lf 981883680853753908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 1022439170734014478) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 6789194534027151147028) (lf 3391829) (lf 3391829))) (node (node (lf 10404368996933625331722) (lf 1135030259721961500) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13758931085) (lf 125352782102582) (lf 13758931085) (lf 13758931085)) (node (lf 1941737) (lf 1022424878559035428) (lf 1941737) (lf 1941737)) (node (lf 3277185) (lf 990893083426488346) (lf 3277185) (lf 3277185))) (node (node (lf 8412526037914533249156) (lf 117661435084876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 135804653084887) (lf 963883575726997582) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032761) (lf 138003609256030) (lf 8121032761) (lf 8121032761)) (node (lf 98964972404782) (lf 8191246172719034187814) (lf 98964972404782) (lf 98964972404782)))) (node (node (node (lf 1253509) (lf 1026938371845161046) (lf 1253509) (lf 1253509)) (node (lf 31339772698647) (lf 113258154016814) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070935) (lf 1135030259856408672) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 8191048001141289992206) (lf 3309861) (lf 3309861))) (node (node (lf 7748434236364146507923) (lf 113254932594716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821732469624815622) (lf 9150620987438333214772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 124809334915092) (lf 893027) (lf 893027)) (node (lf 3539291) (lf 8191246162823429537812) (lf 3539291) (lf 3539291))) (node (node (lf 14966595739) (lf 13825065006) (lf 14966595739) (lf 14966595739)) (node (lf 8781650092016033906830) (lf 1008919572671742010) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056437) (lf 138003474595878) (lf 2056437) (lf 2056437)) (node (lf 9060384796) (lf 6936723457217891975200) (lf 9060384796) (lf 9060384796))) (node (node (lf 3288670247) (lf 14362001492) (lf 3288670247) (lf 3288670247)) (node (lf 66526426882133) (lf 981897976920883278) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507)) (node (lf 98964972453940) (lf 990895284463042616) (lf 98964972453940) (lf 98964972453940))))) (node (node (node (node (lf 1335429) (lf 125353386082358) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 14630764634) (lf 3959808043) (lf 3959808043)) (node (lf 12765696389844703002698) (lf 119855223881812) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 211114689265784) (lf 6936696424625011425292) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 13624270987) (lf 1135030260460388448) (lf 13624270987) (lf 13624270987)) (node (lf 11585104750433446281242) (lf 1135033558256893998) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843875) (lf 1022425976460066828) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 5903633724897170210836) (lf 3424567) (lf 3424567))) (node (node (lf 963853893275631750) (lf 1135019264605519900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012103) (lf 1008919572671742006) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1044959918186889238) (lf 1859755) (lf 1859755)) (node (lf 3539307) (lf 7969822184643240591382) (lf 3539307) (lf 3539307))) (node (node (lf 1297054836503805968) (lf 136351522422836) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 138003474743352) (lf 8389566549) (lf 8389566549)) (node (lf 1105978) (lf 8560172043696106668064) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1155205) (lf 112155823800325) (lf 1155205) (lf 1155205)) (node (lf 3959873587) (lf 98959939239982) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218715) (lf 981902374967394390) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 138547525828732) (lf 1187857) (lf 1187857)) (node (lf 1450145) (lf 1135006070465839156) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798886) (lf 1022413881966198798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 6493974571253223391252) (lf 3195205) (lf 3195205))) (node (node (lf 10805780629) (lf 1008923970718318620) (lf 10805780629) (lf 10805780629)) (node (lf 14698504387) (lf 1135024762163740726) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 1022424878290599968) (lf 8523735143) (lf 8523735143)) (node (lf 3441021) (lf 6789122479731647971354) (lf 3441021) (lf 3441021))) (node (node (lf 12013854883) (lf 13825065018) (lf 12013854883) (lf 12013854883)) (node (lf 52232775720983) (lf 9150566957436944203852) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1022435875957178438) (lf 8523800663) (lf 8523800663)) (node (lf 15301927012) (lf 8191246171619522560036) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 598021) (lf 123154362794068) (lf 598021) (lf 598021)) (node (lf 103915996995749) (lf 136347495383086) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909938767) (lf 1008926171754922074) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 6789068429939049660430) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 138546786975772) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115941660810297348) (lf 98964502904884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257893) (lf 1022401787740766228) (lf 15638257893) (lf 15638257893)) (node (lf 3539285) (lf 8191147083631627206676) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236565) (lf 1135032458745249820) (lf 18143888236565) (lf 18143888236565)) (node (lf 8707854107422429315212) (lf 1135043453861691446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723297968) (lf 124809335046180) (lf 130857723297968) (lf 130857723297968)) (node (lf 1089564) (lf 8191246166121964421146) (lf 1089564) (lf 1089564))) (node (node (lf 56628540153895) (lf 126457528238156) (lf 56628540153895) (lf 56628540153895)) (node (lf 135804250415255) (lf 1135020364117213262) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 6493893502061884063756) (lf 136905775456473) (lf 136905775456473)) (node (lf 117656804573230) (lf 8560289140584953397286) (lf 117656804573230) (lf 117656804573230)))) (node (node (node (lf 1384593) (lf 1135024762902249558) (lf 1384593) (lf 1384593)) (node (lf 1515577) (lf 136347495596078) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1135032458879664228) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 990879888481452046) (lf 3309863) (lf 3309863))) (node (node (lf 83417800140907063963435012) (lf 125351036895260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 1135006070600597556) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 1022401787874983958) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 1044956069761974292) (lf 3375461) (lf 3375461))) (node (node (lf 14966595727) (lf 15033172014) (lf 14966595727) (lf 14966595727)) (node (lf 13893214353) (lf 113258154016826) (lf 13893214353) (lf 13893214353)) (node (lf 2056439) (lf 1022418282294476848) (lf 2056439) (lf 2056439)) (node (lf 125353386082332) (lf 6789194540624220913696) (lf 125353386082332) (lf 125353386082332))) (node (node (lf 3825541157) (lf 15435874388) (lf 3825541157) (lf 3825541157)) (node (lf 103972048137830297584074776) (lf 1008919574685155406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 8559955859918876213260) (lf 2056411) (lf 2056411)) (node (lf 98961684070407) (lf 8191327247407931654200) (lf 98961684070407) (lf 98961684070407))))) (node (node (node (node (lf 1597575) (lf 138546787041285) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 15033417824) (lf 26941189316623) (lf 26941189316623)) (node (lf 104576584825607806998102042) (lf 123153758814292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 8560009903114404757516) (lf 3195139) (lf 3195139))) (node (node (lf 9887580933094851559428) (lf 1117018059967332359) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548349) (lf 918833285130797108) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 1022439170599796748) (lf 1859747) (lf 1859747)) (node (lf 3227961) (lf 8191029990041315360788) (lf 3227961) (lf 3227961))) (node (node (lf 3825410071) (lf 981897974504865820) (lf 3825410071) (lf 3825410071)) (node (lf 1908937) (lf 113258154016822) (lf 1908937) (lf 1908937)) (node (lf 9224444023323630321834) (lf 1022420479841370138) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391859) (lf 8191201127926667378710) (lf 3391859) (lf 3391859))) (node (node (lf 1297089471455625232) (lf 13690830902) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698569923) (lf 125352782102586) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 1130511271226540092) (lf 7852433461) (lf 7852433461)) (node (lf 13825515598) (lf 990910676015448096) (lf 13825515598) (lf 13825515598)))) (node (node (node (lf 122887) (lf 1026932871938015237) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 1116991671687872558) (lf 12148170899) (lf 12148170899)) (node (lf 123160135155916) (lf 1008923972731666518) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244303) (lf 7969840193544191967244) (lf 3244303) (lf 3244303))) (node (node (lf 2214731789) (lf 475164) (lf 2214731789) (lf 2214731789)) (node (lf 12416589985) (lf 8265060178308352278580) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394310) (lf 1130506870092955662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 990879888884105236) (lf 3342663) (lf 3342663))) (node (node (lf 14563942553) (lf 117656200593436) (lf 14563942553) (lf 14563942553)) (node (lf 1495254455082893380) (lf 1026943867054456886) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8523735087) (lf 138003474546720) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 8191075029336124031002) (lf 3359103) (lf 3359103))) (node (node (lf 55528894308389) (lf 15033172026) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232641372183) (lf 8486511192379956658252) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 124809335472216) (lf 7986667575) (lf 7986667575)) (node (lf 16644087928) (lf 7969786164642314584102) (lf 16644087928) (lf 16644087928)))) (node (node (node (lf 335897) (lf 136348502523988) (lf 335897) (lf 335897)) (node (lf 134702591025301) (lf 1135019264605519918) (lf 134702591025301) (lf 134702591025301)) (node (lf 12913288357932669026390) (lf 1035947769519194202) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3211553) (lf 5903633721598635327502) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 1008905279020367900) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 8412697181293080428596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 1022418280415428628) (lf 15638257833) (lf 15638257833)) (node (lf 3227993) (lf 8191183112428646236180) (lf 3227993) (lf 3227993))) (node (node (lf 33537051025429) (lf 126452293746716) (lf 33537051025429) (lf 33537051025429)) (node (lf 12322920488879339946054) (lf 963882476215304250) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 974947) (lf 1130504672680280102) (lf 974947) (lf 974947)) (node (lf 98964972404764) (lf 1044956070164627482) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 88859811120682653817520134) (lf 13825114190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061571270) (lf 8412679181188222074958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 5534689831825006821388) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 125353386082350) (lf 990895283926171696) (lf 125353386082350) (lf 125353386082350)))) (node (node (node (lf 1646761) (lf 1026940570734198874) (lf 1646761) (lf 1646761)) (node (lf 11511025036863824265240) (lf 1008923970718318638) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288929) (lf 1022395190134030348) (lf 6510288929) (lf 6510288929)) (node (lf 3178801) (lf 990888684574605326) (lf 3178801) (lf 3178801))) (node (node (lf 83572884127876) (lf 8456159260) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466157489772093574) (lf 138546787074102) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1130494776001740822) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 6125039690877872898070) (lf 3506533) (lf 3506533))) (node (node (lf 14966546583) (lf 16912449582) (lf 14966546583) (lf 14966546583)) (node (lf 1695889) (lf 138546787287098) (lf 1695889) (lf 1695889)) (node (lf 2056419) (lf 1130511270421233712) (lf 2056419) (lf 2056419)) (node (lf 138547525812252) (lf 8191147090228696973344) (lf 138547525812252) (lf 138547525812252))) (node (node (lf 7046897705) (lf 119861129461846) (lf 7046897705) (lf 7046897705)) (node (lf 123709622509721) (lf 1026933973194670158) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104127525053) (lf 5903651734897633214476) (lf 139104127525053) (lf 139104127525053)) (node (lf 1026919677798285317) (lf 7969885255928744820796) (lf 1026919677798285317) (lf 1026919677798285317)))))) (node (node (node (node (node (lf 155655) (lf 98965107228724) (lf 990900782826569796) (lf 155655)) (node (lf 11879653541) (lf 138552827412566) (lf 11879653541) (lf 11879653541)) (node (lf 1117015867454570696) (lf 981902372551442516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9335178535360133824700) (lf 7969687071156861091852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1812062219) (lf 1135026961791287386) (lf 1812062219) (lf 1812062219)) (node (lf 16711622837) (lf 1117012562409111598) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 1022405085738827788) (lf 15101321377) (lf 15101321377)) (node (lf 3375413) (lf 8560172033800502018062) (lf 3375413) (lf 3375413))) (node (node (lf 10256632912558071889926) (lf 119852807700508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7047028807) (lf 1008918473160097846) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022425977131155478) (lf 1941707) (lf 1941707)) (node (lf 3457383) (lf 8191075027137100775446) (lf 3457383) (lf 3457383))) (node (node (lf 14966513807) (lf 113261777895476) (lf 14966513807) (lf 14966513807)) (node (lf 1843345) (lf 1117010363385823290) (lf 1843345) (lf 1843345)) (node (lf 1728691) (lf 1130525564072607792) (lf 1728691) (lf 1728691)) (node (lf 12080685108) (lf 7231970441589584003104) (lf 12080685108) (lf 12080685108)))) (node (node (node (lf 1597587) (lf 113254932627461) (lf 1597587) (lf 1597587)) (node (lf 1369121227842846736) (lf 136354877866086) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733373595) (lf 126452293746772) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 7969741114352389636108) (lf 3482023) (lf 3482023))) (node (node (lf 112159649513604) (lf 1135033558995271782) (lf 112159649513604) (lf 112159649513604)) (node (lf 16980091061) (lf 98964502659124) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076771388835266596) (lf 1022399588314824718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 6936669407425293664276) (lf 3391803) (lf 3391803))) (node (node (lf 3825475609) (lf 117653516222492) (lf 3825475609) (lf 3825475609)) (node (lf 6107537483) (lf 138546787287094) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 1022407286104293408) (lf 1941733) (lf 1941733)) (node (lf 3424633) (lf 990910675344359446) (lf 3424633) (lf 3424633))) (node (node (lf 15100813465) (lf 15033172022) (lf 15100813465) (lf 15100813465)) (node (lf 12544182333624451366932) (lf 8043708269816829296716) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549813) (lf 1130525564877914172) (lf 16980549813) (lf 16980549813)) (node (lf 14630469637) (lf 8191102056431446442020) (lf 14630469637) (lf 14630469637)))) (node (node (node (lf 1237127) (lf 963883575726948357) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 119852807667758) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 9298194958719975735382) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 8191246158425383026700) (lf 3293461) (lf 3293461))) (node (node (lf 10805715085) (lf 14630469660) (lf 10805715085) (lf 10805715085)) (node (lf 14161584323) (lf 9150512901047276126260) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1022435872199081998) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 6936723450620822208532) (lf 3457359) (lf 3457359))) (node (node (lf 32437539397643) (lf 1026943867054456860) (lf 32437539397643) (lf 32437539397643)) (node (lf 13758980237) (lf 1035953265466703926) (lf 13758980237) (lf 13758980237)) (node (lf 1958121) (lf 1022413883442593828) (lf 1958121) (lf 1958121)) (node (lf 3506559) (lf 990888685379911706) (lf 3506559) (lf 3506559))) (node (node (lf 125906229436579) (lf 1032250) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311441748167) (lf 9298276018015710412876) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440164409) (lf 1130525566756962392) (lf 66528440164409) (lf 66528440164409)) (node (lf 1089662) (lf 990895283255083046) (lf 1089662) (lf 1089662)))) (node (node (node (lf 1253511) (lf 1008923973335646294) (lf 1253511) (lf 1253511)) (node (lf 9002839869819446395028) (lf 1008919572671741998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321431) (lf 9298185957018279116896) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 5903651735997144842254) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 98964502642716) (lf 14161207443) (lf 14161207443)) (node (lf 47834057990211) (lf 9298167918430513791028) (lf 47834057990211) (lf 47834057990211)) (node (lf 16712016073) (lf 1130511268542185492) (lf 16712016073) (lf 16712016073)) (node (lf 3440987) (lf 990899680093700116) (lf 3440987) (lf 3440987))) (node (node (lf 33537050976269) (lf 442414) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893165199) (lf 113255335444538) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 1130512369261789222) (lf 679987) (lf 679987)) (node (lf 112159246352412) (lf 8191093047033168429088) (lf 112159246352412) (lf 112159246352412))) (node (node (lf 126455045701766) (lf 136353267253326) (lf 126455045701766) (lf 126455045701766)) (node (lf 9076798001593970114710) (lf 8486484171881704013902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121530463204868280) (lf 6493920523659648335884) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 98964972421172) (lf 990910677089189936) (lf 98964972421172) (lf 98964972421172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794038) (lf 8560289158177139441734) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 126458467762266) (lf 15637815465) (lf 15637815465)) (node (lf 9150593986187843141784) (lf 117656200593492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523849825) (lf 6125039685380314759180) (lf 8523849825) (lf 8523849825))) (node (node (lf 13624254603) (lf 1026943869269082208) (lf 13624254603) (lf 13624254603)) (node (lf 16711622809) (lf 1135030259721961518) (lf 16711622809) (lf 16711622809)) (node (lf 15101272225) (lf 1022418279878557708) (lf 15101272225) (lf 15101272225)) (node (lf 3522869) (lf 8191327224318187470862) (lf 3522869) (lf 3522869))) (node (node (lf 118207768879251) (lf 8456192028) (lf 118207768879251) (lf 118207768879251)) (node (lf 13490512069) (lf 113255335444534) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 138003474464790) (lf 1958091) (lf 1958091)) (node (lf 3391851) (lf 8191102048734865047574) (lf 3391851) (lf 3391851))) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 1135026961187029050) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 1130512370469748792) (lf 8121131093) (lf 8121131093)) (node (lf 1105974) (lf 7305793446681575456800) (lf 1105974) (lf 1105974)))) (node (node (node (lf 172037) (lf 136348502523962) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 16644030584) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 8265123247394833252438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529))) (node (node (lf 9961593089371192508422) (lf 1135043454599921784) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1548449) (lf 981883680853540916) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 1022407284896333838) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8559982885914686996500) (lf 3522875) (lf 3522875))) (node (node (lf 10805780631) (lf 138546787287068) (lf 10805780631) (lf 10805780631)) (node (lf 13758980291) (lf 1026938369496236086) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1022418281220735008) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 8560289131788860375062) (lf 3375485) (lf 3375485))) (node (node (lf 11476967587) (lf 16912449590) (lf 11476967587) (lf 11476967587)) (node (lf 12544308436063486509076) (lf 8486466156383682871372) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 138003474841668) (lf 8121147479) (lf 8121147479)) (node (lf 15301640197) (lf 8191183121224739258404) (lf 15301640197) (lf 15301640197)))) (node (node (node (lf 139269) (lf 1135020364855738446) (lf 139269) (lf 139269)) (node (lf 93091568007182266614972436) (lf 113254932627502) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690001999) (lf 8412724223781565628506) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 1044956069225103372) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 16643981340) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1130525561790906382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 6936768486617095995412) (lf 3424597) (lf 3424597))) (node (node (lf 14698111123) (lf 123153758814236) (lf 14698111123) (lf 14698111123)) (node (lf 14832738445) (lf 1117019159478976566) (lf 14832738445) (lf 14832738445)) (node (lf 15906709681) (lf 1130511269615927332) (lf 15906709681) (lf 15906709681)) (node (lf 3309953) (lf 8191183115727181119514) (lf 3309953) (lf 3309953))) (node (node (lf 1026919682161262724) (lf 119860458373196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 122610110881943) (lf 981897974504915022) (lf 122610110881943) (lf 122610110881943)) (node (lf 8120901689) (lf 127558584336488) (lf 8120901689) (lf 8120901689)) (node (lf 98965106622510) (lf 990910676418101286) (lf 98965106622510) (lf 98965106622510)))) (node (node (node (lf 1384581) (lf 1035945571099918422) (lf 1384581) (lf 1384581)) (node (lf 11437512781245968695334) (lf 117653516222510) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14967070927) (lf 9150621013826612281444) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 6493974567954688507918) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 5637586972) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 9298194940028278063156) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 1022439171136667668) (lf 893003) (lf 893003)) (node (lf 3162463) (lf 990910675210141716) (lf 3162463) (lf 3162463))) (node (node (lf 1319063) (lf 688174) (lf 1319063) (lf 1319063)) (node (lf 13893214409) (lf 1026933971449659450) (lf 13893214409) (lf 13893214409)) (node (lf 2007267) (lf 1022439172344627238) (lf 2007267) (lf 2007267)) (node (lf 117656804573212) (lf 7969741125347505913888) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 3825541159) (lf 14630469716) (lf 3825541159) (lf 3825541159)) (node (lf 66526963769431) (lf 8412724217184495861838) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 7969660049559096819724) (lf 1007707) (lf 1007707)) (node (lf 918833285130780677) (lf 8191237175415384080440) (lf 918833285130780677) (lf 918833285130780677))))) (node (node (node (node (lf 1138823) (lf 126452763508790) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 125359358771296) (lf 3959775267) (lf 3959775267)) (node (lf 12765696389844703002650) (lf 1026943867054456916) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 211114689265760) (lf 7969714092754625363980) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 11476885643) (lf 123154363039840) (lf 11476885643) (lf 11476885643)) (node (lf 11585104750433446215706) (lf 1135043453861691438) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876195) (lf 1022435872064864268) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 6789077440436839301140) (lf 3473719) (lf 3473719))) (node (node (lf 1253401) (lf 112158642372636) (lf 1253401) (lf 1253401)) (node (lf 1646789) (lf 1026933971449659446) (lf 1646789) (lf 1646789)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 7305757412386998288406) (lf 3285391) (lf 3285391))) (node (node (lf 10625756950164750401552) (lf 138550545711156) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698602707) (lf 1135030259721961530) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 1130525564609478712) (lf 8389566517) (lf 8389566517)) (node (lf 13690830853) (lf 990900780410650656) (lf 13690830853) (lf 13690830853)))) (node (node (node (lf 1220741) (lf 963882476215304197) (lf 1220741) (lf 1220741)) (node (lf 3959840803) (lf 927840484519739438) (lf 3959840803) (lf 3959840803)) (node (lf 139103053766861) (lf 8412724221582542372950) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195149) (lf 990893082486964236) (lf 3195149) (lf 3195149))) (node (node (lf 1140973581) (lf 376860) (lf 1140973581) (lf 1140973581)) (node (lf 12685090993) (lf 98964502691892) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 1130500273023090702) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 6789122476433113088020) (lf 3162439) (lf 3162439))) (node (node (lf 12416393365) (lf 1026938369496236060) (lf 12416393365) (lf 12416393365)) (node (lf 14698504331) (lf 117656200593462) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 1022425977802244128) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 6936696432321592819738) (lf 3473789) (lf 3473789))) (node (node (lf 12013887651) (lf 688186) (lf 12013887651) (lf 12013887651)) (node (lf 48934106488855) (lf 9298140910026889052236) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 124809335324742) (lf 8523800631) (lf 8523800631)) (node (lf 15435874309) (lf 8191327236412815376420) (lf 15435874309) (lf 15435874309)))) (node (node (node (lf 204817) (lf 125351037140997) (lf 204817) (lf 204817)) (node (lf 103915996995733) (lf 138546787074094) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364451415) (lf 9298185953719744233562) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 7969660050658608447502) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 8456093724) (lf 1812111379) (lf 1812111379)) (node (lf 125907840311491) (lf 8043744285419708792884) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1022405086275698708) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408215) (lf 6936804515414115024916) (lf 3408215) (lf 3408215))) (node (node (lf 18143888236557) (lf 125352782102556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695823) (lf 136347898544182) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 1044959919126413348) (lf 958563) (lf 958563)) (node (lf 1105948) (lf 990910675612794906) (lf 1105948) (lf 1105948))) (node (node (lf 56628540203047) (lf 136353133035596) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211661586583) (lf 113258154065998) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 6789041407241773760524) (lf 136905641238745) (lf 136905641238745)) (node (lf 119852807602181) (lf 990893084902883376) (lf 119852807602181) (lf 119852807602181)))) (node (node (node (lf 1646737) (lf 117656804900950) (lf 1646737) (lf 1646737)) (node (lf 31339772813353) (lf 138546787287086) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338137) (lf 1117019159881777254) (lf 6510338137) (lf 6510338137)) (node (lf 3408175) (lf 8191075022739054264334) (lf 3408175) (lf 3408175))) (node (node (lf 83418980732527781374738436) (lf 126450682740764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7896134315035445444742) (lf 117653516009526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1022405086409916438) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 8560289130689348747284) (lf 3391845) (lf 3391845))) (node (node (lf 1826977) (lf 15301640238) (lf 1826977) (lf 1826977)) (node (lf 15101190345) (lf 117653516222522) (lf 15101190345) (lf 15101190345)) (node (lf 2023651) (lf 1130504673351368752) (lf 2023651) (lf 2023651)) (node (lf 126452897726492) (lf 6936768493214165762080) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 7046766629) (lf 16643981396) (lf 7046766629) (lf 7046766629)) (node (lf 103972048137830297449857048) (lf 8486529207877977800782) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072701) (lf 5682272791614206427148) (lf 2072701) (lf 2072701)) (node (lf 98965106884660) (lf 999920075904106552) (lf 98965106884660) (lf 98965106884660))))) (node (node (node (node (lf 1204363) (lf 138547525812278) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 126459138850916) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610379350227) (lf 1117018059967332436) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260675) (lf 7231862344203410636812) (lf 3260675) (lf 3260675))) (node (node (lf 81000833945388945089052676) (lf 1135032459349426276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504349) (lf 927840484519755828) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 1130525561656688652) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 5903651739295679725588) (lf 3277113) (lf 3277113))) (node (node (lf 5972893719) (lf 1008919572671741980) (lf 5972893719) (lf 5972893719)) (node (lf 15638143177) (lf 123151745450038) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1022424877887946778) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 990899680227917846) (lf 3424627) (lf 3424627))) (node (node (lf 10625756950164750401552) (lf 13825065014) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698569875) (lf 1135043453861691450) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1130512370738184252) (lf 16980582645) (lf 16980582645)) (node (lf 688133) (lf 999920074293493792) (lf 688133) (lf 688133)))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 188423) (lf 188423)) (node (lf 98968060313746) (lf 1135006070465789998) (lf 98968060313746) (lf 98968060313746)) (node (lf 138553499295962) (lf 8486529212276024311894) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260687) (lf 990895281510252556) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 13690830876) (lf 3288473613) (lf 3288473613)) (node (lf 103366442483872) (lf 8412634130898297126964) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394278) (lf 1022424877082640398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440973) (lf 8191075026037589147668) (lf 3440973) (lf 3440973))) (node (node (lf 14564139161) (lf 1008926169741606940) (lf 14564139161) (lf 14564139161)) (node (lf 1495237412451287052) (lf 1035951066443415606) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449731119) (lf 1022439171941974048) (lf 7449731119) (lf 7449731119)) (node (lf 3383707) (lf 7969741122048971030554) (lf 3383707) (lf 3383707))) (node (node (lf 10773132748219717271556) (lf 15301640250) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 103367511432038939215151174) (lf 1008918475173527628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 138003475005528) (lf 16712130791) (lf 16712130791)) (node (lf 16912449541) (lf 8191147093527231856678) (lf 16912449541) (lf 16912449541)))) (node (node (node (lf 598057) (lf 138546787287045) (lf 598057) (lf 598057)) (node (lf 103915996881045) (lf 112158642372654) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195735) (lf 9298276025712291807322) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 6124994650483552600078) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 1026919677798285340) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878448541828) (lf 8486484157588052852788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915945) (lf 846758100450377748) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277145) (lf 7231970434992514236436) (lf 3277145) (lf 3277145))) (node (node (lf 33537051025421) (lf 1135043453861691420) (lf 33537051025421) (lf 33537051025421)) (node (lf 12322920488879339945998) (lf 1008918473160097850) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974931) (lf 1022420480646676518) (lf 974931) (lf 974931)) (node (lf 98965106622492) (lf 6493992592248802672672) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 92370185240710) (lf 117661569302606) (lf 92370185240710) (lf 92370185240710)) (node (lf 8191327264458147414166) (lf 9150548944137946316878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933496) (lf 5682263784414951669772) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 138546786975749) (lf 8191201142220318539824) (lf 138546786975749) (lf 138546786975749)))) (node (node (node (lf 7379454317793767374980) (lf 1026940570868416602) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11511308765289750265880) (lf 1117010363385823278) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025212121) (lf 1130481581190922252) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 7305739393590442262542) (lf 3211569) (lf 3211569))) (node (node (lf 810731505810817156) (lf 112155286781980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466157489704943750) (lf 8456192054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 1130500273559961622) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539301) (lf 6493974572352735019030) (lf 3539301) (lf 3539301))) (node (node (lf 1269903) (lf 1032238) (lf 1269903) (lf 1269903)) (node (lf 1679561) (lf 8456405050) (lf 1679561) (lf 1679561)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403)) (node (lf 8926511132) (lf 6936804522011184791584) (lf 8926511132) (lf 8926511132))) (node (node (lf 11342766245) (lf 123159664394326) (lf 11342766245) (lf 11342766245)) (node (lf 136903762043081) (lf 1035941172449427534) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054703836) (lf 6125012663782550487052) (lf 1139548161054703836) (lf 1139548161054703836)) (node (lf 1026919680013271092) (lf 8191246184813662093372) (lf 1026919680013271092) (lf 1026919680013271092)))))) (node (node (node (node (node (lf 155659) (lf 3892756485) (lf 999920076709412932) (lf 155659)) (node (lf 12416524453) (lf 14362329174) (lf 12416524453) (lf 12416524453)) (node (lf 1008925627905540248) (lf 1008923970718318676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800687) (lf 990876589812301836) (lf 8523800687) (lf 8523800687))) (node (node (lf 9597722763) (lf 1135026961925505114) (lf 9597722763) (lf 9597722763)) (node (lf 136901614280873) (lf 1135026961187029038) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101305049) (lf 1022407284762116108) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 7969885230639977381902) (lf 3424565) (lf 3424565))) (node (node (lf 10256777027746147745798) (lf 123151745237020) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286981) (lf 1035940071326974006) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1130512368188047382) (lf 1941675) (lf 1941675)) (node (lf 3309929) (lf 7231862349700968775702) (lf 3309929) (lf 3309929))) (node (node (lf 1826967) (lf 12080283700) (lf 1826967) (lf 1826967)) (node (lf 1008919579920498832) (lf 1135024762163740730) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9224480056518695862450) (lf 1022420481854636088) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 12080701492) (lf 7969840204539308245024) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1597603) (lf 123154362794042) (lf 1597603) (lf 1597603)) (node (lf 167129056083984) (lf 138553901154406) (lf 167129056083984) (lf 167129056083984)) (node (lf 9224371956933029675210) (lf 1135043453861691476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 990883186882166796) (lf 3514795) (lf 3514795))) (node (node (lf 112159850864772) (lf 126452763705446) (lf 112159850864772) (lf 112159850864772)) (node (lf 16912982196) (lf 918833285130829876) (lf 16912982196) (lf 16912982196)) (node (lf 9003074085041039229124) (lf 1130485979371716622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7969687075554907602964) (lf 3440955) (lf 3440955))) (node (node (lf 5972959257) (lf 123151745450012) (lf 5972959257) (lf 5972959257)) (node (lf 5167996939) (lf 8456405046) (lf 5167996939) (lf 5167996939)) (node (lf 2072813) (lf 1022408385615937568) (lf 2072813) (lf 2072813)) (node (lf 3449251) (lf 8191327228716233981974) (lf 3449251) (lf 3449251))) (node (node (lf 15100813457) (lf 15301640246) (lf 15100813457) (lf 15100813457)) (node (lf 12544308436063486623764) (lf 9150512914241415659596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547829) (lf 1022425980218163268) (lf 16443547829) (lf 16443547829)) (node (lf 14630821978) (lf 990888686051000356) (lf 14630821978) (lf 14630821978)))) (node (node (node (lf 1368199) (lf 963883579015348302) (lf 1368199) (lf 1368199)) (node (lf 33538661720085) (lf 123151745204270) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690034775) (lf 9298276023513268551766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 990910674673270796) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 15033171996) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 9298086853637220974644) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 124809334865934) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490127) (lf 990883187419037716) (lf 3490127) (lf 3490127))) (node (node (lf 50031738724379) (lf 1035951066443415580) (lf 50031738724379) (lf 50031738724379)) (node (lf 121509793849485) (lf 1117018059967332406) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040927409) (lf 1022418281489170468) (lf 16040927409) (lf 16040927409)) (node (lf 3539327) (lf 8191147086930162090010) (lf 3539327) (lf 3539327))) (node (node (lf 810740302977712260) (lf 113263388508236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 119311441748119) (lf 1117004866230616140) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131065) (lf 1044959922616074328) (lf 8121131065) (lf 8121131065)) (node (lf 1032199) (lf 8191201136722760400934) (lf 1032199) (lf 1032199)))) (node (node (node (lf 1384583) (lf 1026938369496236037) (lf 1384583) (lf 1384583)) (node (lf 9002857884217955877012) (lf 1117005965339246638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321423) (lf 1026943868799320160) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 6789095451536813932558) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 3892756508) (lf 12013756563) (lf 12013756563)) (node (lf 56630687948871) (lf 9298185932829023305780) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016041) (lf 1022425976996937748) (lf 16712016041) (lf 16712016041)) (node (lf 3473755) (lf 8191237155624174780436) (lf 3473755) (lf 3473755))) (node (node (lf 10478020865789331144716) (lf 475182) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14966972559) (lf 963883575726948410) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 1022435873809694758) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 113254932381701) (lf 6494001599448057430048) (lf 113254932381701) (lf 113254932381701))) (node (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 1777753) (lf 9150566958536455831630) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 6789068428839538032652) (lf 2056315) (lf 2056315)) (node (lf 98965106638900) (lf 8191327243009885143088) (lf 98965106638900) (lf 98965106638900))))) (node (node (node (node (lf 1138821) (lf 125351036895237) (lf 999920078051590232) (lf 1138821)) (node (lf 15637881001) (lf 136354072559706) (lf 15637881001) (lf 15637881001)) (node (lf 1117015867454455960) (lf 1117012562409111636) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817057) (lf 6493974566855176880140) (lf 8523817057) (lf 8523817057))) (node (node (lf 10403045515) (lf 1026943869403299936) (lf 10403045515) (lf 10403045515)) (node (lf 1116994424494424216) (lf 123153758814254) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1013431976714764448) (lf 1022420478901846028) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359031) (lf 999920073085534222) (lf 3359031) (lf 3359031))) (node (node (lf 14429659287) (lf 963882476215304220) (lf 14429659287) (lf 14429659287)) (node (lf 1646791) (lf 963883575726948406) (lf 1646791) (lf 1646791)) (node (lf 1958059) (lf 1022439171270885398) (lf 1958059) (lf 1958059)) (node (lf 3457387) (lf 7969786155846221561878) (lf 3457387) (lf 3457387))) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704933443) (lf 119855223881786) (lf 5704933443) (lf 5704933443)) (node (lf 8121131061) (lf 1022435875017654328) (lf 8121131061) (lf 8121131061)) (node (lf 475141) (lf 990899680899006496) (lf 475141) (lf 475141)))) (node (node (node (lf 303109) (lf 138547525812282) (lf 303109) (lf 303109)) (node (lf 3691421747) (lf 16912466044) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 990888684440387596) (lf 3227913) (lf 3227913))) (node (node (lf 13892706443) (lf 136348502573176) (lf 13892706443) (lf 13892706443)) (node (lf 1515697) (lf 1008905279020417076) (lf 1515697) (lf 1515697)) (node (lf 57731273252903) (lf 1022408384407977998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 8456405020) (lf 12416393367) (lf 12416393367)) (node (lf 14698520779) (lf 1035945568885194806) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 1022420480244023328) (lf 16980484301) (lf 16980484301)) (node (lf 3391869) (lf 6125039693076896153626) (lf 3391869) (lf 3391869))) (node (node (lf 12013838499) (lf 1032246) (lf 12013838499) (lf 12013838499)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1022439174357893188) (lf 8121147447) (lf 8121147447)) (node (lf 15301910628) (lf 990895283120865316) (lf 15301910628) (lf 15301910628)))) (node (node (node (lf 204805) (lf 113258758389838) (lf 204805) (lf 204805)) (node (lf 93091568025196665124454420) (lf 119852807700526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825498701911) (lf 9150593986731289870426) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 8560289126291302236172) (lf 3293463) (lf 3293463))) (node (node (lf 1450129) (lf 16912449564) (lf 1450129) (lf 1450129)) (node (lf 55531042054213) (lf 1026919677798547508) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 1044959917650018318) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473749) (lf 7969786154746709934100) (lf 3473749) (lf 3473749))) (node (node (lf 14698111115) (lf 1035953265466703900) (lf 14698111115) (lf 14698111115)) (node (lf 15906480269) (lf 1135033558256894006) (lf 15906480269) (lf 15906480269)) (node (lf 1941681) (lf 1022425978070679588) (lf 1941681) (lf 1941681)) (node (lf 3342721) (lf 7969840201240773361690) (lf 3342721) (lf 3342721))) (node (node (lf 1026919682362613892) (lf 123158993305676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 135804250415303) (lf 1035941170838667342) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 1044959923018727518) (lf 66527500640313) (lf 66527500640313)) (node (lf 9060139054) (lf 8191327237512327004198) (lf 9060139054) (lf 9060139054)))) (node (node (node (lf 1646725) (lf 1117010364392734806) (lf 1646725) (lf 1646725)) (node (lf 11437512781245968695318) (lf 119852807913518) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14967038159) (lf 1035953267077333092) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 6789122473134578204686) (lf 3227943) (lf 3227943))) (node (node (lf 46731190542357) (lf 119852807667740) (lf 46731190542357) (lf 46731190542357)) (node (lf 118211393151171) (lf 9298276004821570879540) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 1130525562193559572) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 8191327227616722354196) (lf 3318163) (lf 3318163))) (node (node (lf 14966595735) (lf 14362001454) (lf 14966595735) (lf 14966595735)) (node (lf 15101190349) (lf 1117005965339246650) (lf 15101190349) (lf 15101190349)) (node (lf 2007251) (lf 1130525563401519142) (lf 2007251) (lf 2007251)) (node (lf 123151744991239) (lf 990883188224344096) (lf 123151744991239) (lf 123151744991239))) (node (node (lf 7046766631) (lf 15033172052) (lf 7046766631) (lf 7046766631)) (node (lf 66526963769429) (lf 9150593980134220103758) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 990873291277369356) (lf 1007675) (lf 1007675)) (node (lf 927840488210939956) (lf 8191246182614638837816) (lf 927840488210939956) (lf 927840488210939956))))) (node (node (node (node (lf 1204359) (lf 126452897726518) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 136354475212896) (lf 3959775243) (lf 3959775243)) (node (lf 12765696389844702937114) (lf 1035951066443415636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 211114555015264) (lf 990879888347234316) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 13624369291) (lf 1035953267547095140) (lf 13624369291) (lf 13624369291)) (node (lf 94905178115550791936065562) (lf 136347898544174) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 124809334849548) (lf 1892579) (lf 1892579)) (node (lf 3506487) (lf 7969669061156398088212) (lf 3506487) (lf 3506487))) (node (node (lf 1677910037) (lf 113255335444508) (lf 1677910037) (lf 1677910037)) (node (lf 14564270277) (lf 1117005965339246646) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 1022408385213284378) (lf 2056363) (lf 2056363)) (node (lf 3482023) (lf 7969840199041750106134) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455658008) (lf 12080627764) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14430134467) (lf 123153758814266) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 1044959920468590648) (lf 7852564565) (lf 7852564565)) (node (lf 13691297868) (lf 8191246169420499304480) (lf 13691297868) (lf 13691297868)))) (node (node (node (lf 1351813) (lf 981896874993221637) (lf 1351813) (lf 1351813)) (node (lf 3959840787) (lf 98961684070446) (lf 3959840787) (lf 3959840787)) (node (lf 139103322218701) (lf 8486511197877514797142) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260685) (lf 8191183108030599725068) (lf 3260685) (lf 3260685))) (node (node (lf 2214731791) (lf 12080021532) (lf 2214731791) (lf 2214731791)) (node (lf 12685090977) (lf 7600977391653600460852) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 1022418280012775438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 6936696429023057936404) (lf 3211591) (lf 3211591))) (node (node (lf 14563877013) (lf 1035945568885194780) (lf 14563877013) (lf 14563877013)) (node (lf 8043708269824413548682) (lf 1008926169741606966) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 1022435873407041568) (lf 7449927727) (lf 7449927727)) (node (lf 3506557) (lf 7969714100451206758426) (lf 3506557) (lf 3506557))) (node (node (lf 8338730055520019054755) (lf 14362001466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232641470535) (lf 981896877409255500) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 1022439174492110918) (lf 7986798679) (lf 7986798679)) (node (lf 15436128358) (lf 8560289139485441769508) (lf 15436128358) (lf 15436128358)))) (node (node (node (lf 335889) (lf 125353251864660) (lf 335889) (lf 335889)) (node (lf 103916265447573) (lf 927853678659469358) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451407) (lf 1026940570264436826) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 990873291411587086) (lf 3440925) (lf 3440925))) (node (node (lf 1812127763) (lf 918833285130780700) (lf 1812127763) (lf 1812127763)) (node (lf 918844288368394372) (lf 9150548929844295155764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016103) (lf 1022407285298987028) (lf 16712016103) (lf 16712016103)) (node (lf 3424599) (lf 7969822183543728963604) (lf 3424599) (lf 3424599))) (node (node (lf 33537319477275) (lf 1117019159478976540) (lf 33537319477275) (lf 33537319477275)) (node (lf 43435743043599) (lf 138546921832502) (lf 43435743043599) (lf 43435743043599)) (node (lf 958547) (lf 1130500274633703462) (lf 958547) (lf 958547)) (node (lf 9060073500) (lf 8560262112390119358490) (lf 9060073500) (lf 9060073500))) (node (node (lf 88858040197222780681601030) (lf 138552156323916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 135804653068487) (lf 8043744299713359953998) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641107641) (lf 7969633027961332547596) (lf 136905641107641) (lf 136905641107641)) (node (lf 119855827861550) (lf 8191183127821809025072) (lf 119855827861550) (lf 119855827861550)))) (node (node (node (lf 1384601) (lf 1008926172358901850) (lf 1384601) (lf 1384601)) (node (lf 31339772813337) (lf 8456405038) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690018337) (lf 1135033558391292006) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457327) (lf 7305649321597894688782) (lf 3457327) (lf 3457327))) (node (node (lf 83418980840614172431630340) (lf 136347495350300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486430125394151096454) (lf 123151745237046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 1022407285433204758) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 5903651740395191353366) (lf 3424613) (lf 3424613))) (node (node (lf 10403111055) (lf 15435874350) (lf 10403111055) (lf 10403111055)) (node (lf 1695945) (lf 123151745450042) (lf 1695945) (lf 1695945)) (node (lf 2023635) (lf 1130506872374657072) (lf 2023635) (lf 2023635)) (node (lf 136348502523932) (lf 7969786161343779700768) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 3825606697) (lf 16912449620) (lf 3825606697) (lf 3825606697)) (node (lf 123709622509769) (lf 9150611994532729618510) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 5903633720499123699724) (lf 14020088513050675347516) (lf 14020088513050675347516)) (node (lf 981883680853491717) (lf 8560289150480558047288) (lf 981883680853491717) (lf 981883680853491717))))) (node (node (node (node (lf 1335435) (lf 8926511158) (lf 1335435) (lf 1335435)) (node (lf 11142328842871013457958) (lf 136354743648356) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610379350219) (lf 1135032458745249876) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 990882087370522636) (lf 3293443) (lf 3293443))) (node (node (lf 9887797112474236461060) (lf 1135032459483644004) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 68723570860085) (lf 98961684086836) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 1044959917515800588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 6125012668180596998164) (lf 3309881) (lf 3309881))) (node (node (lf 2214797333) (lf 1117005965339246620) (lf 2214797333) (lf 2214797333)) (node (lf 1663051) (lf 125351037141046) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 124809334964250) (lf 8389501029) (lf 8389501029)) (node (lf 3473779) (lf 8191237156723686408214) (lf 3473779) (lf 3473779))) (node (node (lf 1319065) (lf 688182) (lf 1319065) (lf 1319065)) (node (lf 48933972369477) (lf 136347898544186) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 1130522266342981692) (lf 16712114405) (lf 16712114405)) (node (lf 1089620) (lf 1044956070567280672) (lf 1089620) (lf 1089620)))) (node (node (node (lf 319495) (lf 1135019264605519877) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 98964502642734) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520908) (lf 9150611998930776129622) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293455) (lf 8191201122429109239820) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 13825064988) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 7896134304032744914996) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1130511268139532302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 7231862348601457147924) (lf 3457357) (lf 3457357))) (node (node (lf 7969822190145161576596) (lf 1117012562409111580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12249124496039062568972) (lf 1117015860944044086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958119) (lf 1130525562998865952) (lf 1958119) (lf 1958119)) (node (lf 3408255) (lf 990883187821690906) (lf 3408255) (lf 3408255))) (node (node (lf 10773348921001831055364) (lf 15435874362) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103367511432038939215151126) (lf 1026932873683042380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 999917871176597592) (lf 16712130775) (lf 16712130775)) (node (lf 16912523388) (lf 8560081975002093977638) (lf 16912523388) (lf 16912523388)))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936804533563976614036) (lf 113255335444526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123710025195727) (lf 1117012562812010586) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 7305586271203111387150) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 1035926877187244060) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878649892996) (lf 9150566944242804670516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16712016101) (lf 1022420479438716948) (lf 16712016101) (lf 16712016101)) (node (lf 3342681) (lf 7969840197942238478356) (lf 3342681) (lf 3342681))) (node (node (lf 18143888187405) (lf 136347898544156) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893198023) (lf 1117004865827602490) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 1130506871703568422) (lf 974899) (lf 974899)) (node (lf 9060139036) (lf 6789140497428692369440) (lf 9060139036) (lf 9060139036))) (node (node (lf 1035920284480454790) (lf 119860592590926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9076798002144061571222) (lf 9298122896727891165262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 5903624713299868942348) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 138547525812270) (lf 7305793455477668479024) (lf 138547525812270) (lf 138547525812270)))) (node (node (node (lf 1138699) (lf 1035947770123173978) (lf 1138699) (lf 1138699)) (node (lf 11511308765289616048152) (lf 1135024762163740718) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321437) (lf 1022398488668962828) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 990895281644470286) (lf 3244337) (lf 3244337))) (node (node (lf 98966046916740) (lf 113254932627484) (lf 98966046916740) (lf 98966046916740)) (node (lf 1646665) (lf 927853678659469366) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 1022418280549646358) (lf 1958125) (lf 1958125)) (node (lf 3359079) (lf 6789122477532624715798) (lf 3359079) (lf 3359079))) (node (node (lf 14966546575) (lf 12080037940) (lf 14966546575) (lf 14966546575)) (node (lf 1843405) (lf 981902372551442490) (lf 1843405) (lf 1843405)) (node (lf 2056371) (lf 1022435874480783408) (lf 2056371) (lf 2056371)) (node (lf 9060728860) (lf 7969822190140798730272) (lf 9060728860) (lf 9060728860))) (node (node (lf 11879653543) (lf 125358687682646) (lf 11879653543) (lf 11879653543)) (node (lf 136903762043033) (lf 9298276019115222040654) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139548161054703804) (lf 6493947545257412608012) (lf 1139548161054703804) (lf 1139548161054703804)) (node (lf 1035926879268028468) (lf 990910677894496316) (lf 1035926879268028468) (lf 1035926879268028468)))))) (node (node (node (node (node (lf 286731) (lf 113254932594693) (lf 1044956072983199812) (lf 286731)) (node (lf 15637749925) (lf 123159932829786) (lf 15637749925) (lf 15637749925)) (node (lf 1117015867454570648) (lf 1117010363385823316) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529118) (lf 8191048000041778364428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403029131) (lf 119855828156506) (lf 10403029131) (lf 10403029131)) (node (lf 136901614280857) (lf 119855223881774) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890961569) (lf 1022408384273760268) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473717) (lf 8560181040999756775438) (lf 3473717) (lf 3473717))) (node (node (lf 84023517546404981246148614) (lf 125351036928028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047028805) (lf 1135019264605519926) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1022435872735952918) (lf 1958115) (lf 1958115)) (node (lf 3342697) (lf 8191093041535610290198) (lf 3342697) (lf 3342697))) (node (node (lf 1826959) (lf 117659824472116) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1026940568519524410) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1022424879901212728) (lf 2007157) (lf 2007157)) (node (lf 442373) (lf 990895282852429856) (lf 442373) (lf 442373)))) (node (node (node (lf 7158066364012550996100) (lf 125353251864634) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450153) (lf 15436071014) (lf 1450153) (lf 1450153)) (node (lf 9224371956933029675162) (lf 136347898544212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 6789194529629104635916) (lf 3383707) (lf 3383707))) (node (node (lf 43433863553039) (lf 126452897923174) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548473) (lf 927840484519788596) (lf 1548473) (lf 1548473)) (node (lf 9003074085041039229092) (lf 1022405085873045518) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 990876590349172756) (lf 3473723) (lf 3473723))) (node (node (lf 5973155865) (lf 126450682986524) (lf 5973155865) (lf 5973155865)) (node (lf 6107553867) (lf 981902372551442486) (lf 6107553867) (lf 6107553867)) (node (lf 1941709) (lf 1022413883174158368) (lf 1941709) (lf 1941709)) (node (lf 3187075) (lf 999920073622405142) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 15435874358) (lf 2617548835) (lf 2617548835)) (node (lf 102762974708232082422267924) (lf 927853681880711244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 1022435875822960708) (lf 2023543) (lf 2023543)) (node (lf 15033171973) (lf 8191147092427720228900) (lf 15033171973) (lf 15033171973)))) (node (node (node (lf 1630343) (lf 1008919575289135182) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 138546787041326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690034767) (lf 1117010363788755030) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 8191327223218675843084) (lf 3211543) (lf 3211543))) (node (node (lf 1187981) (lf 15301640220) (lf 1187981) (lf 1187981)) (node (lf 14161600707) (lf 927840487741177908) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 138003474399246) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 8191102047635353419796) (lf 3375445) (lf 3375445))) (node (node (lf 50031738707987) (lf 1117015860944044060) (lf 50031738707987) (lf 50031738707987)) (node (lf 14832738501) (lf 1135032458745249846) (lf 14832738501) (lf 14832738501)) (node (lf 1958065) (lf 1022420480512458788) (lf 1958065) (lf 1958065)) (node (lf 3178881) (lf 6936804518712649908250) (lf 3178881) (lf 3178881))) (node (node (lf 1026913085091496068) (lf 13690896460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 122610110881991) (lf 1135019264740130892) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 124809469722718) (lf 8121032793) (lf 8121032793)) (node (lf 1106046) (lf 8191237165519779430438) (lf 1106046) (lf 1106046)))) (node (node (node (lf 1646727) (lf 1026938371710943318) (lf 1646727) (lf 1646727)) (node (lf 9002857885867424645268) (lf 1135020364117164078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245099727) (lf 9298194964217533874272) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 990876589946519566) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 112155286749212) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 1026919679543509044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150634525732254580904) (lf 1022435872601735188) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490139) (lf 990900779605344276) (lf 3490139) (lf 3490139))) (node (node (lf 1319067) (lf 13690830894) (lf 1319067) (lf 1319067)) (node (lf 16040714383) (lf 981897974504865850) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 124809335062566) (lf 2023669) (lf 2023669)) (node (lf 113258757996572) (lf 6789149504627947126816) (lf 113258757996572) (lf 113258757996572))) (node (node (lf 2751782949) (lf 13825458254) (lf 2751782949) (lf 2751782949)) (node (lf 53332287348821) (lf 9298140911126400680014) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 6936642381429482881036) (lf 1024123) (lf 1024123)) (node (lf 98959939239941) (lf 999920075367235632) (lf 98959939239941) (lf 98959939239941))))) (node (node (node (node (lf 1204357) (lf 125353251864630) (lf 1044957174105440350) (lf 1204357)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 1135026961187029076) (lf 1794139) (lf 1794139)) (node (lf 8389599329) (lf 6789122472035066576908) (lf 8389599329) (lf 8389599329))) (node (node (lf 11476787339) (lf 1035951068658057312) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446281258) (lf 125352782102574) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 1022424876948422668) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 5682272796012252938260) (lf 3408183) (lf 3408183))) (node (node (lf 14429642899) (lf 1117004865827602460) (lf 14429642899) (lf 14429642899)) (node (lf 14564270279) (lf 981897974504865846) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1130525562327777302) (lf 1859787) (lf 1859787)) (node (lf 3506539) (lf 8191147084731138834454) (lf 3506539) (lf 3506539))) (node (node (lf 53328528777233) (lf 126455917625396) (lf 53328528777233) (lf 53328528777233)) (node (lf 5704933395) (lf 1026943867054456890) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 124809335210040) (lf 8389566565) (lf 8389566565)) (node (lf 1089594) (lf 8191237162221244547104) (lf 1089594) (lf 1089594)))) (node (node (node (lf 565253) (lf 9060728890) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 98959670804526) (lf 3959857203) (lf 3959857203)) (node (lf 123709890977997) (lf 9298140915524447191126) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260681) (lf 8191147079233580695564) (lf 3260681) (lf 3260681))) (node (node (lf 927820697673220230) (lf 138546921832453) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515681) (lf 1026919677798334516) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798918) (lf 1130494775464869902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 981902372551442460) (lf 14563877015) (lf 14563877015)) (node (lf 14698537163) (lf 1117010363385823286) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1130506871300915232) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 6493974574551758274586) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 13690830906) (lf 11476983971) (lf 11476983971)) (node (lf 52232775721031) (lf 963882478899740748) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1044959921273897028) (lf 8523800679) (lf 8523800679)) (node (lf 15301640199) (lf 8191237164420267802660) (lf 15301640199) (lf 15301640199)))) (node (node (node (lf 335877) (lf 123154228576340) (lf 335877) (lf 335877)) (node (lf 103916265447603) (lf 123151745237038) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825498701903) (lf 9298167939321234718810) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 5903624714399380570126) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 1032220) (lf 1204243) (lf 1204243)) (node (lf 55531042086981) (lf 1035926877187506228) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757233557544) (lf 1022399588717477908) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3490133) (lf 990888684977258516) (lf 3490133) (lf 3490133))) (node (node (lf 119857170497674) (lf 1117018059967332380) (lf 119857170497674) (lf 119857170497674)) (node (lf 121509793800333) (lf 126452293746742) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908913) (lf 1022435873675477028) (lf 1908913) (lf 1908913)) (node (lf 229381) (lf 990895282449776666) (lf 229381) (lf 229381))) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 1117005965339295822) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 5903597691702104670220) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 113258757996590) (lf 999920074696146982) (lf 113258757996590) (lf 113258757996590)))) (node (node (node (lf 1253521) (lf 1135024762163740677) (lf 1253521) (lf 1253521)) (node (lf 11437512780695877238806) (lf 123151745450030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973774) (lf 9298276031209849946212) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260711) (lf 7969714093854136991758) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 123151745204252) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023044291) (lf 1116991672091082804) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 1044959918052671508) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 999920073488187412) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 14630469678) (lf 1319055) (lf 1319055)) (node (lf 1695949) (lf 1135020364117164090) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 1044959919260631078) (lf 2007219) (lf 2007219)) (node (lf 123154362794012) (lf 8191102054232423186464) (lf 123154362794012) (lf 123154362794012))) (node (node (lf 3288670245) (lf 15301640276) (lf 3288670245) (lf 3288670245)) (node (lf 103971162662587912732344344) (lf 9298167932724164952142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 8191020978444014092300) (lf 2072827) (lf 2072827)) (node (lf 98961684070405) (lf 990910677626060856) (lf 98961684070405) (lf 98961684070405))))) (node (node (node (node (lf 1335431) (lf 136348502523958) (lf 1335431) (lf 1335431)) (node (lf 11476942986) (lf 138553498501216) (lf 11476942986) (lf 11476942986)) (node (lf 12765696388194831515674) (lf 1135030259721961556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 8191075021639542636556) (lf 3162371) (lf 3162371))) (node (node (lf 7453250302387237781643) (lf 1035953267681312868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104749883086422042) (lf 138546921832494) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 138003474382860) (lf 1859779) (lf 1859779)) (node (lf 3211577) (lf 990874391325884436) (lf 3211577) (lf 3211577))) (node (node (lf 2214797335) (lf 963883575726948380) (lf 2214797335) (lf 2214797335)) (node (lf 1777865) (lf 1135020364117164086) (lf 1777865) (lf 1777865)) (node (lf 1663147) (lf 1022418280818081818) (lf 1663147) (lf 1663147)) (node (lf 3359091) (lf 990895282181341206) (lf 3359091) (lf 3359091))) (node (node (lf 1297089471455658000) (lf 475190) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14430134419) (lf 1135032458745249850) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1022424880169648188) (lf 7852564533) (lf 7852564533)) (node (lf 13691314252) (lf 8560181050895361425440) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1613957) (lf 1008918475777507404) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 981883680853491758) (lf 12148170915) (lf 12148170915)) (node (lf 1135030266232520908) (lf 9298167937122211463254) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162383) (lf 7231970430594467725324) (lf 3162383) (lf 3162383))) (node (node (lf 3288473615) (lf 442396) (lf 3288473615) (lf 3288473615)) (node (lf 12685025441) (lf 918833285667848244) (lf 12685025441) (lf 12685025441)) (node (lf 131407143297191) (lf 1130504671069667342) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7969714097152671875092) (lf 3293511) (lf 3293511))) (node (node (lf 12416458905) (lf 1135024762163740700) (lf 12416458905) (lf 12416458905)) (node (lf 1679437) (lf 119855223881782) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 124809335013408) (lf 8523735119) (lf 8523735119)) (node (lf 3539325) (lf 990879889286758426) (lf 3539325) (lf 3539325))) (node (node (lf 1351717) (lf 14630469690) (lf 1351717) (lf 1351717)) (node (lf 52232641470487) (lf 8412724216084984234060) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798647) (lf 1044959921408114758) (lf 7986798647) (lf 7986798647)) (node (lf 16643981317) (lf 6789194543922755797030) (lf 16643981317) (lf 16643981317)))) (node (node (node (lf 598033) (lf 125353386082388) (lf 598033) (lf 598033)) (node (lf 101716973625493) (lf 1117004865827602478) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418639) (lf 9298194960918998990938) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 8191020979543525720078) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 98961684070428) (lf 10134659219) (lf 10134659219)) (node (lf 8412634141899923931268) (lf 9298122882434240004148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1022408384810631188) (lf 15638257865) (lf 15638257865)) (node (lf 3178841) (lf 990893083023835156) (lf 3178841) (lf 3178841))) (node (node (lf 15944730714125) (lf 1135033558256893980) (lf 15944730714125) (lf 15944730714125)) (node (lf 52232104501263) (lf 927853678659469370) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515)) (node (lf 98959536390149) (lf 999920073890840602) (lf 98959536390149) (lf 98959536390149))) (node (node (lf 88859811084653856798556166) (lf 13691240524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 990869992742436876) (lf 136904835801273) (lf 136904835801273)) (node (lf 123154362794030) (lf 8560118009296671146032) (lf 123154362794030) (lf 123154362794030)))) (node (node (node (lf 1646745) (lf 1026940568519524357) (lf 1646745) (lf 1646745)) (node (lf 66524279136309) (lf 981902372551442478) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338081) (lf 1135043453995942008) (lf 6510338081) (lf 6510338081)) (node (lf 3506479) (lf 7969786151448175050766) (lf 3506479) (lf 3506479))) (node (node (lf 810731505810817156) (lf 138546787041308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466154191170060422) (lf 136347495383094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1022408384944848918) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 990876590483390486) (lf 3457381) (lf 3457381))) (node (node (lf 1269911) (lf 16643981358) (lf 1269911) (lf 1269911)) (node (lf 1843407) (lf 136347495596090) (lf 1843407) (lf 1843407)) (node (lf 2023603) (lf 1022424879364341808) (lf 2023603) (lf 2023603)) (node (lf 138547391594524) (lf 990888685782564896) (lf 138547391594524) (lf 138547391594524))) (node (node (lf 7046832169) (lf 1032276) (lf 7046832169) (lf 7046832169)) (node (lf 136904298930391) (lf 9298185947122674466894) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664395965) (lf 990874390789013516) (lf 139104664395965) (lf 139104664395965)) (node (lf 981883683873701940) (lf 990899682778054716) (lf 981883683873701940) (lf 981883683873701940))))) (node (node (node (node (lf 1597579) (lf 9060728886) (lf 1597579) (lf 1597579)) (node (lf 11142328842320922066958) (lf 138553766936676) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122610379350171) (lf 125352782102612) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 8191093036038052151308) (lf 3326211) (lf 3326211))) (node (node (lf 79174300680324) (lf 125353252077668) (lf 79174300680324) (lf 79174300680324)) (node (lf 68723570860061) (lf 1008905279020384308) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 1022398488803180558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326265) (lf 6493947549655459119124) (lf 3326265) (lf 3326265))) (node (node (lf 3825410069) (lf 1135020364117164060) (lf 3825410069) (lf 3825410069)) (node (lf 5302231115) (lf 126450682986550) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 138003474497562) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 990900779739562006) (lf 3506547) (lf 3506547))) (node (node (lf 1319057) (lf 14362001462) (lf 1319057) (lf 1319057)) (node (lf 48933972254741) (lf 138546921832506) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114357) (lf 124809335242812) (lf 16712114357) (lf 16712114357)) (node (lf 1106004) (lf 8560289137286418513952) (lf 1106004) (lf 1106004)))) (node (node (node (lf 581639) (lf 1135019265344110668) (lf 581639) (lf 581639)) (node (lf 33538930286629) (lf 113254932594734) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553297944780) (lf 1026938371241181270) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195157) (lf 8191237151226128269324) (lf 3195157) (lf 3195157))) (node (node (lf 9731956877) (lf 688156) (lf 9731956877) (lf 9731956877)) (node (lf 13356277955) (lf 8043708256622689763380) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1022425976594284558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 990882087907393556) (lf 3490125) (lf 3490125))) (node (node (lf 1269787) (lf 1135026961187029020) (lf 1269787) (lf 1269787)) (node (lf 1495254455082844172) (lf 1135030259721961526) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1958095) (lf 1044959918857977888) (lf 1958095) (lf 1958095)) (node (lf 3441023) (lf 8191102050933888303130) (lf 3441023) (lf 3441023))) (node (node (lf 88255274414891845003001860) (lf 16643981370) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103367511405016791359471638) (lf 9298194953222417596492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 1022439175700070488) (lf 16577781975) (lf 16577781975)) (node (lf 16912539772) (lf 8191183122324250886182) (lf 16912539772) (lf 16912539772)))) (node (node (node (lf 1106053) (lf 8926511188) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759972) (lf 963883575726948398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101321435) (lf 1135026961321525338) (lf 15101321435) (lf 15101321435)) (node (lf 3293473) (lf 990874390923231246) (lf 3293473) (lf 3293473))) (node (node (lf 10403111059) (lf 1116991671687872540) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1130506870495608852) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 990895282047123476) (lf 3359067) (lf 3359067))) (node (node (lf 33537319477269) (lf 138546921832476) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893197967) (lf 1135019264605519930) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 1022424878693253158) (lf 811091) (lf 811091)) (node (lf 9060171804) (lf 6936714450018637217824) (lf 9060171804) (lf 9060171804))) (node (node (lf 1035920284480454790) (lf 123159127523406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9076770979996205891734) (lf 963883578411368526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 6051198665889813790732) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 8926511150) (lf 8560172052492199690288) (lf 8926511150) (lf 8926511150)))) (node (node (node (lf 1006739467) (lf 1117012562409111559) (lf 1006739467) (lf 1006739467)) (node (lf 12416622761) (lf 117656200593454) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 1022399588180606988) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 8191201123528620867598) (lf 3260721) (lf 3260721))) (node (node (lf 98966248267908) (lf 5637619740) (lf 98966248267908) (lf 98966248267908)) (node (lf 4899528773) (lf 963882476215304246) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1130506870629826582) (lf 1941731) (lf 1941731)) (node (lf 3408231) (lf 7969714098252183502870) (lf 3408231) (lf 3408231))) (node (node (lf 1826971) (lf 12080070708) (lf 1826971) (lf 1826971)) (node (lf 1679505) (lf 1008923970718318650) (lf 1679505) (lf 1679505)) (node (lf 1859795) (lf 124809335144496) (lf 1859795) (lf 1859795)) (node (lf 1089582) (lf 990893083829141536) (lf 1089582) (lf 1089582))) (node (node (lf 12416524455) (lf 126458199326806) (lf 12416524455) (lf 12416524455)) (node (lf 136904298930377) (lf 1117005965742243918) (lf 136904298930377) (lf 136904298930377)) (node (lf 1139548161054572732) (lf 6789095450437302304780) (lf 1139548161054572732) (lf 1139548161054572732)) (node (lf 1135006070465789957) (lf 8191327249606954909756) (lf 1135006070465789957) (lf 1135006070465789957)))))))
set_option maxRecDepth 524288 in
private def p24462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6231bc7270c6d2b960c9889f8db22276390865a913717c44458c5f18021144624488b911642f4617488b88a6115c5f3487b8b5e14c41ef887b07b92226849860690f7110c16f8607212612ba42ed0ab0d4d212e2a78826907f1ca431940c98272032403d48278a12209c2a840198032126c1be848106ee121441f82d7109621741678455200921e614e8782904f15a42b882ad0bb51f6643385790ae214242b488890fb213742a884a50bb6129c10480cd006e01ec00b8209050607123ecc8670a12209c3ec820909ca1542433c5710ad2204627183170bb11f6641382ad104e222443d85090aa213542eb8a1f0fb20a0c4dd829d15c91f666ce886720ba357443c88971022074c3ec48799b3a4144835803719be36641cf885490cf032c1c18d2f111611e46324829819601ea413c82710f622242b485710bb6139427185dd1052219c44d889d2175219e2f882292196227c30590cd07ee368423d8da308a621a4433807a905321ec44485690ae2176c27284e3105221e40c582ba9053226c44e9076904f21ec44485690ae2176c27284e3104e431414d829d12a1209e4148827219241de83b807aa18b15f42b48ae504c200cc625889d00f642ec83bc0cb0575312e14f88c695cb2b9414f88da911321ec4444c3f8a9e0aea444c28b0ae215a42ed85dd0a9e04e415d487b8be215c42b490c5143e0a9c2ed85dd09aa21ec61f840107fa04e4444860b189630cc2298d3d1a7211bc1b78436911315c42b485dd111231b261fc87b054e431450f88798ad215c42ed84e309ca17742f8887901960e0c1bf84371a71222e305888a90f317c444f88790c1643341fb848b090234f41bb8bd890f715a42b882a70bb6135427184e50bba431450f82990bca21ec5cc8c6d1112227c1bc837f17f22ef42998521151e2d2410882310b6e074c1aa828e91132e6414c85e507fa30fc60f83890b6a16448258231169121ee2b485710bb6135427184e50bba0a642f8860b1112222c1fb848106ee12141c1887917b2372243cc87b10f201ea5ecc45308aa2f62445c5f10bca2e3c630888b111a312c29885af00f60de41bf8beb176e115419385210c0e1cf4397870904222a22444c3e50be2179420083fd171e31844448c4b1866304c29885af08a60e242c8860720961b9c39c822f028a41dc39d90cf8d8e0e92866c88b111a01ea865c87b10f242ea864c829104e42ea863d0230d1d228615985508ccf1c84333489f913e228403d50c58ae214242b484dd0aa2430e15985daa18304ec03d46e78b62114c1c884130dce1bbc3548743052613cc30350bf8be210ea85ec45517b942ee114822700f542e60f781baa16f1aac35786e8a16b084c0dd46d58e4a1b52859c13b041242c6066807aa0ab17b40a29054a15f1abc35550ad8d2642ae38a8702a11317b484450a985e212e2853d03d0e5542961c884450821422e248908aa147143c2bf842a8e170b9425747098dc21c2c38450a18cba18be317805ca13f196c34cc7210d311a76376869c8e1b1c3427d472d886217fc2b684248c43188439646df8e761b7a83dc05d20f609f2203c5250a31100e29285fc87c3100c03b840687b70f842ba83da89671244259509d840207ec25341dd892a12640ee47098822157c27d46278c4e1c2427d509b8bea13ec395873b0e11426615485508c4b189437350978e5e1b8284ac3330662009a81dd03b0dc1424e846873ea123125c24c8026a11f0e4c234842c8d7b1c5435e5031886a40c2351c52b0a3119ce24985a10a52129a311c49109f61c2c31086730dfe1cf410f84b306ae181a1aac4910d461a9c31086230ce61bfc386821f09660d5427d508d8e4a1c02845c2e5096540e681c8606a11308c41475087842208c414b508587120eea841c6df0e761caa840c7150ce941fe13d907d80ba41ee34d862f8e2618ba133c2bf05e9097612e856f04cd41e602281fd03b541de08e80d301e2065431f90758e521962839c393084d41c605c819081b7037406d8584a0df00cc2cf80fea0db0f041e48584a0d700cc099807a896f125425b85189f2f06a40e34f91840e139a194c047058a0ca41794f8b9f163e5c17f8f909f170c0c1838f8aa0d306bc10b5067808a07fc03d40f781b204cc07b5065865a1462831c047062201ea04fc031013d418639786fe8ccb1ca4332505d808a417282fc1fb008a06a40ef505d83be004403d505b808a07f40f046b38e4e1aca82cc72b0be9415e2f386a10d52189c312872b0dce104c20a855509d617d282ac2950ac6105a829c5ef0a5216842fe505185120a2c03d504f863201ea826c5910bd216c41c4904ba09617d439586270d421c5c14784f70ac9412e27484ed0aca0a3c824c71b0e4a1a92823c0d701f941160378404a0871afc27d86250e1d41061c483e7077540fe0a5814d004d407e1c985f1203e10b419882f4a07b1cec350503b8c421cf280ad015085940e68128292a06f123c28f82cf0756090c251503589261292819c5f1065a10aa818c52d0c0140be1418260a05b0c542ec502b85a6009a814c5f10726119c1978424a04f17c41c98467065e10b2812c73d20471cbc3515021845e0a3a80fc32f072610b280ec5eb0716104280dc2bf0616167416c50198e761ce280bc6250e8540561cc839b004d404e16282faa023112c18f82e506b1) (q (ReplayFast.packedGroup 6 0x202a33ac7bd17e2179c01b856900be00440358bd703b6227435087c90ff61fa43fe848f0a3a0844118828f03a616dc29a86a706aa1c5433a87ec8d431ef45f886a08ceb19d4381853f043a2ee42584c2b83a612c25f8c8790f1d2f5e3f186a18bce00dc2b4877f0f1e1eb445186a10e762f5a5f0c56d078a17725ebc58f0a3a179c82c4bbb8b1e14742fac5e70be9227624a889c9773130c110855096b70c9c80e4b0382ae344a55ccf2f1d62055c70648a38422408244fcf2d1c16055c757433586820cd244ec4d50b761f3244dc88f039e088410e488f89aa221e29e855090f70e4422984128d871c54361486790c238440ab8f3290c305440ae8e0090970f0c2c24719806600d438c482784761612412c5ed04220a3a405c4b110ba0a3a3eed0810d4d1f6682485648f9f079c6b747cd8a7a12ea3c8c5e90c0d1c062de83f70bb11b062d890848ad3124c2b445e58e021c9436045698b3a137425240198032209c3ec856906fa17943de47198506098a2b4c7950f7a130c2b4879c8def1c5437b45e58f86182c3d445698b1e14740198035006e123c2f2857d0ad20b3c24f8ce31a961bd439287310bea0a6412282650f051c2629884ae8c5b1c84316805c8db31bd439287308c8b04b403d463f824a11e41828199113e0fc22b8c6d70a131c9c3224401880201ea1cec72f0e32159200cc7d90032209c43385710ad2153c28485dd073a1b6414182a70c7e1e4414e87848c7f15ec0218571008e0f7c02280411b3a32e46ae8d751b3618fc67f46d98ae215a482885dc8327064c44e86488c7f08641d987d087e71ca431f439d8ae215a443387d9104e006428485dd0b1e135424d85f10bca170405880cb07060dfc16e84371b7636ac69c847907e60e741678bb917762d6c2d78283157208bc14e904a87e704941f986d90e4218f632d81988c670a744dc4623932a0a744e143f3860a0fca289c65b033514262a784d509ca17c42eb850900c202c4063838301820dfc21b8d811b22331c64b81f5007201fc31181e10a25188e11186810dda18f405445098bae153c26a84e509861424200848106ee0fdc451906300860104311863319f6343c6528d0504320d5c3e7463380821c24660863319951c2631187cd0c66364c3848d828c670ee431947cd9af61c246c546338be22114439845510c1188e0228041008632bc67c8d631ada0ee41ab88448a27360466382191ad1142628e848f0be2188c1c2843709360b742e0850900f6044c09c812f0c66182c6d58d0b1b02364469c802f007607d405e81e10a262c94166907e8c6736ac0f0851316060b3c58d45139ad2342c1348d908a13144c2848041008e018c1b4846d0809188e2f885e50af615c41b786330086011c031840507c6110c31188750c16221a384c26904321f32311c7d70e12224c4478847104a202c29c85af064e08440e986228e13182c453881f105e213429a81d30b6e084419384b120c21c223ebc7e10c161f5a3a4c0d1020918ce03d83fd0c6617c423785f108763722319c6330e731ce4222844708922f7a39cc73917e2114461c473988a611545eb46338be218cc62886e197c2115c61546338be2026c10dcc3108962fa204dc44d089e2f5200cc82709aa139426187d910ce212c43d85710ad217742f285f10032228c370821b018201ec08983fd027204d404d889b06de10dc31984771a7118ce2f88c69189e114c61b409b8be2026c1b78365086e372204dc0c10be202bc1c2846f00fa021404683371b06348469e8ced193602f40a8802b0136064483a86328dc3228c1f28a97150a2a2c54884490a6216bc30387390e7a1cec39786c70dc229cc2ca838b07421044167832714b20b861b78a66843715c42b485dd0bca17c400c81e11146126c2e0821b1a5e0b8403d80b1018e032c1bc837f0e9208646b98d8308de06141e38cfb05ba09a43ee4749807a17c42e08ca9196e332c63d812303d611bc0148185078e329416e8cc104d21d2465e42e1807a17c42e0811307fa04e409781351a5232a465b8cb3194a332c65080bd03d609a4237836100562d345988cc105c241fa694c5f1043235cc6948d8319f602d4237836104d20dbc16e87dc9a5f15c42b485dd0be2144c28484431a5e226c1bc836900f60bdc09c812f003e008c0a781889a5f228c2f883fd00f60dfc21b8cc7043236023eec03d1ae634a46bc8d7b03d6048c017874985fe41fa10dc5710ad217742f285f1003217046ac8d55195e07d410d80b70fba1d2430847dd9146123c2f885e50fba313c62b85af09621c04392873f0c0e113c6cc8be68fbb228c2f885e50b821f7463384491ada368c03d837f1a5d368e2f883fd08de36661b78d2f886e35a2451c40111130e0c03d47dd816e123c2d784b10e021c9439f8607089218543a4c7490e2619fc1124019891e221445888a3003214c42d787dd103622440e98449111212c243dc8270bae135427284c30fb2219c14587bf00f6032c24785e50af615c403d838306f234bc17c8da31b320404512887b1459368e2f88a0f145a11544f24d2f8af615c469781011b32110c1ec889a9b3309c42f289c1144a26ac51685b3046214c4303826d0e7e1a4639286909a5f17c42bd85711a5e0f7c2378dc31a7a11e450b4d2f8af615c422183dd1135337e2cb871b8e4a1c6c2b24c658e42) (ReplayFast.packedGroup 6 0x15743c8502f8b460a8c2fe502d89da17d2810c38b0825407e16784a2a03b0a7c0a28e10a0370fdc80250178b7e161280ac5a520691b4e26187028d931b243695013810a009a25fc59d097d1b9e0a286e6a02316ec79950058b7a3cca6c1c5931b050ef61f483bc9f2f0fa41d04f8d8a423562799c59f0506177225dc5bf09753cbe856826a9e5b42840c84ef580f201d42064eaf89ee35e2731c59f205d393e11882909c23415c1484e0b83fe0782700c4c3094d36061c48d809beb0fcc3144dc987120e826e1c089013d36ee09b807a99f30cb467c4dab8b0a0b0c16a4da38b321c6a6cec6f7093d366e00e823a9b3306b40e244fd8d9e1cd225fc5bb09a617642ed83e505120eec16f84b9097e13f40ed81a9094d364e15f82f29b23147c1f3859507120b3c1d083390d7a1b326a5c4351a95362e10081da9b070a842fa4d8187d20eea26fc5290b4217ea252c4df094935ee1ce873c9af318942b24d558a523552660c2cf198135d618f8cec9ae7008c17a4d6d826603ea6b4c0db01f5358e262887b8a3e21ea660ccc10e99357639e90970e99356684185f4820f041c30fc5090c3d35562d090349a9714b42fd4d3d8a0617ea384c5b50e821cfc85586d50e120eec2618d2f87ca100237ec3230df934a624f83a10d9e1be2690c52d086617ea682c2111a09342e19784310849341614f85f5214e0a4a67fc52d0c0133ee1c88323082133e6217842499db179c108829f2135338e10181cc9997166c2ed4cc7864e1042660c3a117c31b2c371468180ba1a041124bb988b6228e1c9842490f70b3c24f486184220a5a3e4c2bf05ed1d36191901c86ab14ec1aa474b8bce412a3a4c597206d1cee03187c88e5f0c8c82a46e78bda1b9a396c5f12029129624984a48e1716d438547298be21cb2393c047203d1c9629990108c0f124430347238bd22ee2390c57517c11c7e0af88608e3b17b4451471780761d22384c4910e111c562f4887a8e2700b485a46fd8bd64292379c02d21710a4e2f68292893f123c24f40f1805603c2257c491095d06f601681bc837f00b40df41bb805a06ea168c02f05a102660148098813b00a404e41078076041a082c03b0209042601d8108820700ec08140f5805603d2054c039015102ae01c80aa83af00f40eb41d9807a07620eac03d03a903ce01580f285cf00fc17342e9807e0ba2258c49109611b2639786c88ddf1cbc37946318e7618c2357c73b0df91a3639d868c8c371c4c30d466f8e2619ba31ac7130c6919fe389867e8c771c4c31d466d8e4219b2324c7210c911a2e357868a8d9f1bbc36746bf8dde1afa386c7150e191c1e39287228d0b1c9434246cb8e4a1b2a37ac7250de91ab635687068dbb1ab436e47058d5a1d3235cc6ad0d711bb637687048d031bb434046718dda19c2334c6ed0cd11c46376874a8c331ca430c46b18e521ac230bc7270c2d1bae39386ea8acb1c7c2b2470f8e3a1592318c7170ac913ee38884fa8c571c3c27d405d8c620172314c62b00b9187e314805c8017187c005461b8c36002a30ec61d0015186630c800a997b14e42f48145042240e2355c6ab0d5e1d143c8428f8bda0a3a14bc5ed052d0a462f68290852b17b414a44158bd6105220cc5eb083110462f58410882717ac20944178bd6105a250c48f0941128e24784a2858b011c162435d808e0d723e6c4950f9900662f78018880717bc2014cb9818a027a65bc4932139099e0238266996717bc8184caf8be2423a654c5f120e532960fd8f969943024c83440f7806603da64dc087013d076e02281da83bf01140ef41e3808a078a17bc04705ed0bee02382fa85eb011c17a42f3808e0bca17cc04705f131ee023901283c301140f041c7806a071a214c5f10851109e2f88426885b17c421644258be21092215c5f1085517fe2f785fe814700c405141b5893206d2164c497059103f601980fc81f300cc07c40af808202ba260c4950981313e01990468223010c08840a180620282052c031014903ee01980fa81ff00cc07f44a78926129a25fc495097d12f624a84bc8977125425d44b9892a12e20e2c0350389073601a81cc839300d40e441cb806a072a16bc03705ad0b5601b82d485b700dc16d42d9806e0b6216ec03705b912a624984a88c0717bc30146018bde18022fec5ef0bf917ee2f785fa8ceb00d433a45698a4615a2615c5f12145077602281dc8d8b00dc80d46178c2e002a163c2f7092e0b1c2c245119bea3a440ab8ef481d316140748096872f0e541cb8026812f144428780972121181e29884b086b717a429b835b0c0e405c362435d86ba0b1616282f497e315ac2b985d897cf167426e85d897bb16f429f849509aa42a25ebc04707b52ee629a85af0c0d178e2f1844f089a2f722f1cbef08ae30da252c59d205a12922f0c5e30bc1202e2de83dd0ada17723e4c10d07fa1f223f6c5390a622a423f4cf8d093a3d823e4c5bd07b60f7418682c705e9178e227844917cd17865f78455189d10062f085670bc50ffe1ff84008f6b05440ae8e048e333bbc0ae8e488d433d8c75d82431f0119d60328017039101ae7318dcf02ae393a02fc28304b900463de803300be004401a806b0cea167c141871904ba08ac2bb81db0532176c44e84c30bce1a82381c4910a6a16dc61546a18f6a1e243bf878f092214d42db81d30422))) (q (ReplayFast.packedGroup 6 0x7ec87640bf817e4562280c30b1b250d76186835c8033140400c42678616099a652c0351949471611c91c4a3d3057476951e7828a10528f2d0b70529478e81d8790a183082486051e185ae007c05051df840607121e8c3d1022147761ce868f04d509660998258a3570b548d582d8a3b7031c05251d9862e10228ebc30d06c20be212cc259231140560e29015038d47562ce84a6a3a712d417a51d1818a326a8e7c0c7069642f28e6c5d70575003e09a800f01f10b0616082d4a39719fc32e51c98b7a0f8a8e3c0c1015d413e105904e812702540498518a38b08dc01351c381820e128a4d149049120a62908323067104ae0958828a18f08c413790c7051d470618f8338a37f166c6a551bd8ada15d42ee472187b616f439083d8a377125c24a857f0ae60f648dcc30d05e946de26a8400885704c407c90c501ba10aa8dac29b052146ce2f18c68a36315d42b685d8a35f10ac0b48424914711a445146db8c5e1b6c1f851ad80f201d420240e78a46129a072c0e701c946ae29584a6801f00540078135062e01ea8c2c117230946a62de9044a2c3031c8b051a7a1c20ba28d2c41f0875468e00d809ea34312d40ef519f8186027a8cec2bf06160b528cdc3150809064e08b819302094666106807aa32f09ec8cac69d0c9902ae05980aaa3271374291855085e70c3c1795191840e418a8c7c0d922e54636007801500f5462e006801300f541be83780f8a313036c07c50c9907e43228c3c06f00e610328c2c03b1e5941be83780daa3070834273518184aa35b2044c089011614628bfc317025e0f2c20240f38056066c32c865b07e618b400180f2a23707ec88d42e7857a12b41734367817e027a1afc35f06ce1462161c2c305b545f62358424a2f70ecc082517981a6090c0785177862212d41625047805a046c01d8309208d45d600f80aea2e704d407c504580e641120dfc1e7034e06fa8b8c20d040a129a31ec0bd0c7945be1c2916d8a4e0d42827c0cd209d457e01783050c5d376e04180a884b30964895471f8e3e376c0aa8de6991b32340b08155190141861d98d109b9b1bbc37f409d817202726c2cdc508ea373266cccdd1a8a36141228cd89aa7334c0908d348f9f457c3e78d529a3309148304ce7824a04746734c8d9a32054c646516b8c5e173434d827ca2d302e48b3c0810131459609a840ca2c70c5416c4d478252035c07c4cdd9a8e337411f8cd49a8f09041218d46a2c30d2c050515f83e607b46a0515da2ba057c0aa8cd0a2bb33740a88d18a1930fcc8645157a2ae32340ae8cdca2af057c8ab515b80260184050425784ae36fa8acc085015d455e0b08c7ca2ab34c40a88d1aa2a733941d98ccea2a31c343538294a29f04c407f514d81b203f28a5c637015136fe24984991b7d452681e8682a28f12746985145822e04128a1c0bd0d01450601f803b1a0544fe2b9857f092a125c1ef83dd06c20bd289ed13d0b8e17246c6513d9b2a172c6e2513b852a44e627c84168393124c24c8207039144de5f083a49a53147c1678d28a26b34c41cf8d34a267334c23c8ce6a263124c24b82d88eb71bb402e47598eb21d6c03d512f889232f2896c26919e533be6a98cef04863652895c13301fd44a66da88d6a24f32540ae8ce8a24b351424e8d868c7b18b431e5123818e0e12408c5730ad62042848c14d029642426dfc20503911b8639c86e09b6b34ac691824319a534366da8dbf07663432890c56b0bf5447e37490af0521226609783cf02210f5e2e6849d11310f4e1e983d70b0944760ff81dea23706a40e25119826203ea88bc4c11b1612e288ac4a9040e40d2889c54d0a8e1462888d05100f61394200510f87ee16f41c1838120a21774200856d09aa0d741ec510d865a10927c6cf8d19f5442e1c1848107024144200470b89221c2a884c59b0805441e1c983d88a2718b42895105865a32ba881c45b1951440622d8cf8a1ff20fc33d50fd8a4a180287dc5c70741127e24f833921f31afc37c50f7840e073287ac22d0c6117fe15185fea1e7137487450f184e20f942ee50ef8a5a40ba876c1a903b543ae2bb825ea1d30a0c20050e7826a1012872c4e5002201ea2e9c5d30ba21612085c0210036042c1cb40e381b6438a070c11101c603842c250e3826203e2572c021003a053c21982a4813b057404e405b8a92150c28c405980b6016402a8ae507dd438635c864ea1bf03ac121839f04c62b3286ec03f00763c8286dc1030012075286cd0d907da0fac4f450d993e60f9c50050d78272102a301c5a30c050d0e1a1834d0a3143560f8802d0076046431750d386c602ba868d0ab0e1d433601281c681cb03942c250cb890a1012864c0f1000a0262862c0d901f142f604380a0a17309a40d381d8a16b03540a481050c921942856c32f08d610b2854c649020942961c983dca147114c65e50a1889229da84ec3910712303a84dc5eb0bd23172847c08301553af6015802f005a3af2841cdb11aca12b46e2507780ba1bb4267507587220e246085073a0e62bbc2cc8c26a0e7162c2c68ad0872f0e5c1ee47c986161f22830c1a70375417609a80fe9af7123c6bd505987ce03bc1c483a4a0ab030c052504b817e0292824c5390f21411e0f9862ea03f147c80f433d86460cf281cc6df0ca5150603780f885e315042df82f1097140de27c8296a063) (q (ReplayFast.packedGroup 6 0x10bc67c8c57091a15b42c192be98af476424644d7894e4aec1c9845b2202315c11387bf0f7a135c14090cc8eef1ddc3bc84d6a19b01dc1fc810d07ba0f6c1bb854f0a9a159c2df90eb233a40d486682f498af4aec25e828104fe1efc3de8888985f14dc53344bd83420aea253c4a70c122e2a25cd0790575129e253860915be09dc118858b150a452449f44a7a57618242f484b9127e30bc5428dcd091e12446298c570a4616942688377094e14f481a8d930a0212f2442c4a71b264972441c49121a21c0a25cc1a1110a220c25c846309ae0df41fc843f0919135e11388888973221444182bb050209fc44442eb89ae16fc29e82eb09710e8624782cf07414b0e05f8188a583264c14d88cc85df0e4c2f885bf202e0bbc1ec52bf850204d413052bd8252044295dd2a713453b4e13b80ef05363b4a8a4c0ef0536452438e52b984224ab2953d2a714314ade28e92aca02f125480b52b586de10e2953c58b118a26e411892b504ee0a6c07782490d0640f495352b5a5621494817898aa5534aa42fd52b3891e147c38652b18c12285a957c27723df03bc14d82489b9b084411885ad0b160e2438d86a5210e0a3c0ac92849ac747bc6e68d62a1f7162c87d52ad851e429e85385f4a55714f49404893912618244484971842225c2910c58b24414a26104906a85db0bb416451838632460a92ec52309a2497284ac31d25110bbe11b909505de40fa80bc393202d4aa62b68424a54f1c744b8529783a61a94348826aa4bb497425e529588aa4a520cbc0ef0c624a5a0cac19500a6065a94cd29917254a861c9842d254232a2952c5ad03a61c0c2e4826aa547408c310902d051d4a861968440a53f0a7c92452818a464a0294ec31907094a6e05b86808c4f084431352998c122e5289cc14522720a5a94bc6830491228e196843311454a5629b87910e7a425c9364d638b16358a949c20103c14a4636783a4882f13d420b528f8b46100a946c5a30546100a945c2a320a54a2609f842ca50f16ac942c58b07120fa4867c631219d4a0e1d28be1082143ee16790fb10f54a0626885508c4f14ec18f8626a4ff17d427591fe8b870e2c077858b045e051414d85c3082e13e427a87d9052949f6291903485a70b4c16451f5a3e647d4212527b8a6212ca93cc2110529170e117858b0dc61ba431286cb0d0a42bc1d28249052a170c27b8564a3e312448f852778b42129a939c32f24e549d629285faa4e711ac214466388d232a230bc2350466185c33181baa4e30c4c16e526f8c4a1d3267fc43319fd49b622a8b5aa4c717b48119262a07714e49364cc7a076331a936c53714c549ae18883daa4d315b41f1526787ba0f6c1ca82f4a4cb15ac2fe5263a4ae0e725dbc521176d38060db85a11c0137e60b18df8a1eb16b487a51c1862a0b72821d0432381498601b80350951497e2238b5a99830e2c6605221871248821dec389077949768ce9034a4b7143c2c25249846216449245095846e425292cd1c50b09495e27b8561051d49261c49248a14b0fdc2de90a4a4ab055c70a5253859e4702400c0ef1001494618286daa49f16ec25c523d87ca48f2926c31f0e19492e33f864a9aeb148429d8d74a49316e43a55247828a486a922d03d0dbe0e2c0a292308983011402384c08cdf19a40de41d583aa19bc325524380f2077a90dc38b24354906015802f0751488e248922281b7036c07e482780460094413523f8d9e1a2291ec0eb0749186e30d864a867b43e419e43a1874248ee3678564a4731244299870ca46f05147c190b7a16e0a4a91ac3930b0948ce22d9106a463105c27c82929f2f0e247cb522fa07a1b1a7c1c14524153b6e7c1815d1db544ee36f903d227548b622f91f2a073482c81c8164a4574794905522982a23d22913c41709ea1c6a912c38b028a487c90552238b6a1c6a30ec6690c3948861f483a4a43f17b437186e90e3642bc27b8296a43b0c5416a521b864e105a1dec5ab077941962939064a43316fc3e652179dbe38ec0ae8f86a42b058c7c3521382664312575c1d315d548461938418a0571694815520f892216dc0e991dca4170e2c905520d9e923dfc0a98e32a4170c8c20b408981120282904c15f02c23792903c0c5014940ae29590352056129a902cf771d9e05447a15203808e0bbc0135201818e326a8ffc38b082d311e62e8bff08a2311a8fec07503fe03e4131502b838640aa88ac4a9222a0712397c5a90b62301a27dc32309f61c3485786e50e5d47ee04380a28d27084411881d304d608748408692a1d7159c87551f98b5216cc59044a18a3a163c25050958b0608e484a842ca3ef109c214839b23eb0ccc01351f387320cc421251f1842214d48a8c5ed22a13cbe0e98f2f23df1314381489b91362272880c393220147b628f89c68e5318042818728a3d717a429c82110e1a1a9c37282970ac6105a8e9cac906462ada444c381111103ce08e80f2a1cb138c87242c7808e0b1a6e4c5911b91064e06a8192821701a40854cc18b2a3302095c043025545e608f917885cf0c1c173517b823645ea68cc1e71a310f4609783d0a3430c448e9517f890245fa8bec201234145a6197917ca2b3054c8b4470b8a661c2a685c203038d117622e8d0a8c0f16bc3034717822a1c5a8a5c1fd03bd421e2f69086a1db02dc111914b0cf10d9e04283669b27) (ReplayFast.packedGroup 6 0x228c53f4c578bda2bac2d685c3185f01a44674c09865a14b421992a895d72bac034899495d72bac371c60f06fa4aea14ac6e30dd21c6c85784f705292bae03490ef14592b5e103825c9583080c15d4abb888a05148104ab78a5a180a2ffc5a30bfd0efe01f803b077d28ee1c58389186114a62949260946f01bc1c248dba3f6028c1998cae8c070a8c30148d7863e410a46ac6a505292346118882485af0afc16b4419a046425c20c485787d630223e6c44124e50bbe23482ee8d2700f401d826e8cdf05148da4419a06e106230ec52124991176247851f082f17b429c82110e1906f630e81bc86b735743c8428d956a1154663426d80860434444406984da18243068069254e305a034c37d06ee1824136835b00d224fc48885ad08ba247c39e8455212e1d34495406986b609b4304860d00d2103c146892a86b70ddc1ad8693028a09b430485ad0462105c8438a7314ce162c1c5921f248d105e34981450d261aa433786250abe105a349c26d0c121834034828d181d19be13686090b5a1a9485787450cde303c55a8bd08cdf09b430680690b5a08c42f6858b051a0e2c38d435b8c1209b43068069081e0a344fa426d80d24a3c136860d06b64a9c565829b12490d6e034826d06b619bc14d88be8cdf43f42188cb320a6235c56491d3156e2b340a2851f091e47ac51a435b80d2100c2c38cb304da414c2d682310bda0d6c14d88c7091e19bc1c590f50de21b1c87d88ba8cdf43f421888c286b743f421884030b0e32cc82985ed06b6123c3e6866f07161c6c38785650dc61bdc367913921f62352337d0fd086226221adc8db15b2489455d426d80d24a3c306885711a201a48298cb304da22fc4f789c713d6123c8f68323028a47ac4b5426d8d262344136871d147622ca136c58d04ee234411886a50d0a092412384d7046216b4348826b034e073c0f3826d00d2414c2f684030ace0d6c461838b0e361c5c247866f0c991a4e4c280691966234482985ad046217b42c586930f9a393c8448211116a051451b47cd8f9a1a92349c48f0d26236a468c0690c1a215442bd2a713d9215622f872988621ca2347d0af0e8a1aa4312839108a61e44278841888bb247c55a893e80d31174034860913e903d66fa80f488bb01a4151845d0b1a261222ec0690c1a11744f68069053216b411889eb117e051414890af0e8a2ad41bb89d888bb1a3c1c3855f0c1a01a44f6852500d20a64118843108ba137c468853713de117c21492a919f204fc18e91ed22a208444b5468f8c1a01a429289ed053208c42d692630e7a1a3c15180690bda10c426f922d0bf615b42b7845d130a09dc13581cf11a214dc3c8844308524aa409f851705221a94342871b048e123c0db885510ae06d481f48d180d22762285c70f0b8e3672034c0690c1a4a9a034c50b0c1223342858069053216b42c5860911a2393c0a28a0e91a308c42f686a50d5218944688a0e956b14dc22a879091a30e2c0a292268a170ddc03485ad0a160a6403482a311a210d451d85ad0d4a1aa4342862509ae262494a8f83156923464688a3b9c9e42240a2821112dd234626f858b0b5a1a9434284d706fa08c42f686930f9b1c6c1c589888d27123c27b8ad9246e2aea285c8c3252a22f21adc7070b160e241f492230e36173c24784c30f9a2532034c60900d20d6a214c427085215b469e406984620a6421882a300d2440c09f82910d4a1c1c35386f717720ccc28585172202116c29285fb0ada11742b78567245a137c0d0814b091a0f941fa869311a2130c84c48d18b1616b42e7827711aa21ec46d469384620a6409f82910d4a1a1426b82a902ee15441f191a121ee0bd40da8783240501a621885250bf615b422e856f09be162c2d685c1046217b422f81a12552109c62b8517027e052c03a806900c60a448fa81cd0d4a42bc0da86910e8a073c1358277130e0e2438d848f09de1a4c56047778a6e1a4e22b879086b716b414c858b06b60ddc50186930e7a129c3c8845713c91a4e11892630712280a26bc58b04624aba1adc29905520ddc1ad84a78a7230ba1adc3772202275411885ed12f22794108831f21121a9c35290ab0d224a94512853d25024acc50f428d8c12129c95d84d7051a06841ad837d240e264c1568277119a3b4c14d914d097b38c47bd81531e8d0d6e0d082310bd216b42c585c1057609c4895845f097a10bc1bb848506b61a4c14d80ef23de336c3419285207a1c7453e46938bd228ec56b8ac51b9a0fa422b8dbc86b708c42f485ad0b1624dc468891f12220e241f48457063e0d6c7f28dbd0432477225ecc5702761232146c4d7094e4aec25e822708b60e4c2d6858b0b821ddc138828d219a1a4a3bbc45b072616b42c5869315d6264a349c2210b5a23843bb88d104ee0fe408685390d260f742df895695d709dc76990cd01fd12f626b84a72576170457581a3097a0a34106848917724346281850b0aa12bae95d84a709ae16b42c585c1057609c446690cd051a08340ff921915d61a944c992c10e3a25e2866c45b072608c403b83f9021a0f6c1ee85bf0e4e04fc57586a5210e0a4414d8a3a95d708c4342869104d647bc5758a3a910b01c4037828c89af08c425385e90b5a4aec2c585c109ae117c0d090cd12f2280c4ea88cd1b9a0e241f483a10922287c51285a50a4614f42688884a19b)))) (q (q (ReplayFast.packedGroup 6 0x360624984951b022882450c50709fe2282311c62314591b6628e86d8a54b08040ef4b039606334a94bc31b23414a46039807123414a3e2c78d049a8707c40fa8d42a50b125424c914aa50315cc2b585dca4f707d405e82249b13355c2568d88a4ef125424b83cf05ed133625684cca4e7350424e8d5ea4cb141c27f85509b0336045155147a28e348a930c4ff24c9497e05e907ea4bb08040ee4edb892a125c76d5245892612646854d519aa212746d44801a48a28523bdc8010ef5496e18c91a0a4b314142868550a49f0c5c206524d8c1a4ac2922d2bb183148d695d8a14909f183495d884e8c0f42ac303522d89c6139403d52278ace15b48fa52238862380280fc599203d44361c9910ca433019c0318404905f182c417521580c6019c204521187220a328fbd1f3207e47da901c4d5249d464601a9190a3eb010c02383e29ffb1c0c4de466f845e19ba7fbcff71dbe0e7c7fe51ed8a6a1f720cbc5eb071616640cb51eb81de3b8a347c60b1429106622983910d1e106414b873d23c713cc3c851dd8d4e155c41251d9872248428e9c4d124ed46d618682f6a11716d48454da3864217c4287833324b1336e2f8925b0859157e2d787908aa716dc66d44eb8716368a19fc55f0aa615642b0874a86770cfc275833aa343125424984e6a333427c0cd5151870e42b2315c48f0a3e0c7c3155149864e18aa3eec8d103a61f7410e455b840e071a20ac6df2032105420984f10ab61e42845c533211544e619882c8a26f1664077824ca22f14846c15103810e009a87dc5f1246943e62b1855b0d56218287ac321006a00cc131421b8e72086a46bc48f11ad168e14f92ac8643168c19089f6a12b14f488b4edb86220bd222cc51f08b221ea313c5ed0c4d38de0d5821686430c842d189ac86430c842d685a3138520a635e88289b0313145134cc78b5a2c62660c551019a0e12626c5ab1b01135e5cf84d716a92fb61b7902c976316b45844b919db638da2d1c3210c12168c4e083210b4601a44d54947928e26f25aec44d17092cf65ba80691635295e196903f195d292e0348b22928f01a45a6487f962e01a45b7461787da4aea2cfc5370a72292a190ccc10642182c2cf8a2a88b343e492943218b3e28ac2cf832106fa11641b78bec88b3167c87d832106fa14dc22c8b3d0b661e4222cc59f06420df422c8cc10a3a161c2b6844308aa3134196842d128e04fc5c886e316790c967ec8e7d04323f0a190c59f142a0c842cf89f286431164660851d0b0e0c8439990f48643295c190859f12ed0c862cf89bf0a72116466085e7091e167c108861d06420ddc48e432188b2117419083250646084437b8cc710f607cc0168cc10a3a123c2cf823d0b0e0a7c84a92ad10fe185a52bc45919821474247859f0b0e243c5ae829f0bea1cac52b9095248a2ec284ac45f0b0e15b46829095082d43ee39e862108b2330428e858721eb17d4660859f1196437e14f89bea1b735645ad50cd87160b3c1d450318ada159c23183e291af0b3c28f88d68e1b17a429b831f0e1a1a9c3a09031051d40b622091689983168c2cf8a28867b0b3c19e8cc68dc70a7c3714c718bd208c43ec9088988b0f9c62246d990f61b642fa4c1d853e25722d2d0230c4240b414944598b4a11642cf8a1c88b330742d284590c12307a637c32d0859152e2a58518983b11642d28609198111662d285a318e216942cf85a318de307422c860d257511662d185a50b3e31bc60e8b9708b22d1a6c8c45323c61c52660cb490b5a2e623adcb9719822d7a3a6c31f1b210ce63a686e50d7a0c8c167851f067113363ad84cca1670c3c17b50a58b7a177a252c52309ba464c5f384a52166176a832c3192331410e8228c56a06f0d1c21c501fa4be03bc1c59136873b08b42cc839ca02f0074010814e9e8f07f40d781da8cdb192433690da9da701fc0544eaf8b0a0394210814e9c0314946fac59b0bf503d609080d301e9373694886889b3b0e7c19c4d5d82ba485269ec5f120c9042e031810a8eef16c43bb4cf98be2405a663c595203d30be2d7927a95af116c852487b8b2a21ea3a3c27121bd1c1e13f8ad68dd7149c2a846e3a14e393a2d6c4d700d2162c617829f19f214842fa872b207a184a285ca7d15220b9453344d780d211645168c2f254e0fb426b80690a4a40bc2e7858b0b5a08c44ca82770a161a94309c8d112f5135e292902f185e4a9c1f686e30b1601a44eb8a21132a0b3c07784d7247e0eaa2e7c29b1329142e3428707048e38042e7445980d228b423880690c261d1c3758cc7086217fc61784df08e2103c37180690b5a08c42f6845f034210a48a691fb0e3211641c489d70a16288238cc7191f35336e118929711a1331e69e8cc70dc6162c0348bb51282148414f85f519b61caa69ec5ad0b16331c1188c2f053e34f467c4cc780d228442c580690b5a08c46638cf91a7a233a663c38b0dc601a42d682310bda0a644eb850b198e0a6c4ca928f145934f61c585ed028a3e0c757922a99f31b8c03489d6998f257c82989528a17162c2854c57862e0e12285c48f07420b3c28f850a95d7084445946e38dc62bac0348c57198e257c14d84d70d0640f44688a96998f2bac0348cc70866250414d84d70d06336e81e88d1150d331e2968aeb00d2180414c88cf01de135c3418689207a1b3c4689221150e) (q (ReplayFast.packedGroup 6 0x15ac40e85fc830715cc2bf846f03060f7a31ac635191e18ee1a591da8c6b000c67081531a9918a604f801b21c5064e27f9120832336a46d6800319c206440c9918f0c51064e2c0856b0ae615fc66d81911b5a000c670819308ee34c2314c4731b4d082e0208cf08397125424b91b4832306446d6800319c215cc2bf8d471a020f7489689fa8323000c67085730afe16042b5918f19b606446988193a29e10ec87784388323000c67081cb191e04d418b8405075a463c68d81910172064c07841cb869610e20c8c15308720d2c647412d81aa44b4082412b822e03c66a38d0081a70fbc30b83f08007000c069915501e23462069c00302ce346c0ac80d281e3000c0ae81631a62034e1558d9680db126424b80312205000e036812b01d616042b5826100060aac69840038006346c069806d1b0e04ac11e80eb0b0215ac131811f01e20fcc32c9245032104ae0018d1b01a601b46c3811f025603c41f98659039634c409681919aee02f40c8412d80da000c68d80d31b0e047c09580f10c861a74096820a83970ac40018d1b01a601b46c3811f025603c432086351aee072c66a8c8e8397476c1a58da88377172413e412b80da361c121812b1a91000e00181671a61000e00180bd0172191c6bb400380da361c08f8003032104b60fc81f50c75000e0368d87023e00ac24984950cb2196c1f98699001235249228d7703ea04ac11e80f104fa000c2e085c90c5a36bc17e8f908257124c24c81ca8013196433283f3023e07c412180f1001206ea04cc4930932156a036c629107e04b46bb82af1a6204ac05e809909fe15ac6af806d054e17f26afc12d24c901b624a820d24b60c640369051114e1dcc3ae8d5f03a61d526b5c51f093d026606380c1191e32ec03f8098825b04b488e812b8256057468ccc8f239e36a2096c12b025a191e8e88c8e825b191c0968629057234c408e90c88c8f02e488e412d847a36fc6a482450c8d04ae0968d310c5220fc68d812b191e055c66a82b91aed335605d9166825b346c0958c8f0c5220fc8ac412b9a36034c68c862907e604ac6989155023a03c411e8dbf1a9204b489a81ef03e618ee6bb854f1b5d04b624a849705fa015c096925d1b5e35ac18192b71b4a192c17a863b06a60d8c8478cba825b031c0188da719aa0b1c1808daf025a369410690629a3300f44538d5e825704ac6c080d30c520fcc0ac80f1047a09146df8d48825704dc06380310c52199409081151b4e340418b90670256357c1028d49056a34646cb51359a36034c31483f31a62455408e80f1047a36fc6a482451b2e44d41598d76a26b00ac698811d017a45547964d81856a365a323c2b31b2d18a64538d5f1b02340408a9135005600f432392b70c520ab48c88d76a56f340424a849705fa0b1c92e8daf0606369417b83ad0e2d497610685d724b50b1e17e85730b0215e424a856b1b4e0c0489f82c69b0336041568d769b0336048c8c0bd232136066af81e91b0219ec1115191855e34c26c0cd5f055a35dc10c8d80a26b079c0f48d49248a35da896c3ad092a125c1d883b91b4e42cc6d2511d857234c2105c20b04f936060c08cba9ad70bf466a830324ee3692105cd6b0b82082c18d85cb1b4d35ae2e48dae810b021465c4d4d9a36463c6a640ab80fe125424b80ab06a60d5c8dc8da4858f0b1c6d24d5b816a02f46584d178a0e13fc942925d0aa131ce100925a80db124c24a806d18e6139a68ac5730ad6176c2ee8135245933de27f80cb21c9168e2d189ac8ef71dec6954cf18066126424b808d01b2009a639c4ff0021168e2d1897a985348b49324c1d892612642b58d0b04bd213642682a105362e7a426c95f053a242a3efccf71a2212b468147dd9a2a33c41348d168ef744b469245a3938630a411885a30532209435390ab0e064b1a2e2c58f256d168e2b9856b0ef617142ed85dd0636084411884950932078c24984ff0bfa1f7415d813902de067c0b987df03a631b463a89590b1e168a3efc5070a1e31cc6568d6b006a46441038d6106d201ec1ab884c8fbb15ac27f85fd0ef608442c08221248a097c96385350c461f722e2c4950b8a44742d687de8b8b30a424a849903c61dec6b78d57183a16b42e285cb04ee359418d91a1040e356c9468ad09ab7125424c81e318520844118849318e60a6441286a721561c0c636895918ea168e28e85a298e71dec2c0856b1ab6097c3114c1d892a30a427f856b18e61c0c37f902311a20a642fe8c1d18ed30a63bd85730ad6130c2ed8d8089af135c614511d98e62d4c0e98a948ef71dec28384ff055a15426a6c4791b4d335e6998d25095a34fa66ac3070612369a453c49509324472233c495092e0bdc23382f4914b369424e8d4c90bf353c1cf8cd4903f44d4669481d84aa44aa3f0d1471a7d1b662ca86d88fbf308c0e98b248ef74a9c27192c50bae125424c820d03be0ddc76d877b092a010c40f88a70fc244fc0e988731aca33dc1d98d608ef74a9c14184e3258a0e0c24a8499041a077c8359051103a22943ef885f03a61dec66b4d7d9a4e11e46be52c5a58e286495382af0bae125424c820d03be26b496281d312f54b1e24a8a26a58b359423c8d24a5832c245d48bc50b5a2d8295fca2d119e0a7c4e152b3a316027a957c31b04152c0e5818cd182ba054c66852a7841a496a105c20b2341) (ReplayFast.packedGroup 6 0x32c402086e103fa082c614800d015d082e2b9857f21ae05c41f141fd825a05f405d80b319621b8402b8139062e014c2b9857f06ca0f8c202412d80ae04e418b817d0166153c09680470dc2328c66682b9196a4a1465682692176000c249803503fa203a096c2b90416153c94287df05a204b46668cbf095a32b2168d2850b02124c01a803321ea0b4432c8d890ff60adc66e42d18b0243d401980351ade33bc6ca82690fc5082e2a783170b02124c24a92850572082c09680350066225487a88130ffa33bc00182cb093a49cc892826919e904b609c83170259082e0018493092a328c6668cad196a09a440a8b43102612740648203195507f624e8caa80af0c5c0be80bb0166021405880030596124c24a8ca71a4e0104370854f250a349466b8057218200d43f0889480af34fc6798573092a15ac69585db04d217245a54053810a014c24584851a6d014e2b9857f00a60f7c1ee84610ca1014e0be808503960df402b805319e6122468440579a6a12246dc405388e202ec059808500a6015c0018493092a07f46938d330a9e4a1415e83b319ae0ba45d58c3b0d660b3c36b83ee83fb12240b78cc4837f122c0e5818f861a44fa0bec085190605f463c80b7056232220bec08502de320a042c057000602e405a8643010a31e42a79285193a321c3708c91057a12b40c78c7f02fa320406a81bf03fa0ba4870914483fb1b8464883ad07720ecc64c8c930902076618b90e6837f021405c818f18fe015c05a8c790c864a14643854f193a1b8464884ad037e000c15e80410162160424a856b18fa07641d98c93062e43049228c8b04c632141218269154105f600186e119220af4105817d18fa32641dc81d9a34e1c5a0dfc0030926125401a8895093a32120c7c0b9010a02d40c08c78810b190c94280b5010a063c661836d197e000c321854f199a12642498d0b195612742b984950ad632b425681bf0bb231aa0dfc54f0b8e33320c7c0b5010a0db465f80030c86153c66684990926342c655849d006202c424a8317031e328c9428cad095a225c8608cb504d22d0a0c7c317031e000c05a808506da32fc15e86430a9e333424c84931a1632ac24e803100ae02c424a8043025e430403d8cb503fa32b42568bf3037e45fc35b8cc90b46115c17441bf834e015c02a86710cd21bb40ec81bf04ee132a0c7c0b5010a0db432184990926342c65580310a0e143c1b4818f22fe00c404284990c86124c68580b519560db40c7804306a632fc001854f199a127402b80b10b0215ac661837505a232b40fe88a700f632d40948747193d0b4600182bd093a0b9c35a86650d6206fc168823d073e313c64f418f86a602d465f80030c86153c666849d0ae615fc2498ca3114a0c5c1b98cc307be0ecc619818f1265229605a8ca30006190c2a78ccd093a124c24a88a5198644fc1d98c3b095a4a1465648a5816a328c001849d0c8601540588493092a4a1465682e7095a1adc44b8671218242e465a436d8006190c2a780b5010a333424c84931a1632ac24e80b1008e072c186865106c23324452847706d9229605a8643010a000c2a78ccd0932124c6858cab093a0c343288361199249dc66184751986000c452839f1a8e327a452c49306ee304a1b6c031031615cc2bf849319460f748608cb5250a32b41348b3903120db485e46e186c6194232cc0030596229425692728ca3125424b91b8810b021432141d583aa040a321c64306ce356a324c923124e0b9448a46479a3a05446744643817a02e46444635807e00f46b040f181e236ca233c1231b1907760f281dd0f9d0b1e60a84c51825072695d8aca832337148308db68293096c0e4412d808242ea095c77500d21d7203fc07f21d903c66dc83b31a11037e1c483a88137026c37040ab9a1a01b603683af0762340a036cdb10772341a007c04301be01b2001c003062644c2001cda9001e000c2448d308007000c670812b1a36463c1058cbb01e2003c23e91cf1b5a323c055863918ca351c0a4412b801e11f40018ce11a8e36b409580f11a0204b432786dd029336b4680912d1b4e003c2388493092a0b1c1f885c10b96171c6c391831b5d04ae242800e81e3000c0958ce0810315cc2bf8043008e0f7a03ec0412025003e0c8800319c2125424b800f081e190c6d4841f1a3601f46988131010211ac0b8816d05f632ec6808da5010603540a486510c9245ec3238da681030644234800e80fb000c67080f10cb2369c0928191001e36a420f8d1b0c86103c31a84671b4a0ecc85a807d010245846474635902218d232cc191001e000c670813508d2191e18b84048c8736a431a800f0322000c67085730ad6107c68d864322e6191c69881551b2e46042ee4647a2e615cc79991188c870644007841f1a3618d40018ce10066005400d9161191e054c0ad8d311b2e032c15a8d148c6b191c6988635142a000c67084790c8518d63238d31001e064432c8da508d20f846d386171b52000c6708d471a020ecc4918635180919660078191061a119a323c1730321190e6d38641862e45920c1c60d2576249204bc60d0c122522007cda9087236a40c8800319c2003c1bd809722ca190421d400f832236a40018ce106f6025c1bf916509ca003a04bc033092a125c1bd836f069611bc17a8183227e010c06b8179012d19062b98ccb09fe))) (q (ReplayFast.packedGroup 6 0x147444c86f50e621be4367858f106200bc01580df1066406c3b08d830fd51d3e22d848c8cab1edc91187a3244624d432a874f251a00a401587f90eae1fbc8298299207205143f3474f8f36166449386c70dbe1d3c7c1878c8cab46fc016802b106a20e4829928b05321fac4188821045e195249ad223005200b449a87a3067a1e6a49ad1bf0f2519561c58599248248fc12646538caa0e2c36592408aab155c2aa8029005605140b2913b0ca5249e1c59240917b05144de48a58d961a14920856304992266016802f0b1e128a44bc1e103c601e401282f480230044614489580223452444c0112459220e0088da290f300448fb485f8022295a252c011094909b6008826c85df0044177485d802240fa427c011205520560088888902700448e2480f802243023fec01122211fee008910e8fd3004484847e38022442a1cbc011072d03a600880e887ff00441ff40c9802203223efc01121751cb6008872c8f87004483140278022009a03dc01100f51e3e29c878e8f7b15dc2ee47a983a61ea23dcc9b113ca0a7c45e47ad87ee16f456b910702ee0c3439347a9a116424c3bb439987320e4c17d47a580220c5c858479d8232040a275c5eb09d506ee0fc81ba89f708bc27d44198b6210623ccc51f24a5086e238821a8f2b4aec59e478f8b6236423c4c59121b51d2619087488af715ec05347838a7243e23bfc58b1f2d1bb62ca90cc867b147c19e43958b321bb217bc30f05ed0bb61ca82ec8ef702cc769425f8642097a132c32104c909861908260837f00ec0df4751826604d420043a18b2a0e823a4c1fb23f91d1e2db8f2e8c3b179c30e46ed845e47ba2e1c5eb0b851b860fa863c8daf166482c412b82561d7a35cc5bd07bd1ade023804307264722131c32104c51ad60a891788d67149c019889d092a0064447837b1e8e0ca488946b189b2221a335c01120a119a600890648013047c0ae800920e1179625785e506b1196600885750bb246f41068dba8c8b048c23b8198814f04d4053410983d609a413d91950211190e00f8023029d186606090d28c2f02dc05d8dd68757046c08243a3875615541d145cd9cda3d9c10c8f708a930044066904f2182176a296c52309ba47521e7c0110086191217bc3cf1132008c17b42038b2235648ff41ad86420ab412e8261040606b40e345298e06217446844fb8b260a7495c43ef82ba05446fe436d842247b20fec1d32115004600887c2806317ac27d401180221ef43bf81fd0f2a1e74018836f0f4a1e6493686e9215e0df442787b922120a643c488d10f1d07f63bf81fd0bd24a343c1875107de1ee42d4860d0f521e741b684310f4a170c3c743ef80220fbc94687830b2e442414c878f045e1c7435386a50dee1b2c342879d10f647bc26182711a5e1d22265c2cf23d5017e211814e806b0d04660401180221e72019c53d240500463c4877f0f1e08c426582110b2217cc008851b255a00cc01a829900be21e2265c7b900d21e3a254c32108c30a0c2ed43ef8f7a07f43d643738b7613542ec40378b6631c2018c52d006200dc196843306a10db63c18033006e1eb41678ee301de1d42083c03b020d0d9629184a886c3123c66f43539d6e384c0ab8f34848b3d741228f7a8617447c20942e99d72495479b42e78fd23e7216bcde71d6a054c75142d182463b5215ec5951a51082e11785990a420a74853829083fb168429441bf837e149c01e8f0b037e148c6528f0721ba0c342a482d71e563c7424e87ae83af0c2c16b41bf8072398406090dd007a3c2c68780391cc20d8c0d3c0af003e00740478091096e490c17a418f81820c341b1917505e9029e82e83212311020e03e80970c16256a03ed2351249015e03488f680ab182c48440538b6e220a024c37711f900362208c6f0875002e042800b19e60034024834b20a90126684800b801a002c02a8053037e120c244848b0156015c2a7837d2096012202bc0030ad615fc2b985dd07be124c89e8c07187a0b3c1be8bac80a700348ed834b06ce012400691db069602c404f801b00260154005803109261264685854f250a01f409690e30396014c02b8d8e80fb0c5c09c90ba80ab00348ed834b06ce002c15c80499afe02dc662400b810a07f468980d5001a02c48d180851a260034249849900fa329c05b80831a4e342c2a78d23250a063c00180851a660af469f804900aa00bc6928cd7034e002c30c86b90cd60b9c05381d683fb021400691cf1a6d063e0c4817d86c2194203ec0310932125c03e400d82fa003405d80b3196202140b78d26801b003409681cb02fa02cc04280030596124c24a854f031e4a1415c8cf3194e34d469f8cd71a660ecc61d914702f6095c5818934831f153c006812d039605f405980850ae612542b585df250a063c16881fd1a0e344467e87df04150b462b9856b0bbe34ac24a8d351a7e335c105c5cd169507f694285730a9e15ac2ef812d0396125489e8b4b165e420c1d980ab02e232fa0c7d28505621dea02bc5730ad6177c02b80030596124c1348d611ade49cc1d985cd187904b62b9857f031e0f7a02bcd8d04d23592029c0030ad615cc2ef8493092a04b442f80572106014c6e2412d8b0215ac1318493092a2c7458f8a9d0cb233ba02bc003073e185c8a98b2e80a712745a1400d80a605f405d80b301620c5c02b8139025a) (q (ReplayFast.packedGroup 6 0x42040e9870304d609bc10e821f0992131c08c929a837b26ec4d281d7144201a40de8a1c83af288450f89ef0c1618245098a1d134a312c0eb4213833a067c444420b846e071a0d2c4630919068e24581a503460e043fe41d7846206f450f8a210b661ec42c881d70886231c27a8a0924921d2c4fe8387203644043fd898d139e10b409f820a83af28842d981d70e7a41244b941d78b2208c495141bd803228842d987ab0f5e101c292902f1bea44242cd8a1b131a0a642488531045a26ec4638555142615645048d2113de03bc0eb8599037a1e420ebca210f62110c226844f13fa27842de81d7065e14fc81382ed029a1fa442e8eaf036614620dec22d0b6617a439f873d0d0a1c6c8118249049a0e341c7908904e6084c10a81bc8ab328841ce89ee8aab352c21889cf13de28242cc922489eb051414f84f50d5242bc312873713de15062c8927e89eb25cc279c211052513be198888289db071c13f8ac0899f058c70741ff83b607fc10085da896f10c42ff44af9eca09a477d44a3a18e0ee4259443783ee04642e4907e8823081c106826286c306dc13140a9845e0d82003c0b70cfa19e433386370de6001c05440d382360c041d980d28757046c1f8857107550f1e161844924dd075622488bd20422b3a002c1e90cda18e40548005000e07521d2c13523350e762d982c30c4a11242f4838b082213c427a8791073a1cf2161c60b05850b862dd84d30b3a176a161c2c3074a0b8452943a7861a0d8c8e143a5858611243a185390f2216cc4d5433b878e11ba170c2e1058611243a1833d0cee17a419d853904221e442ac85b30b622d34598889b17ba146c8a48b1686770b0c3a1844906761e442d98a46867714dc27782e1067622740e784d50b760b0c34a85e90c0a0e9c5238391046209ac2b282710b0e176a19dc2c308921d0c19e86a9169a16cc3c884f3052e255a170c60d0586182c5a884490e861834161860b0b661e4429c8a92852f08c40a2829685871494170860105323804224860d119626fc0a282c285c30b8419d844907490b0e3a186a905850e963a1833d0d52442414c8407137a0e94161c2910ac60b0a203d1090a4a101a1ddc56305210cee19d84490e861834538853923f21e42170c33b05c2182c59142e188921d0c20785b30f222ad429c82e0875316ec01984d505be17641f283ba85c3182c23882e0874f299c5ee8a7c85c30b8421b433b88e2103c21d83a90a4a17f4190858722120cec251838b089218341d344a3875244243068af686770ea4884833b0c1a0514465441588e210ea1d4c33b08921d0c306833d08e2103c21c843b0a4e0e9420388cb028a26fa1d2c9bd028a232219dc3a5081e112419d83a90bf21d0c30689bf067a26f4203c5bb09aa223c1598cca875311c421b8743067a26f430686770c162e6c238860b080d0e9619d860d0cee11c420783a50c160ea45cd8437080f294c00c837b0a7a149c01984d5113a14e444d836f006a083c25b43a98676183488489be874f1d0c2f485b30f2213bc29c8565045a28e21d2c33b08921d0c4de833d8a62157a19dc449082a1b1c1c587430d520b0c14c833b09e614e42988537052e155c115822f0c16183419e8a9122124a34574433d8c1a0e2c238840f067a10dc54983a506de2b1219ec60d06790e96808923d1cc50cf629291090bfa0c8451c433b871611243a186a905860a64238840f0f2215742d48861087644244bb42c386160a4c2ae91e284971b1c341859901de0e5487883a483af075c16191c107b1080e85b921a82cb0c9c101921b09da479206fc5ef0a7a101a051c19f033a01ea027c0a3014a006c2a0404b8096013a028c6d70b320592027c04f0f761e9c30587c0809f0a64151804f0f361e042cc80510d7600a4017833b0f25013e2cd8d2101be1fd43f78757009e1f9a0b2c3892475037e3d1879b005e00b4015838b0b320ea4368868b049a08bc116880480a300b401588a4809f00a401581450aaa194c0b2404b8caa1eec3e087b701be012c027837700a20cf41258842867b208c403884124920a7c3b240518f6616bc2f38491005e0f941fb8841108616441c48dc90d8e18c44118231100d013e1bb884880971edc06f87b30096013c221845708aa21943d68876809f014440685310b5e1e4439f88530b5e164402785310b5e00b40158685211a12bc261840104e20a0c37a87f880a320342d7849105be0b9443283f720360ed43fc88770b2608b422a88530bce0e2c6bc8b5a809f00bc01583e507ee21941c490850d920e9a025c7b709ba012a026c2710801012e3db87b30946115c172833d01be15a43e4804b0f0e1ea43e983910b5e0a32025c47100960134028804f0342117c8058f95099e0664356866089471e8419ec3f7049716f45f340df81be092c28f8655067a22a21dac5bd2465092e06f87b30496147c19ec8990df21afc014802f0675092e32a824b0b5e22ba125c6551032092c2ca885a8497147c016802f09461be4367824b076a216a125c85b0a3e00bc01684a300520cf444088af08be1f6c2f486fb0d161bc435790190dee12440e98703185e1c8c261824b08020a0c3ff43b5805e00ac1f283f7074e0e2443740df8caa1edc06f837d1079092e16f802d0056165c116870f04960ed4138886f07ee1c8206fc37d01bd1bd6116824a81bf) (ReplayFast.packedGroup 6 0x51e23785bd07fa177204ec4e309ca4a942e0846f075a16f42ee83fd0796462c10b851919ea04246a040079c020d1c10a849b251a088487b8337221238042cd80070b7a177482e81471f563b6415482ab1faa3e040f780bd069638d411290ff0139051e88482ab0442166c00385bd0bba4424946905d028e06fc1fe8215093643dc27184e50b8207543508f6303e20aa413e8f790d3619fc3c28225016201ea0eac21509364a3411090f71c0210cc19b910903aa0aa47d381f5017a089433d883f013a0d2c70f41d5832e1704884840705324a340f8824304fa1a5c34f83f30cca1c1435a871305261aa485786250e8a17cc30a8611067a2b6c0ea88dc837f4a34884905d042a126c87b85c1080e012c7608ee503e20aa41558ed11d7602f40df827b04de0894763867d007a09a43168e9905fe0bdc77441bf8d3619fc93d4147828e047c09182ab1d75051e76c82ab023a3e02003d28d046a001c08980ff028e3b640908ff0828f047c0938eec800f101c8848221046a09bc946821509c60be424d90f70b82012c0038fab1f5e3ec47d18fb305520aac01f82ff03d63e9c7b184790c79001e88482ab080e442470091bf044209bc2198197251a051c62781bf055206040bb8273028a3aa47a58f391e8a3cfc734824324f608640034273918a22fc46788b7073a22d2137c4e503c1051e9468147229a03fc07e806f0036091e0578188828f101c9469109032e08548df8e010866088427182f9093643dc2728146846b46fc700822109c6101409c812f02264a34884905d080e0be410a849b21ee13942198197028f170402581e104de051c0dfc2471421051e0df81471f7e3fac7c08fed03ce0aa417f91431fa9051e14c81f1046a051c7e48fc71d8e3dbc15482ff04863eec13e80bd21aa1a6a11ac1f1037e3c8474c8f031e3a0aa417f82431e1e09f405e907c828f09a48cb82690212040c1c88235028e0c2a137c1bf1f563ebc7b18fb11f463c1c15482ff03d609a492f8fa68443380421991bf042a1704884840700964a34110826f054e332c20085bd20ba11bc39c91ad093607340f082a905560dec1a58405025e06fc1398fb51c3e3eac7d78fa31f4e3c1c18380bb04d210da139c273093a3e3c7728feb001238fa139cf9f1de63fd40048e4c84df166c7008433237e065c8848299251a101c50882470b7a332c138828906fe09342ec828b04d70c5c03d424d8faa20242a9887c848f026c123833d04362f8a123c73f0d96281c4f5898911861b5c4fc421b8a6e1e443bb833d0b662cb204dc09b04363142110c3471c0108560de824d032e442414c928d04d608544c489a1048e1c7210ac19704d6084411081bd09ba442414c928d080e166c0a282930d5242bc12386250e8a25f44d689a70e2a0cf411784910b5e267c22482150e0227b2135c1bd049a08840cb928d12c2258c4b782470cdd093626e82ed0a59091e0cb8231037a1374296928d0d4a091c27b821112c225ec2d982ed12d613ac4b742478d4e42ac84081970b824424203804b05324a341268995144e1f144bd85b70a6a074c2a9836d0e06087c259827304ea091a126c197046208840de84dd0a5a442414c928d080e16cc126896112ea1244176896b042a25ba126c6a50d22065c11885b30d2642bc3a286850d4e08840de85c12212101c0258299251a4124126898f04d609c41ca89f084d713742968407199616f44ff82ed08a6282a126c5390b6642ac84081d30aa60db438190c7043e30bc0fc8119048f02dc1818680844306f426e819722120a642038aeb116e22cc46788c90b66234429c81d30aa60db435390af218e09c4110908121561d146659193043e30bc19e85bd0a7e0d5c1dc89da832f065c26e81bd251a25fc4cb89b30b2a065c2618407137a08b44e185e9048e101c4de89c30a6216dc0cb84c3136638042cd88b9136e03bc2188d21137226bc43d82cf0de21be480c86cf0f2211cc1d142478716014c4b2419793860e1c4d99109080e26f42488299251a16bc2988997032e09ac2ca897f045a26dc2f4838b09d618c439f86830f22091c126845304e203bc66585bd120109ae2d78e0104d62aac1c5828d154e0dbc1bb843884d714c42d785e90922442414c859b0b821664116826b120629345c380ef03a6355412682cb0d0e1a0c34490ab20321a3431886cf0e0630bc3c8826f071e0e241d1830308e60eaa135c5990bd20e2c275828d0c621cfc3418791049a114c077826b120d065e4d98387132e101c4de85af251a06dc3398197155e2e1c1c5839d051a2e3c1bb8b6a832f26cc1c389972212101c4de85af0a4a12449468197199616f4264822d136e26d427584530e7e0cf2264ca3115562aa43d4845306722a9c1b78aa4832f0a6413882b30aa214fc0cb8aab252a2a9a0cbc22d1172065c4db44c7893a0c1c83b438d8aa214fc62b42ed8a4a166c17690351c0210c49468675039a01e4038807505121ff420285bd19950e1e88482a90b36348470084310a4a44242a8853f070e0e141538ccb235210021c3c317054e1002176c59b1a423804218928d0a4a4424176867324e10bb617682b323be1004012921c85db1544189853f05aa0e140128071038909ae3af88fd120214fc2de84a484932bec1168ab2843b08b44cb4215828a13ac46a41d78e7e1a4434987412156))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc6fc8e9a8ccf0fbc74f46659bfe0574750466182a2054c6f846559606320c6688c7d02a23202329c1611c0918f670a815b1e6d18e66fb815d1d2d18c60ae8e408c4f048c83d461b8c4e186c75c4627a42e05840af8dec8c37357470a45599eb2054477841158ab20452308c30f05f118160ae8dd68483123c2488c6c847f09047568eb3047e3ad2014c02b005e00a46f444f7807e13da08ac1151d220464759460183ca07840fb45ff805600b40148dde847706c411d45f985ea16de24b88268ae300bc0168f04848700ec1214245807609122acc11d0ab1157e0f781f51eb915762ae8fdf05fe3f822aec30706063f72122c03f007a3c22121c03d0072396a120c2450482090c7af45558072397a271c1f909c50b461ca82d0822b047c08e81151df902ce2aa8e6b016638320e0c1c104c5156609181171d25155605c80b51ba114c617b879089d7047427541118036044227bc0391cb913d605b80bb1b9d13ae09081151dfd139608b81251d29138e184916a8993182c2f044b39c26056c79a44a5893e3f4c0f78fa8893f07c40fa8fa483ef127c25281f703d23f02252c49f1f6e07b47eb449f83d607e40fa8fbc84f3465413c449b85ae058438f443782b2056c6ee42d790ce0b5a002c219000904266f281231bb204246f0441982320422203c10d0279009e0a79139004d0fce2ce84a4875704dc0658668874706ac0e24395824204940938eb2871f04e4202438d845e03bc6e69136870f008400d821686db0af428c433d828a1062081c61b02050a4e00e829284e70c2c1394337845e08c4551427384e6281a185c30b089211344fc430b9422111450242f78b6616bc2d88b2c843b08bc10e422d845e08b209ec19d02790bb61ef846d1db50af60d982170527006c11d428f88621d3a116c22d15e90806022820100f509ee09186e081cb03942c28d9b029d09d60b181611d7509ce22989fa84df16542cc8ae6849b114c22a8916846b07e4091919904f9088614190eb04ba029c79942159c7a3b840ae8f88832f12740de41478b7a49ac2ec404b805e00b40148e1a800f166c20380070096051c10a89d10f2e27344eb8197067a113c22689c5044227220cbc215000e442414c8197251a260439e90230e3a259a10ad109054e08d4946804b12fa101c4c785b7028e262c10a859b0802177426185bd132a261c298844d0f221d0437b887b130908d60258215091e065c2f691090532166c1178597046a093415384010bba130c2d3887b0de240f4318871d071225b2126d1090096166c2de824b854e177211ad1090532065c10a804b0b2e08bc0a380071c02101c2cd843913da27c44ce85b713ee08d419e873d20460a4409f824b22a2498a125c9d9063e101c4f8814713ee166c02589ed046a0cf43a08215032e11744b542358f3e113c22689d913d208861ba85bd06f219ac2ee4147809608540cb8e0122120a6494684070862051c28f8235045e088445f89f113d60c8c0a291f112d508862cb822f0a3e123c2f682211192230c45b85b707160c8c27583a10aca1aec3678d9d0dd90886125903d0e3a0882125c6f10d0621ec1ca804d8986013211ac985131222d44c7897d0b2a0e2c7c18145046216dc90f41479c0210c40038215032e4a34203848f0bda26044cc88bb13a2271c4e5822f0b2e16dc1c587d90cdd012e11a814709864a3410a80070096123c0cb89811306147c4c2887b0de2189c4b0423584961a9c11a86ff080e065c10a80070096051c261824d13a2259c3818998849b1bdc2f6851f10f627644b589f1063e084491c424b828e130c10a81970096001c88482990e3a259c4b4845912d508d60a384c3042a065c00391090532408c377871d12ce21ec4b542218cde25ba0ebc4690871051e88482a9028d06fe2428c56828f44242928e01000e0a9c66585bd090a41141c6409b8e72026a025c525221214fc84c837507ca08540cb8e0122120a6426184e50ba20de424281470a3e075c025859510f60b3c15e86f1093e158c0df404b832e012c118928d1539012e025928d0fe622220ebc4c3042a065c8848299045e0884025879f1111012e10a81970b824424203804b07fa27c44f689f713d216bc298844d067a25ac4ce821103ad08862cb822f0a3e21ec16786f1093e06fe81e84f9051d051e0038215091e065c2f684070b3622ec0a3822f0b2e1e5c4e8807b07fa271c4e483890b6a18c41254147800e4a344c0400786de44241538e01086646fc0038147037e281c22789dc837f112422a89de828f28444f384471431027617f8680800f46fc70084330442001c2cd81472212139427185ef080e4a340cb82ab030a027414c817f08de09bc2de85dd06fe01ec8c68017049a08ec13981450f161f74836409d800e027488491bf1c0210cc11084e509c6166c0a381bf0486065c946829906fe01ec3ac87f70f961f9440185b3197907568c5918d029d06fe2f79109237e38042198221251a166c0a380ff013a07c427184e50b82101c025818502fe11bc2de85dd06760dfc03d918d2566005c11d906d000633940058ccf18fa2c0c66982ff23090276884928d1c02166c8df8433028e03fc10a849b044243dc04e811f02460aac756409d86fe46fc70084330b36085424d928d044243dc29284070bde051c27184e500f6005c2a183410139) (q (ReplayFast.packedGroup 6 0xa7c57840b58f7602f405a8e768f773dd405b8e6e89c7049c27145e182323bfa2aec55d043217823dbc5910b1e164c56641b39c6e085c0d9825e8f6b027c1a4801d20291ece79985771cc51ec642688e285930c4c18682c88f5f30fc20047ad8476161226bc4d718ed1eae5af8bc300d22c1a02bc90900ae256a3d3cd3708f236e23d1c5b10b662ca23d0cf011f260ecc7cc40a98bda02a2143c60914290a1614382848f3f0dfc1bd807a8f2f01dc51b44c78f2e11cc23b8f9883e707cc263479b8a9e10023cbd00d08f23e6a1e5c3cb17251e560608c56838309fc0e046e18dc225722afc3ef0abe07d433246b58e32326c35a47939a3e1e3669c8153192d070611b81c08f173b440ae8e2e8c7318e478046058c0a39c23c3ce251d8a05747b646bba4f602f435d405780ae257a1e5c3cb18d11e162df90948ecb1d9475d8e1702ae3ce222cce991cae116476c478182ba05446f984191bf51d963b28ea902a637ba3b2c15d02a2381a370c6e112591d8629591148e2f1c5c307860d12bd1c5e4ad860b12b91b8648585ad11f11786370830705fe3a1a181c303060e400a2a4d24d183113de29f8368817302f405c8e2e89b313647bb80bb1c29136605e80b91c59127e001830705fe36da178c4d905e10f2e0348b3e84a3143c3f48cae813b001c12880030a1e15fc2498499092e16f414c83cb013a224442891f5111a110c28e82cf106e0dbc42387890e2e21d204ec54907f609441fe85bd000600bc24a84970ad61d6c3ef8d170bb6363c0088d7f1ace33dc27b8099093e02c401e8d3705ea048c04e8db28a93110412883fb07fa16f42b585490a0e13fc2a8837f21c90f2e128850f0932125c38b82510b4610ec30582510eb6363c68b8d6707fa17041d685e108320f2c684475b8bae22822f0c57f0b7a47d41548dc700220de42f0471788d21c5c23486b710bd1c861c592828e37051410147178726110421245af8b262b2a27bc37911110a16142807a88b313dc76343c7977606f2128c72104a21d6c30589ec84a31c5c1fd85bd0e3e094419082830bb6130c3908299078e182c4e686d903790f1e0038a170b7a0c8414185db09aa130c003844107ca1c6c3f6897908b21d8481485af078e283a2d7cbbf176616bc8974761842227540de85e911ae279222cc91108b20f1c814893e88b324444a88459123d1c6e5af871b172e40a422c8b6e8e2f1c5c4f687610c161c823b0c7170eb7001c4fa4759a04a412238bc7170b7a1c7c19082830bb613742c887210532182c4dc875b12e21d623adc23113451d663a792ac8eaf0aac174474b8c161dba38bc5bd000e0a9419082830bb60dfc1fe871684a300642ce852304a245c42704721800e1c8438f88cf0eb211044fb85bd06420a0c2ed84dd09860a643ad84dd09861d2c3ab813f028a198c508475b96c21b645cc4759853216f4390871f06420a0c2ed84dd09aa130c3ac8c23183e2eec39990ab14ea1c0c59247598e421c7c46785bd06420a0c2ed84dd13861d643ab897a8eb304fc0a2910514211d5e2c88d050e9f14740de474b94b61b64547472388d21ada390c00714591c7e00382a48e372e2c224875b17150946296859d0ad209446d547178f7e22222cdc59b08191c4e3778a628e1f001c1b6c36d08811c16490891d11fa01a447447019cb2086477c461f8c3e1c5c08280d51d351a86003843a8bf34a8421d436da20a10ea19bc3c30bf10b462be836c835b0aa40d642499c161a8208ec11d05a1025619b824880bf025402f41bb824606ea0f3c1e721711796047906889cb0474272432b8a4a474a06fc49501bd0b4e19582d2876b0fdc1da457b8aea15ea07ac3170a9100ae01580f48a6714cc2f242ef86420bba37dc07b1026104237cc8cb117201a445b44e18b3a13842ed46f58ace49a2379ca150f2a200225ac4b5112d1bc618782f48ddf1bbc227844914c11bbe543844714d11bb637686ef1242112448c46ef888e113c4a046ed9296246c22a893a8dc33a0c1818e80861702d405e8e7884e709cc1858a188abf157c7ad81f11ee118c63188ee6825704ac3be424d8dc2093448c8457125d1b8649c894108a2248235fcc470d7e11542298bda8d7f2f9422b8c2c8d77472c0cc46758d7619d475c81551d4d19d635d815f0ce91aee76f8f8702a23d3a35acf571dde05447cd46af9c923d5c0a98f9a8d5b36840aa8d1e8d43364c0f1823704bd1a7e8e8861a8d2f047476b4695803a027a333c283057515662ac8f9c89eb199c7ce40b389ea02ca349cf9306ae39c2332c66502a605446f24691874614621f7c3ef15711a3618d85da81d315ac2c0857f01d113d605e84f48ca7055c0ac8e3a8c7b194c31e8f868d133d640a98e4a8817019c031840a8d0f164c7c6468583ea3cb221bc00708810ba621b82e884a309446cc467b8d0a19ec6f181611d951a167b98e0d02c63ac2341c11909ed19ee0ae815f1c51194e3298e3b02a63d3a329c1550ca5199e778815d1c950d461a88f7687df199c1f781531bc5044609781108c0b181472a43519c5a0574767425d89fe143c1a8420b84c2082c12e4677883e10f233ac1591e6d19be06b92bc89ef09a40024315807613da160c3150581102603c84088cdb08dc13141f783ee0914316440980ea102224dc421087510de3da8ea702a637b216bc49b05ae) (ReplayFast.packedGroup 6 0x2c52251c07b0fbe1ac21aac29f08be0df42ca84a30aae0d542c883990ac74a7c58443558422179c5928c23175216e446881d30a420d522abc29f0b62115c3bb85d30e7a408c468882524ae158c2ab8d75160a2a6417282830e11128e14f85a5053e14e425185912492413419f8afd045e148454d8d0519da0a0c09f831d085a1fec26184dd0db22c4a251c5390b6208445e68b0b03a6422435390af21561d1425190488b2b0a7c29e85bb09820fcc2ca85af078e1cac81e88d1135916be14f87770e7a18841e345a5963249245e94595853e2764924899a89b729a45328069147d0e6614f85a485f73fec7fc83b11e250b2622f82c91f2a05540b090091ea2473c72142c985f631ec17c839905910cf65d6806915fd014e228805285c30c842f484950b760a0c80882e10bb60cf426d85f1014e165414c820a8b2b16543bb873d204623444bc459597a2299c5fb83890422123c2ca80368b3b0e440a284510222014a2a9c29b0ba5129e0779286867b42742dc84a711160cf45b7828d17150cf684e85b904620cf43c88c0f0aa6314a2c6d2491821154e2ca8d7a8a9308bc05443bb8a424ab21dbc3bb2461013602688c486e7115c386404d809a0a5600386f284e30e440548714822308bc2c680a98bda0a52029c14523b1013608887e50a9228540268c371726305c1c48b3f18d230dc2d88a8b06e62344190859d0d4a2b8c0548c62809b04443f28549142a09c457a8b95149e0134879901105061a0c4de84011776074c26186070e6501365278af516fe2dd41c485910bce2ab4369822d137a014c026920e84e31f942a48a1504e230e460c9249168109c6088827121e640441418611237a100426186650a3a0edc5948a7904624ae21dbc51d076e154c373924917762cd452287330e563414855903d027e1c2c85686468aa729bc2948b1a876f305459d8231209909c63d186d3076e2ca453c8c3511a2154c3538271215610042618758876f16bc1db8a9f24922b2a1dbc22f209a29bc58d83b718291b4e01991b70d6646748958441054a3fdc4f6437386e6319c5458b3f0aa6234413886a7080242ac3694759965229e43818c348ccb2a2459c852918c10ede10885d30922074c01b83b7218d191e53188d1162116be2c885ae8c2316442c78c12822304441f0421b8cca086a2d2c33f1ae914be04d86b487cb40746284111918a044450c429189ba071a088c00702220a44237843b06de1fdc2979045014a076417443718c8e34da148c0070fee14bc14886110fca4114615811108d617c422182830f461d641f2903303b2160c3fd82e904c613741b8809e87cb41141f280a505d20e9405385690b7616923ead15d1a590a46220811108d6110c1f282910fca1acc3d185a50eb340ec3c845a58e7e1cf436a8621078e30dc5f78c6705ca1692360c34b05ad1a0e6198c1310622e3a308d05d054a19d22e9c7590e39169661b86c1182d14be0bf81108387070c3bb44eda092409443042759a7633ac0ae8c9884e715fc2b9868284373acc70781571e61085613a82148387409427941118fee001c00c81c3055a0aa411487e7243209cc10d811105ae0e9409a905d01f222542b48221004213b2088c367197204440c4421b800e1f9c8c78229193604fc154861b042a11041b786b30ffe46cc29781ad0f6e086a297c61b05230d1c2b441c3800e1fdc18b81c30522486482284050cd604bc09a842104e6062400382e90caa003421d84410ff60dbc123808f0a8634f2210c18925860dbc82542d38d562342148c0070532199c31941c3862e001c3fb9219208a19ac15d8299038609ce4a48931120a23bc924892483871fdc18b9219208a19ac15d8299231e001c2d282910d6a09cc8228c9b231e486409f814d23e621e440982630386458c21082d30fb11086196916c85a71f5440242918642463c8d69219027e006421d84410842052c0a687e906de149c359861105a608dc2e98eaf0aa2213c2d3852f0fb20f1c39590190522155c10d8b950ffe1e42169c13f10ba0b4c0e3826304560a4439583c70fb31f6459f45a58fee0c5c90c90450cd61c7c15d421b8b4a1cf44198d05104e29e45468457043520ce28e89ed186620c69248b38900b26e44188a45100a2a22418cd050b1e06f2413ca63251e2faa0ffc1b103fd0a4680c903d05222dfc5ca877716d109d613a8e1702be37ba3eccc3718d22e4c60b8c630b7217a472782310712123c2ca87d89047199c82e482181361aba3ffcb7f0ffe2e5240cd09f03312036713815d1d911a0e2c087e919b502de05b86829013141c0e58368900f026c80048058b1e1b8a401c32104c220062bb85da8fff115c5b447fb8ada15d42ed47f986360e3a3fbc317071d1fd627284eb1d6d0fb63fa83ed18891fd642b8c24840b2f3c1f58bc8838b08140e247f38fe628b43078a2a8fe718343058a288a0306ac68543298a020ca48b647ef9fb639fc10c8fc48fdb19bc0c447eb942a152695d85488fcf23143f2ca17053e26e23eeca8d0c122a2a3edcfc322363eb23eac51d176d18ce4c58633142d0d0e06683428f93046c3e447d3818e0d0a3e5d017038d1f260938efc816b02d47ba8e6f1efa3bfc3418f6a8f8b048c08b8f108687476c6e183428f830dbc8ed47bb824a045c7914371803a156a1b5c37106d619aa05ec84d1566))) (q (ReplayFast.packedGroup 6 0xa844e041d383a6001c1b78a05017a00dc4ca8a11088a28b434389d683a700dc0e1c007054a1f041b7837508e20cbc23581d3000e1f34220902d229a070c30d4233875e0ee478a421f9cfa3c5c7f482039fb202dc7e141d38082011c27b41c38ada067c1c7865882cb2a1c62c81d3166d050e7bb8f4302a638b20a0cf7f24523b5a081ced71efe057471940ef9c4e3d040a98f7081db38c48f48f7a81531cd42c98d8309d2159201bc33f006300c44e18031136a013401b8031000e03b4081838b05920a345b6837d07d2162c22980a90e4203bc9468aa6820703b41648b7324222d8a076c0ed16e62df4218845f23e63024214927509be0b6c5ac814b06422e0407e84cb155103b6076837d08ae4a344db843108be10a48a681a123f61c62076cb6316ce10c422f91f30852302493a84df05b6052c5ab832116d603f42658aa681530c9c1918b56806300dc018804c80a72b446138c1117a60a6c2c6403182ca00c40298a7f150e29d4003928d152a050451e405380a6001c076810324da02a49468a3900d228ba054c38b028a08f414d822f0b3202a42d482708207001c5418069148503b60038a6514c216a42e1928d1465014e5368007251a28d414d859c80630594076837d00a608440a1853b0bda001c0e192470c4a00c414c829b20a6105c315928d15cd00c60e18145000e105c9158561045e00c428d81028387001c51d85ed18622ed462e928d07d20b842c58ae118aa0a6c253838d092206dc1958c588287014c5ef8be90a4a001c8178bff158e05062d585c280a72f4c6058c1120ea051402985250dd218948578141175210d48df8d4b156e32cc613858715a20a642d58548828330440a28bd30a7608442f6862b183e414c14c9279045e040e817899481db059408191bf086a2adc65982990422050c0a0871b141a03b44fc414385e627740a286e70b3e2af42d485c282831cbc1ab814513d5040e0b28539042217b4003810305320a6c829833d0282050c0e185a904064a549468ad284071504170928d15b1070e003928d15ba150456a4143800e14e40a185a903860514191920b06b62f6422e86e483874a3455f41438d7e2f9419c8bf482831cbc17989eb028a0a3422a87828207087c03485a9077610240768103028a2c9a081c211040627e2076c58b0b5201a41c481c308ae0fa43bb814302821cfc39e86cb0daa498c9109241189a0ef41df823301da0b8c08144098a72084420485630a824a3455f80ef0e3a48bc910440997aa48dc5d043bb85e60d5c0a28c03251a115c2a98ac886af13cc0e190af18061d1455a42f397960eec5e4421f800e084435f928d043e0bcc1ab8145185a2b742d885d286af084410181c318590bce3978cbd1819087e5f28bcf246e2e920b2c45f181210c42f68165043e29fc52d8a750a4a38041c485fb09be2a541908a8f0b560fa451e822f0741087e0b2845f0862068400384b7085245348fd871909b6115c4b6416582ca073e00389f7145606d62d689ac82cb001c29c82110862117c8f981a1096e123442a842909be14941c19275242a102482e82f323b60a6409f814d255202bc2b78879039a1ad42798517036a1a9c85781cf21021d1410f85b902ca0d5c31886928b731ddc4f18069133509c653d8a390b6208bc138459d94ba29c43978a6b0b3a28d219ec9cb028a1e3c19e459f84221e3c1018bda8b1b16ac2ce45418b62114c1ad44518536264a142c32105090eee0a2878e806f00dc19fc37700990a1614285dc859316a42d88b8282cb2f6c0348b0c806f0134164803702ca2e7c5c58b8516de1ddc39e909724da2de20b2c037009a0b240b28a971892300462f8053028a1ba4857908716a90596507888b140616c40b280530c4a1d0c3bb416594ce1ee465e4037809a00dc4e18037059205945be8b6515e616cc146838b16e5059601b82c90b62059490889b682cb16c42cf8b6708a61e4439e909719f60df45ab403785920a7c01b833f17be30c40a28b3304620594605433f867e0a7c1dd814508a2415c30989ac87770a7c2c68b36867f2fa45348145067e421c58c433f828a0a7c35490af0c4a1cdc2a08bd2806f0a7c1648607006e16e41be83ba806f297c5ea8bc9161a08442c8838b067e00da303c29f0b62181c22b86110dce290c94f8a6c8c2314dc14f8211197a41243a0873d2046234492b861d06fa2c02303c29f0dce2c3c94f8bca8b7329dc520814508aa08c470845a58b1e4ab22b1c5b11746428c52a455794963092170c2cf0c561b3c3bf42c9859228b416489c105c226ac0348a288753291c0348a9286ab21fc5fe42e194060d5414d87b9135625e44c987a905c228921aac9e50eee1cf4811897911a226aa164c37d06aa270c1648609137d0b264d789b50a4206842d889b108ae26cc2c883890eee1cfc39e86d50c42445c2fa83a9137a0b9416443a987520c844bf4417978a2ec45d4435586aa25b41aa837d0776302c5ef85b9175d0eee108829f07762724290831f07320cfc20b91dc87770a7c5868bc9174208c42c883ba86ab0d5414f896b2492258a1aac35506fa155c2d28562894f08bc25345638ac616be2d785b98b220e622d7cc270b120e622b1c5631751169629d837d04220a7c3bb87410e7a182481192570c3a274a2abc5570b2b2ffc6638bd28aaf0a7c3048bcf2492) (q (ReplayFast.packedGroup 6 0x18ec0c38185019e06361f7821b064603ac23c822f064e02dc74a40eb8a2202dc03540cf8062118c234843901d606140c3818d082e14942a8853d0c02141c15d85f70bde18ec059803108d20eb41a380ff01fa036c93e8075019e169c1ea81cd009607dc23c82f304820cf6306826f867a28344f9839d1351090604a89f702ca09bc120838b0bd6433a0fbc2431f1607dc317867d0c96041477d8701044508b650a81b7079608b495883e5253110a615282ba882f00c4209c46306d9102624d83dc844b492c11243f384ee28521f5c0ff01fa01bc8d143e98e261bbc54084551519047e08f81230d2d047e7bf811f1d710b9e17381bc87532a5c1d48a5287cf16f4085435786ae3d22101cfe91e92056c71940ed81da482410143c787260f6c1ee85bf0e4d0f0e1e383c31c1d0f5e3cb812d1ad10f1e0aa81611bfd05e60bc8ed88407080c7bd43c382b63cc21b2c36509cd0efe0f781f503d23e82000c2250d0219f400090a90ae10636170818d01690ef688288da87773884761815d1ed10ee671f815d1dc9046e272811a876716f4234866307260ebe0bb83dc8743313c16b439b8f1611d4766815d1c550e5e627914d03110c8e191889e872b46c41ef40e58c860f0c07282f487233a347938fcf1fce02dc7f9438d8ace15b41ee40a99c7602a47a7435b803e0bd21abcef71cce3d0c05b8f3c867f0f3442543399ce23db47808f7f016e3dda0abcf031ef23e047b780b71ce5046e27587f502363a4201cc03f0072055c7428e751d020f5c743432b864e37ac0a98ea4865319847aa432782ba05447014323864637840a98e9c864705740a88dfa85b7374c728815d1cd9047608e839505b50bce79d81531c450a860f181e1003a01c40574271854209c419142e1824a1f220e9cf8503a63d3216fc59516e1039624a80e4829f25fc4c289910b5a25f2043c087029d0b6e7be811f02463ada117cdd5045e39ba0e4c1c91f09053e80b8397021e053a164ce1302c63ada14dc3fd07f601ea117c15d1ca508166468d2c8407133c75941d382a638e20e4cedd02ba38e20e1ce7d04063c5a0dbc1c9142905e67c0815d1c69055e01f80391cf5042e07f80fd20ba042a088cfff07663c62054c1571dbd014e87b82070a561a42028c46f100d00c6028811100610146054800705e602a40298051000e2642029c037067201460548007006e06dc2258471022205e423783e100a6426c0e1822f05c216c44f983e71b7a01420e1cb7703a62e22029c44b07d616ac6de8dc10c1a0d6c164805282f302a40038037036e11c408881c302f2081414d82df05b618344e942df8e9a06f216dcbbd16c2123c16d429b800e27dc30689f2840b14f429284d10b423304189903482f302a4003803708e20f84088832d08660a6c6048d2106f615b481991af02f2480419487a108f20b7a0e1c0a9000e00dc23883e1036e070c193820514461b5c36686c30c1a0cfc5e04327800e0cb4219829b1a4215b481991af240208141f382de840b30843068c22838702a401b81b70b6a112c17281c3000e08145bb860d16f508162da844b05ca070c0038205184e154c53842058b6a112c17281c30c1a27da0dbc111006e11c40db840f08de1ce4054800707c208141938dbd0bd6001c19585ab0c1a2f4c2e18b7086572ffc5e78b6d0b620b220dbc0a9000e00dc238811107c2081419581b7013611bc5e58be516ce37046de84a68657001c193cac70c1a2b0a0dbc111006e02a4003820508e20f840db8433065a0a6c690856d206646bc90082df9dd63e640ae8e448537453407e839b206506de08880370152001c0db8ba70c1a2e920dbc111015200dc003820505be1b5c368868b064e18342d5838916e217b4117829b094e0e8489b849117f206dc1958bfa864f1b5c363901917fe16c4226904914c90b7e0038bd30c1a2f3a102c3e7040902a60548993015200dc305899481530c9c088803708e202a416f83570bc62e1414d8b8514fa174c2d98b3086af0d5c05442df822200dc054860b089a16c41c683910aa60b7c539850b03850b7e01b803305be070c5394391806e11342d883af137a0b941c843af80660b7c1c8c1c316f10e3608880370152182c22685b116de154c53340a9815228121adcb7b171a074e1f3901e815328b405e80371386074c4fb822f0b26179c1f383890dae0e3436586cf036e1cc4054852d177616d463641d38b7614f426083f313ee074c1e343578c1600da19fc725144d070e36b86c9208104460e18111006e0cf64c883398c1a2652088c1c3006e0444179ca010c1a2812088c1c3067200dc088860d141a26fc14d86e682230bcc5088a2b0222270a19cc327006e11c41f0846b21b20ce42f4860d0b6211344f989bf1b7a0b2219cc46b181228ac17989f713ae270c83985ab07120e342f6822f094e06dc1d08491037a0cac51342e385c6182c3068aec864f1fcc01b4323853e25fa179c5cf13850b8e578860f15dd0b8662e8c2715762f8436b4111872211140a285ab0222104a16dc5ed178a129c5d441c386de070a164c22f00a1074e27e86d68387074c01b81c3000e182c50141c3800e00dc0e981c30592182c56f82a105b50b2622685b104e2182c16482db8c1611342d882db16be32f452c42db8dfa189416142c9950a154c5c542a184e2114455842718536) (ReplayFast.packedGroup 6 0x8480b81af036230240389275255240a437a917721a101c629285ef0bee017c67c851903c214fc03c8071070902f6002817f01da45340038167017a0aa48e89053042a338c3798477047e053a05ec031000a05fc0bb80ed229a001c0bd816705761bcc0c280472402039409e814d04a2057418b80bd079a14942f785f708463abc15e82d101be14fc067415d816604540ed839b08ee11e422c815d1c8d076e05a847302ad04f621c80bc81cb00140b380ed057600c4900818502ee453429285ef02f60dbc4518643017a17dc09e8317079a039209ec36f008e04f43cf837b03871ac417a4185806203b4003800502ee05fc292817b07b61bd418b840d0bf6061421c842309ee1e5a0c2c00502ce03b415d817f02ee00c429286f50bf6228c5728785030a0d1c3b04185800e1bcc0a781bd067a08740c28a2a81db03b40e180050552089c0bb817f02ce00c48a6869f090a075e1ed813d008e2052076c1c3000a47441548229044e05dc0bf81670062075c34f80ed03b6202c21d86b70535076e3f981b707e6268a0ebd14d0009070e0028167085106662e5863e831f0fdc405410b813a202a05ec6050c72040c3c380b706a1001600280bd06ce00c40b782a9030e060416b810b20ba16fc0c783da817b00141588005044e00c405e846304da062205ec005017a0aa425c801d004232e407e82d6817b001405e9207055200c431e82d7189e075c0c440bd800a0aa405e90fd0806159c2b686c10062313c82e80ff072e03f41ef807708da008c17a853d0a9e12ea05ec005055200c405e818d86da19d205ec005055200c41f5836d0c790016018800502a202f20c2c60d135a25ec51382770e8d05460ce81a102e605ac1558403071a0c5c2cd414196aa2d4c3078b4081b7036c0ed40bd828200c400283ad02de05ac15580bd040605446c98271094a3f647a78f170c2e046406a8225020905460a080bd000a0aac101816b02de09c40e140bd800a41540028141006206840cf810f033a0dbc293837b017a0114251869503c502f6155816b02de05cc0d08151072218cc26480bc82a3400419283e8828300c400281a106d904764498a148073047401c8a92823b18343078a96821f4414657902702134a7486840398c162a52002c031000a00e4214800724ea159c08582e906ce0624086806b062e10341be91da80d71234029c4c70de500e600282bb0062014c68b8039054a17bc29285f700d6043c1e283d10f5901ae0c485e501820d7c12382a1034e00743c2403980a6364c68b8005057600c41d6806b021e043462781810476047415285ef0be6149400385f707a618ec059821b0eca157c2ff8141052a352c1c1838104da080465b82dd00720424322865f0e2218542e485cb065104261a98f8b0b961b6a035c18907b60a942f7852502120ddc1c181a680a701ac2428052819f0f3419b40538852001c03583170062014c086840c80a710a4035905d062e001401883ad03120d9c1f78053204e4ad2029c21b03ea195429285ef0f2a471c1a38341003e023c06f851905ea150c191803d0436045402981f70a2202ec20c85c91c3101ae00282bb006210a42f980070bee0544238828f1a960ddc8ed8383019e313c0c0826d023a0fbc10d83230eca02cc0f2806b0332197432f867f0e22088c30a82190b9608ba035c35300d6172c10c8a8314a2136c22a8a94819f06241ed8247031e024406741518852001c00280310212313c0c0863b07de086c1918765028228540db85cb04ee08bc10c8a44828311dc2398352821306241ed83a70c32063c1a080cf811e037a002c2bb0062118c00280cf013a042482e82e9230e3bd404f801d03b504260c381850062118c234846d019e0cec18a82bb013a0c5c00284290bde49d426f81930b3641748c38ef5022648140a082e9013e1f4c0e681f5003e14f48b184e71d7a0d5c19c855902a20c2c2e4830320ee3b8c24e8ebe819f00140c2803108da033c214852524ea159c2b683df096a221c44b40db8d62078a067c0050576033c70082a4819f00140c38185006211b423184690886033c2f792750326159c2b683df0de6036c19c847906ae03ae0a98e4481b70c3406387d3013e14f41ad40cf845a0ce423c8fe31fde3c8c74480b71f950016018846d08c611a415d870f000a0f2419d83c1019e345c20985ef0bee16140d8909503c5033e01884630e1e00141e083c920ba11b423482bb019e105c2f785250bee16dc31d86550b0a0a4c2a1833505a1033e01884630e1e001482e8187030a0eb431d83ef04360c8c075805380a61e040a8815d0b923822029c0530b92106408481531d1d014e3308eaa800b00c42368469082e17bc29280cf000a345c6c59293004a00740d7853d066a1462002c0cf082e061c31d80b3030a00c4236846308d20aec06d8a15036e014c1f7811504360c8c07585cb04ee08bc19380051d29014e029803081b7033c20b863b030e0614018846d08c611a415d818d00a717dc81b8319025a14942f780530f2e0e141eb80fb00e216fc010911509cd014e18c85430bde0d0407f80db00a601d42df8364819f105c29281870c7602cc0c2803108da118c1d685510a7a1804067911b112e07840f18673062a01e403a802500420b6407d81150de607dc23c832a83ef00a42888f8b0c3d033e01884630de6)))) (q (q (ReplayFast.packedGroup 6 0xfc042800f005e175c6c781230d0902660368099013b0fdc04e4099813201b440e81350ae615ac242868d080902662b9856b047e176c04c823f0b02098c38f423f8eb601b6036928082374a1431a402b9a6a334c689811b0fe200aa106c58104c6046c89441b98006124c120406d847e06e403687a683a3021469380bb190501b6003806d001e1104145875317e20dfc33441b9847601b40078003005e124c24a892512861db44a2811b059a021414188a70a2636fc46c88ef03a206e46a0406d8ae615ac2ee828b001e15cc24a856b0bb22044261820d06ee0e0c1be88150ca20f3c3b980810ed61d9c3b185b500da0b9418f853283df1dc43b482cf0ec5039607280028187030c6a181ef1a89049609284671a6908ee6738d528237000c165881e801f046c0008581001e0a0c73185730ad6176c10a8212801f046c11d800f013a15cc2b582b50ff2176a08dc23b023641742b9856b04a2153c23042518476046c411823b023604d418b800f04970274202405d800600bc02e869d04fa1a046b8415f9b3e34dc0af8ce88237046c0a7920102b1046e125811b24020dc2125c0070c76092c13a800f0876168c11d800f013a143c2b5804d04e61134227804110122112125c0070c76195400791a4848715cc2bf82ec8483348c0cb8d3e847f0a0c895423b8ae63ccc00040fb889a113c422400f88e2003c1fb8036801f003c2b9856b0bb21774408820d02660e0c8c68f3301f5049609381251a55030e6a18d70801f003c061811b0916003c061811b0ae615ac15785dc8187030c244800f029e15ac2b9824a801f003c061c3f7045d003e0b0857f0ae6030c00783dd045f11c401b40c382c211c42b9857f0ad617642ee820d045e030c09b87c307b200da117c56b0ae616042bf816119b608bc063834b047610fa0acc7d522ba344c0ac8cd2847746fc052422f8ae615ac2ec85dd06320834063837d22b641ac1b84205991a0814641815b1a2505862388463006d022e0bf81f7045e022a062ca1525760b1a045c08b02c20d2c8ed81608117058411d80c51972370c0459112847708ec0bf800103ee19d40b080c7047d08ee0b081f702fe013c33a4215802a0852117c5ef0be210ec3568d38835f12b4435411d823a06bc307860b115906be458860d1155058611d81f700020c84201817f0c7a08bc113854d0a9e06bc80a81ab02c210ea117c1f700020c84201822f047605fc156815d04be08e48b9808d0b961fcc50a423b83ee08bc11d863d00020c84201844106fe08fe1bd82bb026609fc8c680f8847708bc0fb9213057508be0fb80010642100c16b91a50c3508b628384ff254e1542112c06700ca468210ecd2519e6002c001802f228201743388cd703cd045e08b8d2b023233ca08bc117024633f210ac06301f1042619681088407182c1f641f780020a8c3f987ea83d315142a541db844e1e7a0ebcd930cda362a0e9c527068214620e6ce651cda054c6e941418282182c3068b508393155c5bc41c582fe0ba20e1c1531c4906c671b866d042d06be1a38440831b1a6c33f8222830b183c5ce4175883610ea0b0c5f1083a444a0aec3c3097905563058bfc829f455c6418d2d02c6334a08dd1271a6d03de16b841f0c3503b67a980eb81d63e62072c2ff060a36c206fc7ab178d033e1b78440817b0b843e285e11ef902360e984b302c20554701403185620aa416b400587461a8c0e64001800a0abc0008031011a03b430d408d8062000400280f7054e18f2018c001000a0fac9008184800300040188007017900c60188001011a0fdc04e80e507ce037c30d8005051206341fd813b018e033c8fd40df800a0004046803107f60fdc21d80e50d6e19ac1bf8440811b0014895808d01be053a046c005011a44ac06f818506fa47ea06fc001017b1214046c00502ba0002043c4770f15000607280bd006200040ba808d0c320f6a000c0010062039400280bd054e05dc0d74001800205dc05e400181ca00c400280df091a0a9c04380bd01ee0ab433d837d087e0e4c1ee85bf1c16090c1ed919d01660c3408d83ad06ee0bd40128271038a07241dd8b9103d20c1400041af871a100a06fc005017a03dc018808701ca037c0bb8007035e053e153861a81bf039400280bd01ee021c15382150de611cc23b82c9039102f60438005029e021c05e803101ca00146278d6d07b6006c30c40bd81ca00140c482a70741021e07280870c761232043c03101ca001405e8c9b00c222142de80df0766021a06fc00702ee06ba05ec03101be00140c283bd0d42039405e86f2835f16f42044185854e19d2072c17f01c9057609d924e829f0a9c16b40e582e6039209ec0390fba2852072c0e501be0b5c076c2a7000903960b98005054e037c31d867481bf44ac00240cfa21a075205ec63b098d01e6113826c80e3011c18680a2800b0014018817f02ee03b48a6807100f2089c11482a903ae1ca41fa83f903a901e603880ed000a05dc0bf8167006201e4292837708620a3c93a92a9062e0fe481892270706128c162407981da00140bf80710a4a0ddc0188177229a190c03c8047017a0c5c1fc82f50d62205205ec37703ae0e040e140798062149481883db090a17ea038c031000a05fc0bb80ed229a059c05e807105521a7c82d90791e8e037c211901680e3345c29282bb01b6) (q (ReplayFast.packedGroup 6 0x17682a802b80ba018c033802b001e103401f403d8022359c01e8d7f000600bc340405d802234dc042805d0056003c1f091871dea0eb41358003002201b46e58307005e125424c8113026a04ec0978ce91b1e342406881f9020e09a40ef8d6680db003c94b405d802200ac0078495092601743d380c480bb01740088dca80bb0044015800f254e1e9c50a8059802236e42e58d8e8057003c2b9857f005600fc24091f5242900fe040800f044a011c0228043002212546e58d671b6603c40d7402b8022064c283802b08e20044001802f09fe125424c8d37010a0ddc3288db3007e0bfc02c8dcb0aa203948a58d8f1ace026409185c90999016600180110ca236cc17f803f1a6e003c01792af24ba35fc13d8d8e8057004402e848d02fa11c400185a30056351c005812d006e34dc6dc80f10c7e182449b402b80220ddc246817d08e2016401b802a80b300442388003075a34dc0af8db919d20e7c02c80e880bb0044246817d08e2000c2328463006e00ac40e8d47001634dc6dc8d8f01e20662015c011000612546d98db919d20e7c3244011801e15cc2bf801100ce00ac02e848721ae05cc8fa405d80ba004427f806d205e000202ec05d001e0474008405d891200ae008806300ce003c015840d0022003c02e802b09fe15ac2fe81f700d90176008802b00ba003c1128047008a010c2b9857f092612548fa840b015621b4431886910d613146c28cd680bb00ac03a80110026458402e40758022003c3bc87750c1e1dba02ec02b0022018c030806500ce003c0fb805d040901b6040800f044a011c0218493092a1dac3ba87710ee613140c8405d883e0752015c01100c60184009806500ce00ac21a8431042a027c0f781d50ca900ae0078011008e010c2b9857f08fa47d424280ab10da01b4438401180ba01f4015801109fe15ac0618075026209cc2fe81db087901d6052807500ba01f40158011001e020c89e8a15248a025a041c0cd04ae4a2404b830d0105030e154805c814b153c02e40838ae615fc07a407580fa00ac008800f0ae615fc1f09165061e351c1f1405d80ba4994008843b001e496c03a802b00fa143c2bf80a480fb01f427f856b022e17f203ec0830186004400785810572491413182b719b20b8c03e408389fe15ac08b85fd0c76045c008814f0b46003c04141178552030a07ac3d9009903ce0079290818713fc2838551001e004492d85810822168c0008183001e232a04bc003092606e423c8dc5032e353a03ec00f0b0249141308cd9036d00ae0b9807d005605f408d800f01860044320809701e6491407a40f3855a00aa03ec02b00fa16040008c1d00fa13fc2b585fd00560824061813300fa004431d82050f3e19da061c07d09fe15ac2fe8011005601f4079800f0b02030c130924519b22364470860f11bd030e015807d002203cc0be809701ca030c89988a7248a12540dc87cf119203a484140e5819a0392079c581092612640008d0b04c901f601582b700564914008800f03ee025c001802f0596124c03e82b30c8205f4092811b01e503d6092800f000600bc165849301e744f450a894f0fc2021423c8dc503e6353a072c317101d01f604b817d093e00ac08d92450022003c0fb8003005e0acc1138d1703ba01f43d28113025e002c796811680fb003c0018495227a01f44aa892922660e7c84140c3801e46940ac807c812f153c015c02b00bb004493085a3001e07dc37c402b82e600ac007822d057500ae008802b001e07dc93281490c8218ec152817d01ca003c11680c303a204949328c730c6a08f402e80970b4500ae932800f00560c6c8d080111de903a6001839f060a021423c80f2805713fc283855101ea160400884ff0ad617f48d2800f045a05f431d8261000203a401540f58a0e13fc2a88011001e07dc31d80f502d203a207ac17d02fe00ae0e8800f0476496c10381e518e608b4001802f01ca18d401580f50d0235f2008c4710912121423e80110a9e033409b838125121f7c9228125227a04a42a7800f000600bc24a800b025a072c942811b01561f3c6209251210504de008854f08fa121424484710926126411d83770ca246ec072811b026e089c0e381dd0336473c0a780f50371066e11d8573001e15fc2c0856b19b6056407a8d351a7634fc0b8c5c70d7d04de1548011801e13fc28380110aa20e048d08075026e4a3407f4137801e004427f85070aa20e048d0807508fa0df4287857f087e0296862842c80231214244800f000600bc283858109fe08ec1c0855106fa0ddc1168383234231cc32881e50822081c0728635014a0744316865b090a122411d847100020042015c58104c636d401540f5800600bc042851280db18242d1401183360832007c00f00da122c07a400f80220204023804300da003c3b580ab090603d6008800f0ede001c0b88778802301b409b8139019615cc2b580f5002104de940806d019604dc18b866a826f01b409b80cb0cd22fc20b8c60b0b4503a62b9857902e205b407441eb9afe359c10c8cc4822f127c04c81171a5608746914099813207e40f68d56813336540f58d6e80db01b42b9856b0132153c2ed4099855a01b627f85070aa202648e6806c813302642b9856b0a9e430a0f7c003092607ba04cc0991afe01b404e8d370a0e13fc2a88003092a125c8598db305fe) (ReplayFast.packedGroup 6 0x5a020c1450be60474019814500820a7c417404180ce00cc0098015056200041418063008e0114020804300ca015c07d88730fa2028407b87ee80cf00cc009801500020a0c0318067071d03ee0198013056200041418063028a17cc0228041087a0dbc04d87ef0fad019602280410086087a031c5bd23ea08542c1826080c305142f9811c802f00cc0098001002e01940338215071e00d4200829104c500560b9801380c2018c032801300ce00540ea40a1808e010429f832f06d1005600a8471006600dc00a8013027e05140198047076a4404050883b10b2205c29085910dc620aa07bc0fb009900563e381450c12005450a8723009902860a286090f8d00563058144802700cc0a285f3008601040c4816100c60054009806101ee02840ac843d029d056601980410086062407b816100c2019c235838481ef00cc02180410312018c030806500ce0dbc10a815902be4acc07b415f80660104021818902c20dbc0ac846924320cb42f8808b0026005c1538217000610020acc033042a010c020818902c2022c00081450be611bc21d85bd0cea0274799414f81f20ba20a2c145000e1efa0a2c14f028a22c20a7c073006505263068294828b206c4168069115504ae3758384806700cc3bc8007025500ce3be874b03421d7402080330086062409f83770ece1df43af812b1166042c0a284570ed500ce0a4846308ca1dac3b3877d008e053c0198772829f1d743be87a90ea905263b7860b0ef900ce01986090ee9051e0108748828b08c42d984ec827b14fc891413ba30e0274822413781820e9c1b18527034d04ce125840c825b0274206412987a20f1404240898112148c8f041258b660b0c31291e709f213c435582968217118c08581a302160fdc088410b87ee118c085412191ee257c49b891f0f52255a08dc09d2149045e18d870700f50176138805c822300f4246410b80862f5a062c5bd018903ce1c984ef195d03c60fb807881bf2e6c3068b9e8103437c514407982e60584045910900020a0c0bf82bb240e110431e4075864216f41418f330bb60ff4444405d80ba233202dc3f507f21f7a02cc47b007b016401e843100b62504476890300d2001c49e4073a51a000202dc03d00b2233c003805b07160ddc039828d0e0901b603a88fa80b723fc475806912510166000928d0079015e17d8233022100f6040805b007a24fc217837700ae257c48f89111256016449b83b515ae0c3408683830ff9016647b85b3063e14dc1c4877708ae1d0439f86bd0d861b543cc835912a20b9425f8956807b0df4238803706ee10fc00082ef01e217c4190805b08fa037c26b81c906aa0c7c1c18381007a108c0a6811b0752009410b800302ee0f6c8ce927d1452162c02c806d168e0b3c2628d6a80db01a46b18b9680b703cc1bb8381070611f4036805b0df219ac3fe91b70e75016e0368383070203cc1be86e10106016a036c47d07060e041bb80f306fa000480d8117087e00f4304810a807b00f40368caf1a8e01e408683330df64342085c37708fa000480d89e30be20c841be813f0846053408d8025042e000c0bb83db233a49f408585910b1e306a085c9d321be14842fa810b0e661af43cc81bc822f045c2c492c105be04840da89c2824329d41cc8b7a82370bbc1bb838110ba0bd41ed8d47038209b208bcbc517fe2a542d78b9c82172c843718b7681e703cc238803701eb1be437040f3845e0e041c1866b0802135426e84c306fa0ddc61f829901e603d40858933121a1b64491410b8eee1d0439e90ab0c421c2c083cbbb129903d648b891511d2492447e40f3927224b447c9249121503c6802800081d30ee47c7405b9226148448588e309f6234a001c00300b5039600181e881c7000c0e9400580060012045c00301150386001833e81b7000c1a140d180061f4a066c00301c1032e00182208113000c04440c9800615ea053c003014d031600190fa8127000c04940c38006096205fc00306bd02ae001906e814b000c88940998006038a04bc0030a310216001858481030df404040838b7a0a12040c40f087d01f613f8281102901d64738069121d01ce2d485b311e901b600f802506621cb202ec8b9053a22d202cc94718e900fe0a283b6807b32bc81383c7066601cc12340358ade1ef2017d07901b500ae0c7810a80170fec00540118a0600d2007c69f0ce9002e1c681468007003c001806700c60044206800a802301b4005c03f0007002c001802b0a0e13fc2a88317044e0322005c01100b2000c0158139001e03cc957831b0402064c0158011001e04f40b781ea8007004402c802b00060b2c005825d019600bc31480111b72000c674839f1b960b2c0078507092612643758d0b0b8e354460d402f80060b2c008825d001e153c639836f032602fc0f5813c801700446dc802b001e000c017803d1b9601748a78d47047a002c684803b09c6363c15c822c80bb00446dc800319d20e7c6e5800f0b8e27ca01ec0111b720164015800f09fe00f4674914f1a8e180c2d186f3040615cc2bf824307b900f6008805d192a003c0018db9060a04842a7925b18e635fc0f280bb0079016600880591b9601b40088db90056003c287857f09060ddc2128dc7237605c202cc05900db122c0154059801e00ac008850f0afe120c1bb83ab084a371c8dd80590d7d))) (q (q (ReplayFast.packedGroup 6 0x45b421d8159235a044c09781c7048a00748e380b30112015420f821b064609f42ae907c811302cc014808908ee1732044c27d0d361a64317865b032d01560598245005203a40bc81570c4e0c1c2ae8fd0807f00940028283009200ac3fd90d102c60064044803f06de0dfc1a388cf05d205fc212852e807f00141418401208614fc8c991c0804b0014141804900560c8420085db0b76058c00c8007004a15a48c980890a7e0e940269043068e182c2f18121038a1c62012c0050506012401583210802058c02685db0b76169c18b87fb0012434414c800702b246b409d813504c6071c01282d90c1626ac29c804d01aa00fc220836f00aa178c169403f803a027c026916f22d2405c174803e80ab26f457c8b8503fa2dba024c2830056100418b812c807f14e4460844d0f221cf481188d100a900ae26a84dd0986058c14c80070056230401f804911ca23dc47982110e9e1244060837d11ce0ddc1b988e88093130c26a803f1182137400380cf137a032c3d480491189033e46886a7215e42ac39b8703020e255a01fc90b11f214a44ac402b8506135426e84c302c60a6400c80070056033c5a78b4915f62d54599851d0b1e08445dd85b5255a1ccc01f822b0dee15d48de84a1014e0d82015c00702c600dc14c80d30c16135417b853909860354381802b1886234422686aa81ab14e437f908d20461cfc4688b5d0a61034e0698163006d034e3058007135500fe26e84c3000e033c57d8b55169e2d24599874f177614d42c787330e5642ac36f903d007e3414258870b02ca04fc8568b18819f137426180cf0dfe1c0c0158c6d18ea084411885c4819f408c31088d1173e2eec5cc40cb80aa242a015c4c309aa3ff2004c56f100100161548229044e0ab40158009000a10da063c56f03fd025e2248124812b01640ba4021890a03ea008c0c70f69001602382ad0452089c0158009000a036c00c86a1065a032c008840109ba14040724011826a0e940104005808e0ab41588229044e00ac00480d30f5e033c0008019000e30fc18b854d0a8e06fc00880970d660014107852d00ba22cc090860b0f6e1d3c04a92ad1215033e00380ce81a700041568229044e00ac4624009855208a411380d3055a00ac0238009026a0e94010905c8013089c15682a901b608a401580d301aa0064003800881b7082c26e880280130ac4007805d0182036c7c38fe91e2e3b7c71d800904d21f6a06ac22701e5034e156879a805700ac3cd4047855a089c114807b0802011c8db91bd0b7a01d400c80d308da03dc20340d3821a202a060c8f911de182c47b40bf80021c5c46240a9822218340aa409181be182c0c2402d82822cfc1438b40804315a410580f90042342c0af401f86ce05bc31e8001003e3cdc05482551e92048c154818702863d5c23b86ba803f05bc31e82a7030e00b40b7920d0122007c054863d017e351c1ed830d06c60eb407581270f1a00040c0825b02fa0f6c933818f01aa0414255864d0ce2079c09b8190805b02440c08187005a03041ed85bf06c6099c1ae916c818305bc048801f030e02fe263804c805b05bc0c0817d01aa483404880eb024e007c35783b1020a193c1d386dd005a131c0694091803e05bc3c680a9026a029c18b8158803f05bc906801f012100b67c981531c81007e281850506ee05bc054863d0002096c0c781f1030205f408c80d50076061c3578253064208f4238878d006e03041d681050c9602bc0c9801f003a064415484d9005a03848be830d01d6411c8af91ab200d0246238816f241a1e3431e80a9017e00040c38181047a096c357817d031e00ec06a8119018200dc1d68105015e007c048808f032606440d382a909b200b60f8802d0c96142432b862f06fa000c0b481978c8a3e2a0c9c1f1023209a40c940bf82de02a40c0818708e21e3401b8363017e0f6c09a838701f1064e13c879c8323070c7b6418f9ec2054c70e417d9bee054c78041718b7a02742ee4163813a401204cc5f1084e15d404c40a985d2058c15580a90ca6056c6f641639d4e38140b187570151036e2a380da82d30c4c16a415f8472097a0a7c15708f23f347458f251fca02dc7f841398356156a096c13d091604e4096413d862e053a044c3490626031c09e808882b310142de840c80af04d402b414f89160e3a0a2c3172195002e1f1800b05e9045e23481a10176028a07ec95301fa2502088cbff0c1e300207ec00101fa04440a286e1000e257c3d8851d022d0516088840f06de0df4376411786de1e24490411193ae27dc167851f0222165c08e8623145a045c2fa411d839e270a08bc8290e65044600088e281ff0d9c8cf818881fb000449640fb834200f202cc47f00b103de6a380a701fe03f41ef80771ae503d622d8485195102ee1fb80f4817302e47bc80bb1c2d03ce09780568027004c08b405980260162051c0130221028600980f280eb004c03a407d802601f202dc01300b500f6009803c8107004c041407b80260a6a033c01301450196009836a804f004c01340638026068a030c0130425015e00987a4808f004c4444045802613ba021c0131029010600987fc8067004c3f1402b80260ffa00bc01300f500563358013802a06840094015828a17cc08e80330026005401b80010506401404e817300c500560098043002a010415a80610056) (ReplayFast.packedGroup 6 0x5402d401f801e007c01180b30286000431e8255241a096c11e802d00be012403d8d4701da1fb401980308093049c11e805f0b96010600e8042806314b42e0814303ea1e4c1d28049014e012c2dd91d705ce1a241818626805b0004011863d04a61e4c00f8321005605841178189020200b401840238342004c02f8023027a04c404482ab00a20de41ba804080a3026c0288e4902b63d5a011c13100e201e407c800104aa05b4190802301ba024423685bd013a046c35c84d500e502460008255011b04f402d408980020c8404c82b100e210ac03090d080ff034417440738de20bd418885de80d720347b8406785b6383c2e6807e8017002c002404383ea010a031c06705d1017e035807300c6017a041c0c923790206000800480f7004c03bc16300d901c60b080f080df003c92c40118022476a036c667001f003c002406b80e62862034c0c32379018e304868e80bb058c02640538012098a013ca490c1601aa00ac2830001002e2388027006d00164678005118a182c005807a800b1be4031800507020e0c00a82bb00d20074459403980ee01bc1fe8082801700e403685b3118a22e4459801d116a002c460844d00ba174a005c01d116a00e4036800b00e20e740294065800a464a003d18f000d00c6018806502d60692032c0310de611c40b584c7011601ea018c03100263c02018c0311e46062c23c81a50de500c679183ad0b8216f40098f010f7611e40188f1f06020192018c5c100263c8c78084790f7616f41d6803100cb0fc4632865b1e6600040ca40319e460bf418483051e523c6c36282bf05b20b542ee84d300ca46e2003c007006100fe003803e80f7001c38b405d800e017203ac007012901ce00387f2801b001c0064071800e24fa036c00711ed01ae0038a4680d3001c1524067800e110202fc007142d015e003843c80a7001c4954035849e00d2022c14f08ee11cc05a4043831a09f201ec12f0199001e9468006807304744af402788b644041c9801301460fe405d800101ea05340a5918f007a0f3401382c10071009e01381c1008500f622d8013014602ec0008393008a00e60108bb8805b035c016403181920032016c1290cdd005e018843a800f000400388b3002e04742d4928d116a015c67f8c090532110c2e988b8800f00b408e800700d900b600b811d0b5200f419088b50072015c21890fd11720a640168017023a00f401c8057086222e403490fd0532149419088b50b42110c954831d11661c74353845d00a5015e01c8057004243f202bc017023a00f445c805700720c8445a85a9053217dc0168443049a068405d848c80af0ddc01c403d8072008493a4039802e060c08e4031802e052408e402d8ba622ca00bc073000e232a009c1a10562067c0098167021d004e155816b034206740cf8017000e16f40098001006223140608061005a01ec0388394805b001c14484e101fa182c49f839d1255004e2de82831e6612a403d8013040e00f200bc02d05560684158819d033e054405f824905d614f400b820105e204aa016c1a100721bcc306860b00ae1c5c0168091012e316a02bd28d04dd00e60d086e100024a3495f87eb251a0aac158803900ae05bc0b987ee80af4a3415581a1056205bc02b832480b701842004059835207ec82f92ab038d015e21e836f0152113c2238c5f0c1e317202ac1090859014e478805300e62d1a029c05300b22ce2029c0551656014c5a4405580aa2d1c02b80598c162d2202bc3ad006e23c202ad28d000223c2029c10b0c122d12024c5d1014d011e140827f002d00fe21d8052807700ec22690a0807b057c8714031800222d2012c0ad042d00461a68010801f0aa40188025044e0ac402b800e80630014158803102c2022a018c025000a0ac40354025804a01cc20a80050de60ac401e4025807e009401882a9055a17c4000814d084606cc052403fa40e0d3c1a282291b860094000832105520ab40d6826124fa15f4072402580020ac40128471007b00f402d8036804b009494682b1000a00a401f85f907c100fe01282b1000a00a431d82a9055a057404685cb142a020423c84731f110096158918f007a00942f790be804b0ac48c7803d000a1bcc909918f01b20ac400280290a9a151c04982a9004a06cc000402980b2022a012c4c700be0292005c02508d2045c003800b254100962de80a102c60092005c39308d200a4005403b950e111453f403380761552015c10b045d00a604e85bd075d002e2de839308d200140bb83dd0016059c44e82bb018e00a2005c001022e001c00285bd072611a42f88bed02ee059c00582bb0baa16da014c5d5018900962de814b1e6612a48b983fb0e0e019c0238666803b007414180050576018c030819f080201d43fb401d850608f400285c102c600ac86887fb003a11c4031822f06fa00cc1bb802123b6109412680b91f36403c11a8ff2803b0a0c0158401062e058c00e87510809007601280050506012401583210802058c2ed85bb0ff6002414c823d000e1704131803f0ad200748ed80290a7e154428d80551216257c47c8953042208c42d24055888245a417491ad0f9500a601f800500561704003823d06420a0c0b184010bb616ec02480250012098c2b49043003b364c300831706de149c17c88cf003a46b4008401d86de013418b90d10052)) (q (ReplayFast.packedGroup 5 0x463c1a881150015000e00092010022004c0a685f1002a020400f801b001e08f4211918f001a1704141801d02ee05ec0d88003095200242dd82630c02364c0598115004e005c0218087095d005e035817908ee019a006c0110019004e0088007002e005418b8013000248040088007001e020411e918f027604cc26c8351008e044c081801907c217040204019802200540038013013a017a00ac00102f600540408011003e001c00c8283007d00660008015202e004400f801b000e003c0bb84c700ae149c0178044802b0204008801f0036001c00085f10032328426384230029007e0bf80008033000400d817b0031006e00880070026020402e805e80330044009800f00020a9c0bb8044802b000c874805e80270044040806d0019004604081a1002604f402f828300b50036003805e8017010c0814007804200040038161231e028a003c4710002020411e8321001e002c321837d23f601f40b483510206136408f817b02ee181431c80b70f0e075c02c80e709ea0b9c40c81ba8003000400a807b0506023400a801900020a0c00e807b001e08f401580110b82003400382e907de086c00d836f01c60dfc2a187fb0802007c02a8145030e044c0598042803f005400d836f000200ac03d804d003a0044003803b08de1d9200dc0150056001c0318011800200540158007050601ec00c801101a2150c0294011803203442a18011235a100200ac01b0556005200dc01b23b60df402f401b800e0ba4010805e802b006c00a8001000e004c09e87b300bd006e00a800100da017a00ac007045e004c33a863b05ad003600385150a1a005400680d105ad0036000850d0a2a0344190823d002a00342e0850d0a2a001c0078077003a0a0c037806507de086c09c82630aee08dc01a803d022a010c05880b3011e00940574015801a0184037400d80be06842868515000e017c010807e800f001c0108014800f006c0008015000e00342ba8f3300bd006e00a8173005201d400c8001064201b412980850b7601ec0268283030e351c12d801d0b82006c0ec800f017a18ec059801f004e03bc25784791e1a09a47dc401f800208f41df8043044619e431b81cd0ef6376c6ff401b83c2051c0f14015803600540d0801b80460584051802302c211c401b801f07f203e46a3801b01fd008e00f80230cde00b40188189006611bc1b791db003d00ce00f804f0be240cc2ba80c900d100c61b3801e805b022c210402380be00042de8019007202aa00fc02d0002008c31e8255003e0dbc01980312066020c0fb403380020c840b8805e806311bc410402d86fa007a011c01f06fa0056009813d00be) (ReplayFast.packedGroup 1 0x5002202040008007002a4804001805f001e08f400085c1050600740bb817b0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24462 : (runProg 6 (evenMask 217) (s24462,get4 s24462 0) p24462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h22 h46 h64 h78 h79 h86 h95 h96 h104 h106 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24462 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4310 u127 127),(R Z7763 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z5162 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2287,(R Z5752 u127 127),Z2287,Z2287⟩,⟨(R Z3208 u128 128),Z6769,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z4641,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1432 96),(R Z5285 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u104 Z2485 104),Z5966,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3550,Z7009,Z3550,Z3550⟩⟩,⟨⟨Z493,(R (R Z4817 u78 78) u93 93),Z493,Z493⟩,⟨(R u4 Z1827 4),(R Z5446 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6202,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3787,(R Z7198 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z5076 u22 22) u86 86),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5553 u93 93),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2943 121),(R Z6480 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4125 u22 22) u86 86),Z7441,(R (R Z4125 u22 22) u86 86),(R (R Z4125 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4373 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R (R Z5182 u22 22) u86 86) u127 127),Z1182,Z1182⟩,⟨Z2328,(R Z5780 u106 106),Z2328,Z2328⟩,⟨Z3331,Z6808,Z3331,Z3331⟩⟩,⟨⟨(R Z277 u86 86),(R Z4692 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1519,(R Z5322 u91 91),Z1519,Z1519⟩,⟨Z2582,Z6032,Z2582,Z2582⟩,⟨Z3589,Z7057,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4858 u78 78) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1877 53),(R (R Z5470 u91 91) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6284,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3854,Z7275,Z3854,Z3854⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5094 u22 22) u86 86) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2157 u46 46),Z5654,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),(R Z6556 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R (R Z4153 u22 22) u86 86),Z7490,(R (R Z4153 u22 22) u86 86),(R (R Z4153 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4513 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1300,(R (R Z5213 u87 87) u91 91),Z1300,Z1300⟩,⟨(R (R Z2400 u78 78) u106 106),Z5808,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3417,(R Z6865 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4759 u22 22) u78 78) u86 86),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u65 Z1692 65),Z5367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6076,Z2665,Z2665⟩,⟨Z3683,Z7092,Z3683,Z3683⟩⟩,⟨⟨Z605,(R (R Z4882 u78 78) u127 127),Z605,Z605⟩,⟨(R u104 Z1952 104),(R (R Z5493 u91 91) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2844 117),Z6350,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3884,Z7332,Z3884,Z3884⟩⟩,⟨⟨Z892,(R (R (R Z5113 u22 22) u86 86) u93 93),Z892,Z892⟩,⟨Z2216,(R Z5701 u127 127),Z2216,Z2216⟩,⟨Z3052,Z6679,Z3052,Z3052⟩,⟨(R (R (R Z4185 u22 22) u86 86) u127 127),Z7586,(R (R (R Z4185 u22 22) u86 86) u127 127),(R (R (R Z4185 u22 22) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4592,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1337,(R Z5260 u87 87),Z1337,Z1337⟩,⟨Z2432,Z5838,Z2432,Z2432⟩,⟨Z3475,Z6914,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z427 65),(R Z4797 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1773,(R Z5396 u127 127),Z1773,Z1773⟩,⟨Z2707,Z6138,Z2707,Z2707⟩,⟨Z3735,Z7134,Z3735,Z3735⟩⟩,⟨⟨Z666,(R (R (R Z5057 u22 22) u86 86) u87 87),Z666,Z666⟩,⟨(R u104 Z2008 104),(R (R Z5531 u93 93) u127 127),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u57 Z2927 57),Z6422,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4001 u78 78),(R Z7407 u46 46),(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5142 u22 22) u86 86),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2240,Z5725,Z2240,Z2240⟩,⟨(R Z3103 u128 128),Z6735,(R Z3103 u128 128),(R Z3103 u128 128)⟩,⟨(R (R Z4252 u87 87) u127 127),Z7671,(R (R Z4252 u87 87) u127 127),(R (R Z4252 u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4340 u91 91),(R Z7827 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R Z5166 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2292 u106 106),(R Z5759 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3265 64),Z6777,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4649,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1438 96),(R Z5292 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u104 Z2495 104),Z5982,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3569,(R Z7027 u46 46),Z3569,Z3569⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4824 u78 78) u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1838 4),(R (R Z5453 u91 91) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z6218 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3801,Z7220,Z3801,Z3801⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5080 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u57 Z2086 57),(R Z5563 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6506,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4130 u22 22) u86 86) u91 91),Z7450,(R (R (R Z4130 u22 22) u86 86) u91 91),(R (R (R Z4130 u22 22) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4400 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5190 u22 22) u86 86),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2345,(R (R Z5788 u106 106) u127 127),Z2345,Z2345⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R Z302 u15 15),Z4721,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5331 u93 93),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2611,Z6044,Z2611,Z2611⟩,⟨Z3595,Z7065,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4865 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1900 117),(R Z5474 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z6304,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3868,(R Z7288 u46 46),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5099 u22 22) u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2161 u46 46),(R (R Z5671 u106 106) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),(R Z6614 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R (R Z4162 u22 22) u86 86),(R Z7518 u46 46),(R (R Z4162 u22 22) u86 86),(R (R Z4162 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4529,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1311,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1311,Z1311⟩,⟨Z2404,(R Z5816 u127 127),Z2404,Z2404⟩,⟨Z3425,(R Z6878 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4763 u22 22) u78 78) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1706,(R Z5374 u106 106),Z1706,Z1706⟩,⟨Z2670,Z6090,Z2670,Z2670⟩,⟨Z3708,Z7107,Z3708,Z3708⟩⟩,⟨⟨(R Z621 u15 15),(R Z4887 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u104 Z1963 104),(R (R Z5498 u91 91) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6370,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3890,(R Z7349 u46 46),Z3890,Z3890⟩⟩,⟨⟨Z914,(R (R Z5129 u22 22) u86 86),Z914,Z914⟩,⟨Z2221,(R Z5708 u106 106),Z2221,Z2221⟩,⟨(R u64 Z3070 64),(R Z6692 u46 46),(R u64 Z3070 64),(R u64 Z3070 64)⟩,⟨(R Z4190 u87 87),Z7615,(R Z4190 u87 87),(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4600,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1349,(R (R Z5267 u87 87) u127 127),Z1349,Z1349⟩,⟨(R u79 Z2440 79),(R Z5852 u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3495,Z6929,Z3495,Z3495⟩⟩,⟨⟨Z436,(R (R Z4802 u78 78) u91 91),Z436,Z436⟩,⟨Z1789,Z5409,Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6154 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3741,Z7155,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5062 u22 22) u86 86) u87 87),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2029,(R Z5535 u93 93),Z2029,Z2029⟩,⟨(R u121 Z2931 121),(R Z6436 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R Z4012 u78 78) u106 106),Z7413,(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5148 u22 22) u86 86) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2245,(R Z5731 u127 127),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6740,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨(R Z4258 u93 93),(R Z7693 u46 46),(R Z4258 u93 93),(R Z4258 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4348 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5171 u22 22) u86 86) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2316 u46 46),(R (R Z5767 u106 106) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6783,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4668,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1470 u31 31),(R Z5305 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6002,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7038,Z3575,Z3575⟩⟩,⟨⟨(R Z543 u91 91),(R Z4847 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5457 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6226,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3809,Z7243,Z3809,Z3809⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5085 u22 22) u86 86),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u57 Z2095 57),(R Z5569 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z6520 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R (R (R Z4136 u22 22) u86 86) u93 93),Z7466,(R (R (R Z4136 u22 22) u86 86) u93 93),(R (R (R Z4136 u22 22) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4473 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z5194 u87 87) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2377,(R Z5795 u127 127),Z2377,Z2377⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩,⟨⟨Z334,(R Z4732 u127 127),Z334,Z334⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5338 u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2635,Z6054,Z2635,Z2635⟩,⟨Z3633,Z7070,Z3633,Z3633⟩⟩,⟨⟨(R u68 Z583 68),(R Z4869 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u117 Z1914 117),(R Z5479 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z6318,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3876,Z7296,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5104 u22 22) u86 86) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2196,Z5684,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6634,(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R (R Z4168 u22 22) u86 86),Z7549,(R (R Z4168 u22 22) u86 86),(R (R Z4168 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4564 u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1319,(R (R Z5232 u87 87) u93 93),Z1319,Z1319⟩,⟨Z2412,(R Z5822 u127 127),Z2412,Z2412⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4782 u78 78) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1736,(R (R Z5381 u106 106) u127 127),Z1736,Z1736⟩,⟨(R u120 Z2693 120),Z6106,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3715,Z7115,Z3715,Z3715⟩⟩,⟨⟨Z653,(R Z4892 u78 78),Z653,Z653⟩,⟨Z1975,(R Z5506 u91 91),Z1975,Z1975⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6386 u46 46),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R (R Z3978 u22 22) u78 78) u86 86),Z7380,(R (R (R Z3978 u22 22) u78 78) u86 86),(R (R (R Z3978 u22 22) u78 78) u86 86)⟩⟩,⟨⟨Z926,(R (R Z5133 u22 22) u86 86),Z926,Z926⟩,⟨Z2225,(R Z5715 u106 106),Z2225,Z2225⟩,⟨Z3086,Z6719,Z3086,Z3086⟩,⟨(R Z4220 u87 87),Z7630,(R Z4220 u87 87),(R Z4220 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4616,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1394,(R (R Z5274 u87 87) u106 106),Z1394,Z1394⟩,⟨Z2454,(R Z5862 u127 127),Z2454,Z2454⟩,⟨Z3505,(R Z6942 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z461,(R (R Z4807 u78 78) u91 91),Z461,Z461⟩,⟨Z1808,(R Z5417 u127 127),Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z6170,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,(R Z7168 u46 46),Z3775,Z3775⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z5066 u22 22) u86 86) u87 87),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u104 Z2060 104),(R (R Z5541 u93 93) u127 127),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2935 121),Z6450,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4028 u78 78),Z7423,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5152 u22 22) u86 86) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2267,(R Z5737 u127 127),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6746,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,⟨(R Z4275 u106 106),Z7724,(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4361 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R (R (R Z5177 u22 22) u86 86) u127 127),Z1135,Z1135⟩,⟨Z2321,(R (R Z5773 u106 106) u127 127),Z2321,Z2321⟩,⟨Z3319,Z6791,Z3319,Z3319⟩⟩,⟨⟨(R Z249 u22 22),Z4683,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1500,(R Z5315 u91 91),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6018,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3583,Z7050,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z554 4),(R Z4851 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5463 u91 91) u127 127),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2752 117),Z6254,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3835,Z7254,Z3835,Z3835⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5090 u22 22) u86 86) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),Z6540,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R (R Z4146 u22 22) u86 86),(R Z7479 u46 46),(R (R Z4146 u22 22) u86 86),(R (R Z4146 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4489,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5205 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5801 u127 127),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3385,Z6843,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z4754 u22 22) u78 78) u86 86) u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1649 96),Z5356,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2660,Z6064,Z2660,Z2660⟩,⟨Z3651,(R Z7078 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4875 u78 78) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5488 u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2821 53),(R Z6336 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3880,Z7304,Z3880,Z3880⟩⟩,⟨⟨Z879,(R (R (R Z5108 u22 22) u86 86) u93 93),Z879,Z879⟩,⟨Z2207,Z5688,Z2207,Z2207⟩,⟨(R u57 Z3015 57),(R Z6674 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R (R Z4178 u22 22) u86 86),Z7573,(R (R Z4178 u22 22) u86 86),(R (R Z4178 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4580 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1330,(R Z5256 u87 87),Z1330,Z1330⟩,⟨(R Z2424 u15 15),(R Z5831 u127 127),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3470,Z6902,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),(R Z4792 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1762 u106 106),Z5391,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2699 120),Z6126,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3727,Z7125,Z3727,Z3727⟩⟩,⟨⟨Z658,(R (R Z4897 u78 78) u127 127),Z658,Z658⟩,⟨(R Z1998 u40 40),(R Z5523 u93 93),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2920 57),Z6408,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z3986 u78 78),(R Z7393 u46 46),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨Z941,(R (R (R Z5138 u22 22) u86 86) u106 106),Z941,Z941⟩,⟨Z2236,Z5719,Z2236,Z2236⟩,⟨(R Z3099 u128 128),Z6731,(R Z3099 u128 128),(R Z3099 u128 128)⟩,⟨(R Z4232 u87 87),(R Z7648 u46 46),(R Z4232 u87 87),(R Z4232 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4626,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1415 u32 32),(R Z5278 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u64 Z2473 64),Z5954,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3545,(R Z6978 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4812 u78 78) u91 91) u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1816,(R (R Z5429 u91 91) u93 93),Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6184,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,Z7189,Z3782,Z3782⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5071 u22 22) u86 86) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5549 u93 93) u106 106),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u121 Z2939 121),Z6464,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4044 u78 78),Z7431,(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5157 u22 22) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2275,(R Z5742 u127 127),Z2275,Z2275⟩,⟨Z3204,Z6764,Z3204,Z3204⟩,⟨Z4289,Z7749,Z4289,Z4289⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4312 u127 127),(R Z7799 u46 46),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R (R Z5163 u22 22) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2289 u106 106),(R Z5753 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3209,Z6774,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z186 1),Z4642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1433 96),(R Z5289 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u104 Z2489 104),Z5970,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3563,Z7014,Z3563,Z3563⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4818 u78 78) u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1828 4),(R Z5447 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6206,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3789,Z7199,Z3789,Z3789⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5077 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5556 u93 93),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2944 121),Z6484,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4126 u22 22) u86 86),Z7445,(R (R Z4126 u22 22) u86 86),(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4377 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5184 u22 22) u86 86),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2330,(R (R Z5782 u106 106) u127 127),Z2330,Z2330⟩,⟨Z3335,Z6813,Z3335,Z3335⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4704,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1539 96),(R (R Z5326 u91 91) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2585,Z6034,Z2585,Z2585⟩,⟨Z3591,Z7058,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4859 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1879 53),(R (R Z5471 u91 91) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6294,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3860,(R Z7283 u46 46),Z3860,Z3860⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5095 u22 22) u86 86) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z2158 u46 46),Z5655,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2979 121),Z6560,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R (R Z4157 u22 22) u86 86),Z7498,(R (R Z4157 u22 22) u86 86),(R (R Z4157 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4517,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R (R Z5214 u87 87) u91 91),Z1302,Z1302⟩,⟨Z2401,Z5809,Z2401,Z2401⟩,⟨Z3418,Z6866,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4760 u22 22) u78 78) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u65 Z1694 65),Z5370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6082,Z2666,Z2666⟩,⟨Z3684,Z7097,Z3684,Z3684⟩⟩,⟨⟨Z607,(R Z4883 u78 78),Z607,Z607⟩,⟨(R u104 Z1954 104),(R Z5494 u91 91),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6354,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3885,(R Z7339 u46 46),Z3885,Z3885⟩⟩,⟨⟨Z899,(R (R (R (R Z5114 u22 22) u86 86) u93 93) u127 127),Z899,Z899⟩,⟨Z2217,Z5705,Z2217,Z2217⟩,⟨Z3062,Z6680,Z3062,Z3062⟩,⟨(R (R (R Z4186 u22 22) u86 86) u127 127),(R Z7593 u46 46),(R (R (R Z4186 u22 22) u86 86) u127 127),(R (R (R Z4186 u22 22) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4596,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1338,(R Z5261 u87 87),Z1338,Z1338⟩,⟨(R u79 Z2434 79),Z5841,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3488,Z6917,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4798 u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1776,Z5401,Z1776,Z1776⟩,⟨(R u120 Z2709 120),Z6140,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3737,(R Z7148 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z669,(R (R (R (R Z5058 u22 22) u86 86) u87 87) u91 91),Z669,Z669⟩,⟨(R u104 Z2010 104),(R (R Z5532 u93 93) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2928 57),Z6424,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4004 u78 78),Z7408,(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5145 u22 22) u86 86),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2241,Z5727,Z2241,Z2241⟩,⟨(R Z3104 u128 128),Z6736,(R Z3104 u128 128),(R Z3104 u128 128)⟩,⟨(R Z4254 u91 91),(R Z7678 u46 46),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4344 u91 91),Z7830,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z5167 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2293,(R (R Z5760 u106 106) u127 127),Z2293,Z2293⟩,⟨(R u64 Z3267 64),Z6780,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4650,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1439 96),(R Z5296 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u104 Z2498 104),Z5986,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3570,Z7028,Z3570,Z3570⟩⟩,⟨⟨Z523,(R (R (R Z4825 u78 78) u93 93) u127 127),Z523,Z523⟩,⟨(R u68 Z1848 68),(R (R Z5454 u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6220 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3803,Z7224,Z3803,Z3803⟩⟩,⟨⟨Z758,(R (R Z5081 u22 22) u86 86),Z758,Z758⟩,⟨(R u57 Z2089 57),(R Z5564 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z6508,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨(R (R (R Z4132 u22 22) u86 86) u91 91),Z7461,(R (R (R Z4132 u22 22) u86 86) u91 91),(R (R (R Z4132 u22 22) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4412 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,(R (R (R Z5191 u22 22) u86 86) u127 127),Z1235,Z1235⟩,⟨Z2346,Z5789,Z2346,Z2346⟩,⟨Z3352,Z6824,Z3352,Z3352⟩⟩,⟨⟨(R Z303 u15 15),Z4724,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5332 u93 93),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩,⟨Z3596,Z7066,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4866 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1903 117),(R Z5475 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z6306,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3873,Z7290,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5100 u22 22) u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2162 u46 46),Z5675,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3002 57),(R Z6616 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R (R Z4165 u22 22) u86 86),Z7519,(R (R Z4165 u22 22) u86 86),(R (R Z4165 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4548,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1312,(R (R Z5224 u87 87) u93 93),Z1312,Z1312⟩,⟨Z2406,Z5817,Z2406,Z2406⟩,⟨Z3427,(R Z6879 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z4765 u22 22) u78 78) u86 86),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1712,(R Z5375 u106 106),Z1712,Z1712⟩,⟨Z2690,Z6092,Z2690,Z2690⟩,⟨Z3710,Z7108,Z3710,Z3710⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4888 u78 78) u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u104 Z1965 104),(R Z5500 u91 91),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 Z2898 120),Z6372,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3891,Z7350,Z3891,Z3891⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5130 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2222,(R Z5709 u106 106),Z2222,Z2222⟩,⟨(R u64 Z3071 64),(R Z6694 u46 46),(R u64 Z3071 64),(R u64 Z3071 64)⟩,⟨(R Z4192 u87 87),(R Z7623 u46 46),(R Z4192 u87 87),(R Z4192 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4604,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1363 u31 31),(R (R Z5268 u87 87) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u79 Z2442 79),Z5854,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3500,Z6934,Z3500,Z3500⟩⟩,⟨⟨Z440,(R (R (R Z4803 u78 78) u91 91) u106 106),Z440,Z440⟩,⟨Z1799,Z5410,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6158,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3750,(R Z7163 u46 46),Z3750,Z3750⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R (R (R Z5063 u22 22) u86 86) u87 87) u106 106),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u104 Z2057 104),(R Z5536 u93 93),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2932 121),Z6438,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4016 u78 78),Z7418,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5149 u22 22) u86 86) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6743,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,⟨Z4265,Z7709,Z4265,Z4265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4350 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R (R Z5172 u22 22) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2318 u46 46),(R Z5768 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6788,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4672 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1471 u31 31),(R Z5310 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6010,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,Z7042,Z3577,Z3577⟩⟩,⟨⟨Z546,(R (R Z4848 u78 78) u127 127),Z546,Z546⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5458 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3823,Z7250,Z3823,Z3823⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5086 u22 22) u86 86),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u121 Z2121 121),(R Z5570 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),Z6524,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R (R Z4141 u22 22) u86 86),(R Z7470 u46 46),(R (R Z4141 u22 22) u86 86),(R (R Z4141 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4477,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1253 57),(R Z5197 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2382,Z5796,Z2382,Z2382⟩,⟨Z3373,(R Z6835 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z4751 u22 22) u78 78) u86 86) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1643 96),(R (R Z5339 u93 93) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,Z6056,Z2639,Z2639⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩,⟨⟨(R u68 Z586 68),(R Z4870 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u117 Z1917 117),(R (R Z5480 u91 91) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z6322,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3877,Z7297,Z3877,Z3877⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5105 u22 22) u86 86) u93 93) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2198,Z5685,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z6638 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R (R Z4169 u22 22) u86 86),Z7558,(R (R Z4169 u22 22) u86 86),(R (R Z4169 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4565 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1320,(R (R Z5233 u87 87) u93 93),Z1320,Z1320⟩,⟨Z2413,Z5826,Z2413,Z2413⟩,⟨Z3451,Z6896,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1744,Z5382,Z1744,Z1744⟩,⟨Z2694,Z6110,Z2694,Z2694⟩,⟨Z3718,Z7118,Z3718,Z3718⟩⟩,⟨⟨Z654,(R (R Z4893 u78 78) u127 127),Z654,Z654⟩,⟨Z1977,(R (R Z5507 u91 91) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2916 57),Z6394,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R (R Z3980 u22 22) u78 78) u86 86),(R Z7388 u46 46),(R (R (R Z3980 u22 22) u78 78) u86 86),(R (R (R Z3980 u22 22) u78 78) u86 86)⟩⟩,⟨⟨Z935,(R (R Z5135 u22 22) u86 86),Z935,Z935⟩,⟨Z2230,(R (R Z5716 u106 106) u127 127),Z2230,Z2230⟩,⟨Z3092,Z6720,Z3092,Z3092⟩,⟨(R Z4221 u87 87),(R Z7639 u46 46),(R Z4221 u87 87),(R Z4221 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4620 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1396,(R (R Z5275 u87 87) u106 106),Z1396,Z1396⟩,⟨(R u64 Z2460 64),(R Z5867 u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3538,Z6943,Z3538,Z3538⟩⟩,⟨⟨Z462,(R (R Z4808 u78 78) u91 91),Z462,Z462⟩,⟨Z1813,(R (R Z5422 u91 91) u93 93),Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6174,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,Z7170,Z3776,Z3776⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R (R Z5067 u22 22) u86 86) u87 87),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u104 Z2061 104),(R (R Z5542 u93 93) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2936 121),Z6452,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4032 u78 78),Z7424,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5154 u22 22) u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2268,Z5738,Z2268,Z2268⟩,⟨Z3158,Z6748,Z3158,Z3158⟩,⟨(R Z4276 u106 106),(R Z7727 u46 46),(R Z4276 u106 106),(R Z4276 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4364 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z5178 u22 22) u86 86),Z1139,Z1139⟩,⟨Z2322,(R Z5776 u106 106),Z2322,Z2322⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨Z250,Z4686,Z250,Z250⟩,⟨Z1506,(R Z5316 u91 91),Z1506,Z1506⟩,⟨Z2560,Z6020,Z2560,Z2560⟩,⟨Z3585,Z7053,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z555 4),(R Z4852 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1864 68),(R (R Z5466 u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6262,Z2753,Z2753⟩,⟨Z3837,(R Z7268 u46 46),Z3837,Z3837⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5091 u22 22) u86 86) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5584 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z6544,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R (R (R Z4149 u22 22) u86 86) u106 106),(R Z7483 u46 46),(R (R (R Z4149 u22 22) u86 86) u106 106),(R (R (R Z4149 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4504,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5206 u87 87),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5802,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3386,(R Z6844 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4756 u22 22) u78 78) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5357,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2661,Z6070,Z2661,Z2661⟩,⟨Z3674,Z7079,Z3674,Z3674⟩⟩,⟨⟨(R u68 Z592 68),(R Z4876 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5489 u91 91),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2822 53),Z6338,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3881,Z7327,Z3881,Z3881⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5109 u22 22) u86 86) u93 93),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2210,(R Z5692 u127 127),Z2210,Z2210⟩,⟨(R u121 Z3027 121),(R Z6676 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩,⟨(R (R Z4181 u22 22) u86 86),Z7575,(R (R Z4181 u22 22) u86 86),(R (R Z4181 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4581 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1331,(R (R Z5257 u87 87) u127 127),Z1331,Z1331⟩,⟨Z2428,Z5835,Z2428,Z2428⟩,⟨Z3471,Z6904,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R Z4793 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1763 u106 106),Z5392,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2701,Z6129,Z2701,Z2701⟩,⟨Z3729,Z7129,Z3729,Z3729⟩⟩,⟨⟨Z660,(R Z4901 u78 78),Z660,Z660⟩,⟨(R Z2001 u40 40),(R Z5525 u93 93),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2921 57),Z6410,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3988 u78 78),Z7399,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5139 u22 22) u86 86),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2237,Z5722,Z2237,Z2237⟩,⟨(R Z3100 u128 128),Z6732,(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨(R Z4245 u87 87),Z7649,(R Z4245 u87 87),(R Z4245 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4628,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1419 u32 32),(R Z5282 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2481,Z5956,Z2481,Z2481⟩,⟨Z3546,Z6985,Z3546,Z3546⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4814 u78 78) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1817,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z6188,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3783,Z7190,Z3783,Z3783⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R (R (R (R Z5072 u22 22) u86 86) u87 87) u127 127),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2940 121),Z6468,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4046 u78 78) u127 127),Z7434,(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5158 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2276,(R Z5746 u127 127),Z2276,Z2276⟩,⟨(R Z3205 u128 128),Z6766,(R Z3205 u128 128),(R Z3205 u128 128)⟩,⟨Z4290,Z7751,Z4290,Z4290⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4313 u91 91) u93 93),(R Z7812 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5164 u22 22) u86 86) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2290 u106 106),(R Z5754 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3216 64),(R Z6775 u46 46),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4644,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1435,(R Z5290 u87 87),Z1435,Z1435⟩,⟨(R u104 Z2491 104),Z5974,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3566,Z7017,Z3566,Z3566⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4819 u78 78) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1833 4),(R Z5449 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6208,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3799,Z7207,Z3799,Z3799⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u104 Z2078 104),(R Z5557 u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2945 121),Z6494,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4128 u22 22) u86 86),Z7448,(R (R Z4128 u22 22) u86 86),(R (R Z4128 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4396 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R Z5185 u22 22) u86 86),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2342,(R Z5786 u106 106),Z2342,Z2342⟩,⟨Z3337,(R Z6814 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4706 u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R Z5328 u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2607,Z6036,Z2607,Z2607⟩,⟨Z3593,Z7063,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4861 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1881 53),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6298,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3861,Z7284,Z3861,Z3861⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2159 u46 46),Z5660,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2981 121),Z6602,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R (R Z4158 u22 22) u86 86),(R Z7508 u46 46),(R (R Z4158 u22 22) u86 86),(R (R Z4158 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4520,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1305,(R (R Z5215 u87 87) u91 91),Z1305,Z1305⟩,⟨Z2402,Z5814,Z2402,Z2402⟩,⟨Z3422,(R Z6874 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4761 u22 22) u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6086 u46 46),Z2668,Z2668⟩,⟨Z3686,(R Z7103 u46 46),Z3686,Z3686⟩⟩,⟨⟨Z609,(R Z4884 u78 78),Z609,Z609⟩,⟨Z1959,(R Z5496 u91 91),Z1959,Z1959⟩,⟨(R u120 Z2892 120),Z6358,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3886,Z7340,Z3886,Z3886⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5127 u22 22) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2219,(R Z5706 u127 127),Z2219,Z2219⟩,⟨(R u64 Z3065 64),Z6682,(R u64 Z3065 64),(R u64 Z3065 64)⟩,⟨(R (R (R Z4187 u22 22) u86 86) u127 127),Z7594,(R (R (R Z4187 u22 22) u86 86) u127 127),(R (R (R Z4187 u22 22) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4597,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1339,(R Z5265 u87 87),Z1339,Z1339⟩,⟨(R u79 Z2436 79),(R Z5842 u127 127),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3489,Z6921,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1782,Z5406,Z1782,Z1782⟩,⟨(R u120 Z2710 120),Z6142,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3738,Z7149,Z3738,Z3738⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R (R Z5059 u22 22) u86 86) u87 87) u93 93),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u104 Z2012 104),(R Z5533 u93 93),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u57 Z2929 57),Z6430,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4005 u78 78),Z7411,(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩,⟨⟨Z970,(R (R Z5146 u22 22) u86 86),Z970,Z970⟩,⟨Z2242,Z5729,Z2242,Z2242⟩,⟨Z3105,Z6737,Z3105,Z3105⟩,⟨(R Z4256 u91 91),Z7679,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4345 u91 91),(R Z7843 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z5169 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2294 u106 106),(R Z5765 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3270 64),Z6781,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4652,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1444 u91 91),(R (R Z5297 u87 87) u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2503 u128 128),Z5990,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3572,(R Z7031 u46 46),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z526 79),(R Z4840 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5455 u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2745 117),Z6222,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3806,Z7233,Z3806,Z3806⟩⟩,⟨⟨Z771,(R (R Z5082 u22 22) u86 86),Z771,Z771⟩,⟨(R u57 Z2091 57),(R (R Z5565 u93 93) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2950 57),Z6514,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R (R Z4133 u22 22) u86 86) u93 93),(R Z7464 u46 46),(R (R (R Z4133 u22 22) u86 86) u93 93),(R (R (R Z4133 u22 22) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4416 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5192 u22 22) u86 86) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,Z5793,Z2347,Z2347⟩,⟨Z3353,(R Z6825 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z322 79),(R Z4728 u127 127),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5333 u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2623,Z6050,Z2623,Z2623⟩,⟨Z3613,Z7068,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 Z1905 117),(R Z5476 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6310,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3874,Z7294,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5101 u22 22) u86 86) u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2189,Z5677,Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z6618,(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R (R Z4166 u22 22) u86 86),(R Z7527 u46 46),(R (R Z4166 u22 22) u86 86),(R (R Z4166 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4552 u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1313,(R (R Z5227 u87 87) u93 93),Z1313,Z1313⟩,⟨Z2407,Z5820,Z2407,Z2407⟩,⟨Z3428,Z6881,Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R (R Z4766 u22 22) u78 78) u86 86),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1726,(R Z5376 u106 106),Z1726,Z1726⟩,⟨(R Z2691 u56 56),Z6094,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3712,Z7113,Z3712,Z3712⟩⟩,⟨⟨(R u79 Z640 79),(R Z4889 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u104 Z1966 104),(R Z5501 u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6374,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,⟨Z3892,Z7357,Z3892,Z3892⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5131 u22 22) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2223,(R Z5712 u106 106),Z2223,Z2223⟩,⟨Z3072,Z6702,Z3072,Z3072⟩,⟨(R (R Z4196 u87 87) u91 91),Z7624,(R (R Z4196 u87 87) u91 91),(R (R Z4196 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4612,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1364 u31 31),(R (R Z5269 u87 87) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u79 Z2445 79),(R Z5856 u127 127),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3501,Z6935,Z3501,Z3501⟩⟩,⟨⟨Z453,(R (R Z4805 u78 78) u91 91),Z453,Z453⟩,⟨Z1802,Z5415,Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z6160,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,Z7164,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z5064 u22 22) u86 86) u87 87),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u104 Z2058 104),(R Z5539 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2933 121),Z6440,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4023 u78 78),(R Z7419 u46 46),(R Z4023 u78 78),(R Z4023 u78 78)⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5150 u22 22) u86 86) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2254,Z5735,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6744 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,⟨Z4270,Z7715,Z4270,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4352 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R (R Z5175 u22 22) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2319 u46 46),(R Z5769 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z6789 u46 46),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4674,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1472,(R (R Z5311 u87 87) u127 127),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6014 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3578,Z7048,Z3578,Z3578⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4849 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1859 68),(R Z5461 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z6242,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3830,Z7252,Z3830,Z3830⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z5087 u22 22) u86 86) u127 127),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z5571 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z6526,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R (R Z4142 u22 22) u86 86),Z7471,(R (R Z4142 u22 22) u86 86),(R (R Z4142 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4481,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1254 57),(R (R Z5198 u87 87) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2388,Z5797,Z2388,Z2388⟩,⟨Z3376,Z6836,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1644 96),Z5352,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,Z6058,Z2649,Z2649⟩,⟨Z3644,Z7072,Z3644,Z3644⟩⟩,⟨⟨(R u68 Z587 68),(R Z4871 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1919,(R Z5481 u91 91),Z1919,Z1919⟩,⟨(R u53 Z2819 53),Z6330,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3878,Z7302,Z3878,Z3878⟩⟩,⟨⟨Z859,(R (R (R Z5106 u22 22) u86 86) u93 93),Z859,Z859⟩,⟨Z2200,(R Z5686 u127 127),Z2200,Z2200⟩,⟨(R u57 Z3013 57),Z6642,(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R (R Z4170 u22 22) u86 86),Z7564,(R (R Z4170 u22 22) u86 86),(R (R Z4170 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4566 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1326,(R Z5247 u87 87),Z1326,Z1326⟩,⟨Z2415,(R Z5827 u127 127),Z2415,Z2415⟩,⟨Z3454,(R Z6897 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z398 1),(R Z4787 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1760 u106 106),Z5387,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2697 120),Z6114,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3719,Z7123,Z3719,Z3719⟩⟩,⟨⟨Z655,(R Z4895 u78 78),Z655,Z655⟩,⟨Z1990,(R (R Z5508 u91 91) u127 127),Z1990,Z1990⟩,⟨(R u57 Z2917 57),Z6404,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z3984 u78 78) u87 87),Z7390,(R (R Z3984 u78 78) u87 87),(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨Z938,(R (R Z5136 u22 22) u86 86),Z938,Z938⟩,⟨Z2232,Z5717,Z2232,Z2232⟩,⟨Z3094,Z6726,Z3094,Z3094⟩,⟨(R Z4224 u87 87),Z7640,(R Z4224 u87 87),(R Z4224 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4624,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1397,(R (R (R Z5276 u87 87) u106 106) u127 127),Z1397,Z1397⟩,⟨Z2461,(R Z5868 u127 127),Z2461,Z2461⟩,⟨Z3540,Z6952,Z3540,Z3540⟩⟩,⟨⟨Z464,(R (R Z4810 u78 78) u91 91),Z464,Z464⟩,⟨Z1814,(R (R Z5424 u91 91) u93 93),Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z6178,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,Z7173,Z3778,Z3778⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5068 u22 22) u86 86) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5544 u93 93) u106 106),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2937 121),Z6456,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4040 u78 78),Z7429,(R Z4040 u78 78),(R Z4040 u78 78)⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5155 u22 22) u86 86) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2273,Z5740,Z2273,Z2273⟩,⟨(R Z3183 u46 46),Z6749,(R Z3183 u46 46),(R Z3183 u46 46)⟩,⟨Z4281,Z7730,Z4281,Z4281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4366 u91 91) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u31 31),(R (R Z5180 u22 22) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2323,(R Z5777 u106 106),Z2323,Z2323⟩,⟨Z3325,(R Z6802 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R Z254 u22 22),Z4688,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1507,(R (R Z5317 u91 91) u106 106),Z1507,Z1507⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨Z3586,Z7055,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z557 4),(R Z4856 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1871,(R (R Z5467 u91 91) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z6278 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3839,Z7269,Z3839,Z3839⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R (R Z5092 u22 22) u86 86) u91 91) u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2138,(R (R Z5585 u93 93) u127 127),Z2138,Z2138⟩,⟨(R u121 Z2974 121),Z6552,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R (R (R Z4150 u22 22) u86 86) u106 106),(R Z7484 u46 46),(R (R (R Z4150 u22 22) u86 86) u106 106),(R (R (R Z4150 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4505,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,(R (R Z5207 u87 87) u127 127),Z1288,Z1288⟩,⟨(R Z2398 u78 78),Z5804,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3388,Z6845,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4757 u22 22) u78 78) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1663 1),Z5364,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6072,Z2662,Z2662⟩,⟨Z3675,Z7087,Z3675,Z3675⟩⟩,⟨⟨Z595,(R Z4880 u78 78),Z595,Z595⟩,⟨(R Z1949 u46 46),(R Z5491 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6340,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3882,(R Z7328 u46 46),Z3882,Z3882⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5110 u22 22) u86 86) u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2212,(R Z5697 u127 127),Z2212,Z2212⟩,⟨(R u121 Z3028 121),Z6677,(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨(R (R Z4182 u22 22) u86 86),Z7576,(R (R Z4182 u22 22) u86 86),(R (R Z4182 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4584 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1335,(R (R Z5258 u87 87) u106 106),Z1335,Z1335⟩,⟨Z2429,(R Z5836 u127 127),Z2429,Z2429⟩,⟨Z3472,Z6910,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R Z4794 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u106 106),Z5394,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2703 120),Z6130,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3732,Z7132,Z3732,Z3732⟩⟩,⟨⟨Z663,(R (R Z4902 u78 78) u127 127),Z663,Z663⟩,⟨(R u104 Z2004 104),(R Z5529 u93 93),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2922 57),Z6412,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7400,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5140 u22 22) u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨(R Z3101 u128 128),Z6733,(R Z3101 u128 128),(R Z3101 u128 128)⟩,⟨(R Z4248 u87 87),Z7660,(R Z4248 u87 87),(R Z4248 u87 87)⟩⟩⟩,⟨⟨⟨Z175,Z4632,Z175,Z175⟩,⟨(R Z1420 u32 32),(R Z5283 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u104 Z2482 104),Z5958,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3547,(R Z6997 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4815 u78 78) u93 93),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1818,(R Z5443 u91 91),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6190,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3784,Z7191,Z3784,Z3784⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5073 u22 22) u86 86) u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5551 u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2941 121),Z6474,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7439,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5159 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2278,Z5750,Z2278,Z2278⟩,⟨(R Z3206 u128 128),Z6767,(R Z3206 u128 128),(R Z3206 u128 128)⟩,⟨Z4294,(R Z7759 u46 46),Z4294,Z4294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4325 u91 91),(R Z7813 u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z5165 u22 22) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2291 u106 106),(R Z5758 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3237 u31 31),Z6776,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4648 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1436,(R (R Z5291 u87 87) u127 127),Z1436,Z1436⟩,⟨Z2493,Z5978,Z2493,Z2493⟩,⟨Z3568,Z7020,Z3568,Z3568⟩⟩,⟨⟨Z517,(R (R Z4820 u78 78) u93 93),Z517,Z517⟩,⟨(R u4 Z1834 4),(R Z5452 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6214,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3800,Z7212,Z3800,Z3800⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z5079 u22 22) u86 86),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z2083,(R Z5560 u93 93),Z2083,Z2083⟩,⟨Z2946,Z6502,Z2946,Z2946⟩,⟨(R (R (R Z4129 u22 22) u86 86) u91 91),(R Z7449 u46 46),(R (R (R Z4129 u22 22) u86 86) u91 91),(R (R (R Z4129 u22 22) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4398 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R (R Z5186 u22 22) u86 86) u127 127),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2344,(R (R Z5787 u106 106) u127 127),Z2344,Z2344⟩,⟨Z3341,Z6818,Z3341,Z3341⟩⟩,⟨⟨Z291,(R Z4708 u127 127),Z291,Z291⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5329 u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2608,Z6042,Z2608,Z2608⟩,⟨Z3594,(R Z7064 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4863 u78 78) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1885 53),(R Z5473 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6302,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3866,(R Z7287 u46 46),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5097 u22 22) u86 86) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2160,(R Z5662 u127 127),Z2160,Z2160⟩,⟨Z2999,Z6610,Z2999,Z2999⟩,⟨(R (R Z4161 u22 22) u86 86),Z7509,(R (R Z4161 u22 22) u86 86),(R (R Z4161 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4528,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1310,(R (R Z5220 u87 87) u91 91),Z1310,Z1310⟩,⟨Z2403,(R Z5815 u127 127),Z2403,Z2403⟩,⟨Z3424,Z6875,Z3424,Z3424⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4762 u22 22) u78 78) u86 86),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u65 Z1700 65),(R Z5372 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z6088 u46 46),Z2669,Z2669⟩,⟨Z3707,Z7104,Z3707,Z3707⟩⟩,⟨⟨Z618,(R Z4886 u78 78),Z618,Z618⟩,⟨(R u104 Z1961 104),(R Z5497 u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6362,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,⟨Z3887,Z7343,Z3887,Z3887⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5128 u22 22) u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2220,(R Z5707 u127 127),Z2220,Z2220⟩,⟨(R u64 Z3069 64),(R Z6690 u46 46),(R u64 Z3069 64),(R u64 Z3069 64)⟩,⟨(R (R (R Z4188 u22 22) u86 86) u127 127),Z7609,(R (R (R Z4188 u22 22) u86 86) u127 127),(R (R (R Z4188 u22 22) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4598,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1340,(R Z5266 u87 87),Z1340,Z1340⟩,⟨Z2438,Z5845,Z2438,Z2438⟩,⟨Z3491,(R Z6928 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4801 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,(R Z5407 u127 127),Z1788,Z1788⟩,⟨Z2716,Z6150,Z2716,Z2716⟩,⟨Z3739,(R Z7154 u46 46),Z3739,Z3739⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R (R (R Z5061 u22 22) u86 86) u87 87),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u104 Z2013 104),(R Z5534 u93 93),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2930 121),(R Z6434 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4008 u78 78),Z7412,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5147 u22 22) u86 86) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2243,Z5730,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6738,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,⟨(R Z4257 u93 93),(R Z7682 u46 46),(R Z4257 u93 93),(R Z4257 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4346 u91 91),(R Z7849 u46 46),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5170 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2295,(R Z5766 u106 106),Z2295,Z2295⟩,⟨(R u64 Z3276 64),Z6782,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4656,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1469 u31 31),(R (R Z5302 u87 87) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5998,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7037,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z532 79),(R Z4846 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u68 Z1853 68),(R Z5456 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6224,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3808,Z7235,Z3808,Z3808⟩⟩,⟨⟨Z773,(R (R Z5083 u22 22) u86 86),Z773,Z773⟩,⟨(R u57 Z2093 57),(R Z5566 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2951 57),(R Z6518 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R (R Z4134 u22 22) u86 86) u93 93),Z7465,(R (R (R Z4134 u22 22) u86 86) u93 93),(R (R (R Z4134 u22 22) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4420 u93 93) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5193 u87 87) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2376,Z5794,Z2376,Z2376⟩,⟨Z3355,Z6826,Z3355,Z3355⟩⟩,⟨⟨(R Z330 u87 87),(R Z4729 u127 127),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5334 u93 93),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2634,Z6052,Z2634,Z2634⟩,⟨Z3620,Z7069,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z581 68),(R Z4868 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1911 117),(R Z5478 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,Z6312,Z2806,Z2806⟩,⟨Z3875,Z7295,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5103 u22 22) u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2194,(R Z5679 u127 127),Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z6622,(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R (R Z4167 u22 22) u86 86),Z7543,(R (R Z4167 u22 22) u86 86),(R (R Z4167 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4562 u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1315,(R (R Z5228 u87 87) u93 93),Z1315,Z1315⟩,⟨Z2409,Z5821,Z2409,Z2409⟩,⟨Z3430,Z6886,Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R (R (R Z4767 u22 22) u78 78) u86 86) u127 127),Z387,Z387⟩,⟨Z1729,(R Z5377 u106 106),Z1729,Z1729⟩,⟨(R Z2692 u56 56),Z6102,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3713,(R Z7114 u46 46),Z3713,Z3713⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4891 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1968,(R (R Z5502 u91 91) u127 127),Z1968,Z1968⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6382,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,⟨(R (R (R Z3977 u22 22) u78 78) u86 86),(R Z7358 u46 46),(R (R (R Z3977 u22 22) u78 78) u86 86),(R (R (R Z3977 u22 22) u78 78) u86 86)⟩⟩,⟨⟨Z917,(R (R Z5132 u22 22) u86 86),Z917,Z917⟩,⟨Z2224,(R Z5714 u106 106),Z2224,Z2224⟩,⟨Z3076,Z6716,Z3076,Z3076⟩,⟨(R Z4212 u87 87),(R Z7627 u46 46),(R Z4212 u87 87),(R Z4212 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4613,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1367 u31 31),(R (R Z5270 u87 87) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2448 u127 127),Z5860,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3503,Z6941,Z3503,Z3503⟩⟩,⟨⟨Z459,(R (R Z4806 u78 78) u91 91),Z459,Z459⟩,⟨Z1805,(R Z5416 u127 127),Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6162,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,(R Z7167 u46 46),Z3763,Z3763⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R (R Z5065 u22 22) u86 86) u87 87),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5540 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2934 121),Z6442,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4024 u78 78),Z7420,(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5151 u22 22) u86 86) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2264,Z5736,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6745,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨(R Z4273 u106 106),(R Z7723 u46 46),(R Z4273 u106 106),(R Z4273 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4360 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z5176 u22 22) u86 86),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨(R Z2320 u46 46),(R Z5772 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩,⟨⟨Z225,Z4676,Z225,Z225⟩,⟨(R Z1473 u31 31),(R (R Z5312 u87 87) u127 127),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6016 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3582,(R Z7049 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z551 4),(R Z4850 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5462 u91 91),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2751 117),Z6250,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3833,(R Z7253 u46 46),Z3833,Z3833⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R (R Z5088 u22 22) u86 86) u91 91) u93 93),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u121 Z2125 121),(R Z5575 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6538,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4144 u22 22) u86 86),Z7472,(R (R Z4144 u22 22) u86 86),(R (R Z4144 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4488,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),(R Z5200 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2395 u106 106),Z5800,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3382,Z6840,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4753 u22 22) u78 78) u86 86) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1646 96),(R Z5353 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2658,Z6060,Z2658,Z2658⟩,⟨Z3649,Z7077,Z3649,Z3649⟩⟩,⟨⟨(R u68 Z589 68),(R Z4874 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1924,(R (R Z5487 u91 91) u127 127),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z6334 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3879,(R Z7303 u46 46),Z3879,Z3879⟩⟩,⟨⟨Z864,(R (R (R Z5107 u22 22) u86 86) u93 93),Z864,Z864⟩,⟨Z2202,Z5687,Z2202,Z2202⟩,⟨(R u57 Z3014 57),Z6646,(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R (R Z4177 u22 22) u86 86),Z7567,(R (R Z4177 u22 22) u86 86),(R (R Z4177 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4568 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1328,(R Z5255 u87 87),Z1328,Z1328⟩,⟨Z2418,Z5830,Z2418,Z2418⟩,⟨Z3469,Z6898,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4789 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1761,Z5388,Z1761,Z1761⟩,⟨(R u120 Z2698 120),Z6118,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3725,(R Z7124 u46 46),Z3725,Z3725⟩⟩,⟨⟨Z657,(R Z4896 u78 78),Z657,Z657⟩,⟨Z1995,(R Z5521 u93 93),Z1995,Z1995⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3985 u78 78),(R Z7392 u46 46),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩,⟨⟨Z940,(R (R (R Z5137 u22 22) u86 86) u127 127),Z940,Z940⟩,⟨Z2235,Z5718,Z2235,Z2235⟩,⟨Z3098,(R Z6727 u46 46),Z3098,Z3098⟩,⟨(R Z4228 u87 87),Z7641,(R Z4228 u87 87),(R Z4228 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4625,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1398,(R Z5277 u87 87),Z1398,Z1398⟩,⟨(R u64 Z2464 64),(R Z5872 u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3542,Z6977,Z3542,Z3542⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4811 u78 78) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1815,(R (R Z5428 u91 91) u93 93),Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6182,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7184 u46 46),Z3780,Z3780⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R (R (R Z5070 u22 22) u86 86) u87 87),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5548 u93 93) u106 106),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2938 121),Z6462,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4042 u78 78),(R Z7430 u46 46),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z5156 u22 22) u86 86) u106 106) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2274,Z5741,Z2274,Z2274⟩,⟨Z3203,(R Z6760 u46 46),Z3203,Z3203⟩,⟨Z4284,(R Z7744 u46 46),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4368 u91 91) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1155 u31 31),(R (R Z5181 u22 22) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2325,(R (R Z5778 u106 106) u127 127),Z2325,Z2325⟩,⟨Z3327,Z6803,Z3327,Z3327⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4690 u127 127),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1510,(R Z5320 u91 91),Z1510,Z1510⟩,⟨Z2581,Z6030,Z2581,Z2581⟩,⟨Z3587,Z7056,Z3587,Z3587⟩⟩,⟨⟨(R u4 Z560 4),(R Z4857 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1874 53),(R (R Z5468 u91 91) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6280 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3840,(R Z7274 u46 46),Z3840,Z3840⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5093 u22 22) u86 86) u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2151,(R (R Z5586 u93 93) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2976 121),(R Z6554 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨(R (R (R Z4152 u22 22) u86 86) u106 106),Z7486,(R (R (R Z4152 u22 22) u86 86) u106 106),(R (R (R Z4152 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4508,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1299,(R (R Z5211 u87 87) u91 91),Z1299,Z1299⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5806 u127 127),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4758 u22 22) u78 78) u86 86) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1689 65),Z5365,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z6074,Z2663,Z2663⟩,⟨Z3677,(R Z7091 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z599,(R Z4881 u78 78),Z599,Z599⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5492 u91 91),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6342,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3883,Z7329,Z3883,Z3883⟩⟩,⟨⟨Z888,(R (R (R Z5112 u22 22) u86 86) u93 93),Z888,Z888⟩,⟨Z2213,Z5700,Z2213,Z2213⟩,⟨(R u121 Z3039 121),Z6678,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R (R Z4184 u22 22) u86 86),Z7585,(R (R Z4184 u22 22) u86 86),(R (R Z4184 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4586 u106 106) u127 127),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1336,(R Z5259 u87 87),Z1336,Z1336⟩,⟨(R u79 Z2431 79),(R Z5837 u127 127),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3473,(R Z6913 u46 46),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z424 65),(R Z4796 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨Z2706,Z6132,Z2706,Z2706⟩,⟨Z3733,(R Z7133 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z664,(R (R Z4903 u78 78) u127 127),Z664,Z664⟩,⟨(R u104 Z2007 104),(R Z5530 u93 93),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2926 57),Z6418,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z3996 u78 78) u93 93),Z7401,(R (R Z3996 u78 78) u93 93),(R (R Z3996 u78 78) u93 93)⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5141 u22 22) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2239,(R Z5724 u127 127),Z2239,Z2239⟩,⟨Z3102,Z6734,Z3102,Z3102⟩,⟨(R (R Z4250 u87 87) u127 127),Z7665,(R (R Z4250 u87 87) u127 127),(R (R Z4250 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4639,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1431 96),(R (R Z5284 u87 87) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2484,Z5962,Z2484,Z2484⟩,⟨Z3548,Z6998,Z3548,Z3548⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4816 u78 78) u93 93) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1822 4),(R Z5445 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6196,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3786,Z7197,Z3786,Z3786⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R (R Z5074 u22 22) u86 86) u93 93),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5552 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2942 121),(R Z6478 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R (R Z4122 u22 22) u86 86) u87 87),(R Z7440 u46 46),(R (R (R Z4122 u22 22) u86 86) u87 87),(R (R (R Z4122 u22 22) u86 86) u87 87)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5160 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2285,(R Z5751 u127 127),Z2285,Z2285⟩,⟨(R Z3207 u128 128),Z6768,(R Z3207 u128 128),(R Z3207 u128 128)⟩,⟨Z4305,Z7760,Z4305,Z4305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24462 ok24462)
